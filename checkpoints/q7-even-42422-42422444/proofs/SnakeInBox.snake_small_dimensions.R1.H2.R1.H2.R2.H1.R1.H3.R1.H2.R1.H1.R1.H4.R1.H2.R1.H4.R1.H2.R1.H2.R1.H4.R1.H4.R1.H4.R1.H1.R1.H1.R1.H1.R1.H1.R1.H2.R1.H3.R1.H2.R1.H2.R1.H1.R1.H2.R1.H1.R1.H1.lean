import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s28002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641639980) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1130496975696117792) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 936859783234404374) (lf 58829979623499) (lf 58829979623499)) (lf 3293453)) (node (node (lf 9740205152083120300038) (lf 900819986804178998) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 138002669535300) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 114361558663204) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 3422773267) (lf 1116998268758081600) (lf 3422773267) (lf 3422773267)) (node (lf 34088820293674) (lf 96766150770696) (lf 34088820293674) (lf 34088820293674)) (node (lf 531485236082262054) (lf 891820490170613828) (lf 531485236082262054) (lf 531485236082262054)) (lf 1117019160485757030)) (node (node (lf 837756402512576650) (lf 1130507969201946632) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235326147) (lf 909828289194442764) (lf 15235326147) (lf 15235326147)) (node (lf 1728691) (lf 127556905533514) (lf 1728691) (lf 1728691)) (lf 100059182432296))) (node (node (node (lf 1138823) (lf 900822184887795764) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 1130512369127571492) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 909823892087455770) (lf 112713566560397) (lf 112713566560397)) (lf 3162395)) (node (node (lf 81000833945388945089052676) (lf 1116992771199811638) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 5534653800828964536328) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 114361021808678) (lf 6241869901) (lf 6241869901)) (lf 100064618266676)) (node (node (lf 10537312403) (lf 1035937872572366920) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 7305793433487435923464) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 882809992917844030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008892084880834588)) (node (node (lf 846764701413228684) (lf 1130507969470382092) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907840344261) (lf 7453232284685629177876) (lf 125907840344261) (lf 125907840344261)) (lf 16577781943) (lf 105558888153128))) (node (node (node (lf 1409392645) (lf 125351037157428) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1130512369530224682) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 909391) (lf 828753601639006240) (lf 909391) (lf 909391)) (lf 3195179)) (node (node (lf 385035) (lf 900822187169611834) (lf 385035) (lf 385035)) (node (lf 837769598262853778) (lf 792716006916276232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321697) (lf 936856485773213734) (lf 6510321697) (lf 6510321697)) (lf 1035927978913873974)) (node (node (lf 12416376981) (lf 1035951066443415638) (lf 12416376981) (lf 12416376981)) (node (lf 105565935550622) (lf 5682263784414951669772) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676909) (lf 127556906319946) (lf 15906676909) (lf 15906676909)) (lf 837755299711893532)) (node (node (lf 12819112095) (lf 1130514567077117972) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 936857584076898324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056381) (lf 136347495645224))) (node (node (node (lf 1105927) (lf 837769592289312822) (lf 1105927) (lf 1105927)) (node (lf 102266058326154) (lf 138004682637422) (lf 102266058326154) (lf 102266058326154)) (node (lf 941365585509941392) (lf 828753601907441700) (lf 941365585509941392) (lf 941365585509941392)) (lf 3342663)) (node (node (lf 2214731785) (lf 8486403099391829803072) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 936836692550352904) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 7453376411968333201450) (lf 15504007331) (lf 15504007331)) (lf 9060434006)) (node (node (lf 32437539397651) (lf 1035953265735155812) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197630113) (lf 6125012663782550487052) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040902862) (lf 936859785918758974) (lf 16040902862) (lf 16040902862)) (lf 1116978477548617756)) (node (node (lf 10805813393) (lf 1130491477735243802) (lf 10805813393) (lf 10805813393)) (node (lf 114912455614661) (lf 96767090294806) (lf 114912455614661) (lf 114912455614661)) (lf 3227907) (lf 8264961094718503436332)))) (node (node (node (node (lf 155659) (lf 8412724198492798189612) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1130511269347491872) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1071984264730230806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3260687)) (node (node (lf 1138699) (lf 8265060179407863906358) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 138001997561926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882121) (lf 936853187104063524) (lf 66526426882121) (lf 66526426882121)) (lf 85771235835932)) (node (node (lf 12013707411) (lf 109957203279944) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 891813890416492552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777095) (lf 114362498285638) (lf 131407277777095) (lf 131407277777095)) (lf 85767947091996)) (node (node (lf 15944730714125) (lf 138002669043720) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 7453376395475658784780) (lf 14161633475) (lf 14161633475)) (lf 958517) (lf 123151745187880))) (node (node (node (lf 1204363) (lf 1008911876090232884) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 138000521805862) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 855768597501820954) (lf 130305886822541) (lf 130305886822541)) (lf 3293467)) (node (node (lf 112711552868493) (lf 7527136375461634375738) (lf 112711552868493) (lf 112711552868493)) (node (lf 12886352016) (lf 936825697433911304) (lf 12886352016) (lf 12886352016)) (node (lf 6241755165) (lf 882806693175001126) (lf 6241755165) (lf 6241755165)) (lf 123154362794036)) (node (node (lf 10537312389) (lf 1117004865827684428) (lf 10537312389) (lf 10537312389)) (node (lf 4362592303) (lf 936857583271591944) (lf 4362592303) (lf 4362592303)) (node (lf 136904835899593) (lf 104465953390654) (lf 136904835899593) (lf 136904835899593)) (lf 6863008536317934354460)) (node (node (lf 2214846491) (lf 138002669076492) (lf 2214846491) (lf 2214846491)) (node (lf 13758931077) (lf 114361021661204) (lf 13758931077) (lf 13758931077)) (lf 141303956299961) (lf 109956934729768))) (node (node (node (lf 4630683653) (lf 123151745499188) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1130534359763107882) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 909823892490108960) (lf 13893198023) (lf 13893198023)) (lf 3244351)) (node (node (lf 1187975) (lf 102261695627322) (lf 1187975) (lf 1187975)) (node (lf 63775231475732) (lf 7305586267904576503816) (lf 63775231475732) (lf 63775231475732)) (node (lf 17181712592) (lf 909818390100131878) (lf 17181712592) (lf 17181712592)) (lf 1026922978682372154)) (node (node (lf 10805747849) (lf 1117018059967332438) (lf 10805747849) (lf 10805747849)) (node (lf 4362584096) (lf 6272559594774731063308) (lf 4362584096) (lf 4362584096)) (node (lf 7449960551) (lf 130855843856494) (lf 7449960551) (lf 7449960551)) (lf 8265006121918684200988)) (node (node (lf 855771900802187414) (lf 1130491477466808342) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 113812943986883) (lf 7453178242589612261398) (lf 113812943986883) (lf 113812943986883)) (lf 140754267504828) (lf 1035953265466703912))) (node (node (node (lf 581639) (lf 837769593363054646) (lf 581639) (lf 581639)) (node (lf 3020193804) (lf 13960151157) (lf 3020193804) (lf 3020193804)) (node (lf 1728595) (lf 101166882258980) (lf 1728595) (lf 1728595)) (lf 3260747)) (node (node (lf 14026940557) (lf 9150503900445091135552) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 828753600028393480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 522473088689405988) (lf 107764488994884) (lf 522473088689405988) (lf 522473088689405988)) (lf 7114244107)) (node (node (lf 50031738707987) (lf 138001460928574) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445602264933595480224) (lf 828750301761896460) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 974947) (lf 1071984267414585406) (lf 974947) (lf 974947)) (lf 1116978477548650524)) (node (node (lf 123708011454621) (lf 138000521707546) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614601) (lf 909828289865531414) (lf 114912455614601) (lf 114912455614601)) (lf 3293443) (lf 7379535393577343860780)))) (node (node (node (node (lf 548883) (lf 864791188308672564) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 137999447425056) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 7453223280784909303834) (lf 927853687049044106) (lf 927853687049044106)) (lf 3227925)) (node (node (lf 614411) (lf 1008906378532274230) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 138002265997386) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549304248956297302) (lf 936859784173928484) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 109960223064104)) (node (node (lf 14161207443) (lf 109958277021768) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 127555697967112) (lf 12953559227) (lf 12953559227)) (node (lf 131407143526599) (lf 114362766721098) (lf 131407143526599) (lf 131407143526599)) (lf 774704901304713244)) (node (node (lf 414348759850450956) (lf 1130485979237498892) (lf 414348759850450956) (lf 414348759850450956)) (node (lf 55530236715075) (lf 828747003763834900) (lf 55530236715075) (lf 55530236715075)) (lf 8121147479) (lf 837769590141796392))) (node (node (node (lf 1597587) (lf 109956934729780) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1130512369261789222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062962225558880396) (lf 936859783502839834) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3277089)) (node (node (lf 7526974222789667537028) (lf 8412580091001303466042) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 7010429355525432049672) (lf 3959857203) (lf 3959857203)) (node (lf 794715) (lf 101166210547750) (lf 794715) (lf 794715)) (lf 837769595577647158)) (node (node (lf 10256777044239291965446) (lf 8486511192379956658252) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341807) (lf 909801897425715208) (lf 4228341807) (lf 4228341807)) (node (lf 136355080077512) (lf 107764488273988) (lf 136355080077512) (lf 136355080077512)) (lf 819740899860201500)) (node (node (lf 2080595991) (lf 1130491477332590612) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 909828289731313684) (lf 1630279) (lf 1630279)) (lf 1153058410315186360) (lf 6040502312))) (node (node (node (lf 11074084997) (lf 1035951066443415604) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 138001998282822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912858317001) (lf 7453340377673756033056) (lf 114912858317001) (lf 114912858317001)) (lf 3178821)) (node (node (lf 1695883) (lf 102261695660090) (lf 1695883) (lf 1695883)) (node (lf 531454995955236886) (lf 8781325793804024987656) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 140752589553824) (lf 891809494651682858) (lf 140752589553824) (lf 140752589553824)) (lf 109960223178824)) (node (node (lf 828750302433935496) (lf 1026943867054456922) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389105) (lf 7231790286609372577804) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927727) (lf 7305793463174249873470) (lf 7449927727) (lf 7449927727)) (lf 900805693421453340)) (node (node (lf 10625756950164884652048) (lf 138000521674774) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035937878814244998) (lf 792724803948953622) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7919747134) (lf 864785690750517292))) (node (node (node (lf 1630343) (lf 864791189785149494) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 1130511271360757822) (lf 130304007577771) (lf 130304007577771)) (node (lf 14161584277) (lf 909823892758544420) (lf 14161584277) (lf 14161584277)) (lf 3342681)) (node (node (lf 11879587985) (lf 1035933474257289280) (lf 11879587985) (lf 11879587985)) (node (lf 12953526455) (lf 7453250292487068925960) (lf 12953526455) (lf 12953526455)) (node (lf 128108474179749) (lf 12349472856) (lf 128108474179749) (lf 128108474179749)) (lf 7114276871)) (node (node (lf 85232590957989897410068490) (lf 1130485978969063432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 7453232280287582666764) (lf 4765294659) (lf 4765294659)) (node (lf 2023651) (lf 114362363347012) (lf 2023651) (lf 2023651)) (lf 1116978477548781596)) (node (node (lf 1335331) (lf 1130512368456482842) (lf 1335331) (lf 1335331)) (node (lf 128106595131529) (lf 1071957876451164182) (lf 128106595131529) (lf 128106595131529)) (lf 3227913) (lf 8412580083304722071596)))) (node (node (node (node (lf 1138821) (lf 1008906378532012084) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 138000521789476) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 7453250302382673575962) (lf 1679437) (lf 1679437)) (lf 3227927)) (node (node (lf 1663115) (lf 1008906378532306998) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 138004682899566) (lf 4228243495) (lf 4228243495)) (node (lf 6241869851) (lf 936842192121839654) (lf 6241869851) (lf 6241869851)) (lf 136348502523944)) (node (node (lf 10182836931262867980292) (lf 1035937872303833160) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 7453340364479616499720) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266394278) (lf 13960085592) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 900805692213329948)) (node (node (lf 88521223348365) (lf 1130494775330652172) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495683) (lf 7453205263087864905748) (lf 13490495683) (lf 13490495683)) (lf 7986798647) (lf 1026920777309929512))) (node (node (node (lf 872488965) (lf 1035937872303685684) (lf 872488965) (lf 872488965)) (node (lf 100066766635142) (lf 138000521838634) (lf 100066766635142) (lf 100066766635142)) (node (lf 647243) (lf 127553684307994) (lf 647243) (lf 647243)) (lf 3227943)) (node (node (lf 139275) (lf 7527172404258653405242) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 936830095480487944) (lf 12282388643) (lf 12282388643)) (node (lf 712783) (lf 936853187238281254) (lf 712783) (lf 712783)) (lf 100064618528822)) (node (node (lf 100615985488019) (lf 126450683035734) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309471) (lf 127557308579848) (lf 105015911309471) (lf 105015911309471)) (node (lf 60480320978986) (lf 108863999901766) (lf 60480320978986) (lf 60480320978986)) (lf 7084387479601361141788)) (node (node (lf 253975) (lf 138000521658388) (lf 253975) (lf 253975)) (node (lf 56630151028807) (lf 7453340371076686266388) (lf 56630151028807) (lf 56630151028807)) (lf 2056379) (lf 123151745499176))) (node (node (node (lf 13221601413) (lf 136347495776308) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 16846028976) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724066449) (lf 936859783905493024) (lf 114912724066449) (lf 114912724066449)) (lf 3211591)) (node (node (lf 927828394321723526) (lf 1116994970223198266) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107859607) (lf 693629115311538184) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504023779) (lf 909828291207708714) (lf 15504023779) (lf 15504023779)) (lf 109960223342664)) (node (node (lf 101165808402568) (lf 1117018059967332442) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115557171377) (lf 666609716570521612) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449960495) (lf 7453376422963449479230) (lf 7449960495) (lf 7449960495)) (lf 8265060165114212745244)) (node (node (lf 123705863954589) (lf 1130512368188047382) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 7453250300183650320406) (lf 48933166964805) (lf 48933166964805)) (lf 3162371) (lf 6863008545114027376684))) (node (node (node (lf 9740061023700435124228) (lf 8486367065097252634678) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915728511141) (lf 138002669486142) (lf 103915728511141) (lf 103915728511141)) (node (lf 14094467220) (lf 1071953479344177188) (lf 14094467220) (lf 14094467220)) (lf 3342687)) (node (node (lf 1204243) (lf 1035933474257322048) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 882802293115224072) (lf 136352328261814) (lf 136352328261814)) (node (lf 1062977070777794724) (lf 909831590145245246) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 1026943869403299936)) (node (node (lf 6862900449933387776138) (lf 1130494775062216712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644392003) (lf 909823891147931660) (lf 6644392003) (lf 6644392003)) (node (lf 2056403) (lf 114362497564742) (lf 2056403) (lf 2056403)) (lf 94564040146984)) (node (node (lf 11208532131) (lf 138004279803930) (lf 11208532131) (lf 11208532131)) (node (lf 1044945627757707400) (lf 1044939577221431318) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3178765) (lf 900814489514475564))))) (node (node (node (node (node (lf 155653) (lf 1008900880974168108) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 138000521756704) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 8781559988681230073878) (lf 58829979639883) (lf 58829979639883)) (lf 3162383)) (node (node (lf 13490004101) (lf 900819987072614454) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 1130534361507938372) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839052823) (lf 127555698196516) (lf 5839052823) (lf 5839052823)) (lf 9060401163)) (node (node (lf 5570256915) (lf 918844280918343752) (lf 5570256915) (lf 5570256915)) (node (lf 34088820293658) (lf 127555161096200) (lf 34088820293658) (lf 34088820293658)) (node (lf 531485236082032678) (lf 909834888680128580) (lf 531485236082032678) (lf 531485236082032678)) (lf 774704900767809564)) (node (node (lf 1286173) (lf 1130511267736879112) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 114361558466572) (lf 13624729795) (lf 13624729795)) (node (lf 1126035161941164210) (lf 15570960472) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 105557411659816))) (node (node (node (lf 1204359) (lf 900825483422728244) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 1130514568150859812) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323589) (lf 909828290133966874) (lf 130306155323589) (lf 130306155323589)) (lf 3195163)) (node (node (lf 81000834017446539126980612) (lf 1035927976967716918) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12886352044) (lf 792710509358055432) (lf 12886352044) (lf 12886352044)) (node (lf 6241869853) (lf 96768164036646) (lf 6241869853) (lf 6241869853)) (lf 109960223064116)) (node (node (lf 10537312389) (lf 112156226535500) (lf 10537312389) (lf 10537312389)) (node (lf 4362592315) (lf 936856483759947784) (lf 4362592315) (lf 4362592315)) (node (lf 136904835916005) (lf 891817192172601406) (lf 136904835916005) (lf 136904835916005)) (lf 1026906483658752028)) (node (node (lf 846763051944411276) (lf 1130511268005314572) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369576645) (lf 7453250299084138692628) (lf 15369576645) (lf 15369576645)) (lf 2039929) (lf 105559156588584))) (node (node (node (lf 2483134469) (lf 126450683002932) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1130514568553513002) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 7453232291282698944544) (lf 14027448523) (lf 14027448523)) (lf 3244331)) (node (node (lf 385031) (lf 9150503897146556252218) (lf 385031) (lf 385031)) (node (lf 63775231590436) (lf 828744803935240200) (lf 63775231590436) (lf 63775231590436)) (node (lf 6510288929) (lf 7453376409769309945894) (lf 6510288929) (lf 6510288929)) (lf 100064887128118)) (node (node (lf 10805764233) (lf 123152416637014) (lf 10805764233) (lf 10805764233)) (node (lf 105015844192414) (lf 5903624713299868942348) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906480301) (lf 1071967774337515594) (lf 15906480301) (lf 15906480301)) (lf 9150422815860589019164)) (node (node (lf 10671579287) (lf 138002669142036) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 936859783100186644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2105581) (lf 1026943867054456872))) (node (node (node (lf 73735) (lf 8264979114614571089974) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 138001461477438) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 7453232293481722200100) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162443)) (node (node (lf 9731940489) (lf 900825485704495168) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 792723703497785352) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876069) (lf 936859784576581674) (lf 1876069) (lf 1876069)) (lf 123154362794070)) (node (node (lf 50029725442067) (lf 1117019159479009382) (lf 50029725442067) (lf 50029725442067)) (node (lf 7121298999747529801888) (lf 828747003226963980) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040902862) (lf 909831584239665214) (lf 16040902862) (lf 16040902862)) (lf 1008892084881145884)) (node (node (lf 12953329821) (lf 1130493676758532122) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147973) (lf 1071953478404653078) (lf 128106595147973) (lf 128106595147973)) (lf 3252619) (lf 8412535047308448284716)))) (node (node (node (node (lf 286731) (lf 9150611975841031946284) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1130512368859136032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 828750302701420570) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3293455)) (node (node (lf 106507) (lf 8486421108292781178934) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 138004280164422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769417) (lf 7453367401470543560740) (lf 66526963769417) (lf 66526963769417)) (lf 85771235967004)) (node (node (lf 14161191059) (lf 1008916274136924232) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 909828288926007304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407277777063) (lf 108863463030854) (lf 131407277777063) (lf 131407277777063)) (lf 1008892084880736284)) (node (node (lf 18143888187405) (lf 137997836812296) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 936859782563315724) (lf 15235375299) (lf 15235375299)) (lf 2023543) (lf 125351036878888))) (node (node (node (lf 1335435) (lf 1026926274868150324) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 138001058676774) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027697860) (lf 7453367395972985421850) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3178785)) (node (node (lf 95118293049477) (lf 864793388808405050) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 630578720528236552) (lf 105564995944592) (lf 105564995944592)) (node (lf 12839366271999406604316) (lf 891813892429758502) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 125353386082356)) (node (node (lf 1237015) (lf 1008918473160212556) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 891787498916200456) (lf 4362592287) (lf 4362592287)) (node (lf 136355080093924) (lf 1071961177267748926) (lf 136355080093924) (lf 136355080093924)) (lf 7084369465202851627036)) (node (node (lf 2214846487) (lf 1130534357749841932) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 96766956077076) (lf 125907840311429) (lf 125907840311429)) (lf 136905775456441) (lf 109957203165224))) (node (node (node (lf 4630814725) (lf 7114276916) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 16845832368) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 855785095008075808) (lf 16040714443) (lf 16040714443)) (lf 3277119)) (node (node (lf 1302673) (lf 1116994970223034426) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 7453160220494521352200) (lf 1499191) (lf 1499191)) (node (lf 15101198496) (lf 114360350081062) (lf 15101198496) (lf 15101198496)) (lf 102263910383674)) (node (node (lf 12416458901) (lf 126450951569494) (lf 12416458901) (lf 12416458901)) (node (lf 532512) (lf 792714907673067532) (lf 532512) (lf 532512)) (node (lf 909419) (lf 15570763864) (lf 909419) (lf 909419)) (lf 8486367050803601473564)) (node (node (lf 1318945) (lf 1130493676490096662) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 7453205264187376533526) (lf 127007486189767) (lf 127007486189767)) (lf 974959) (lf 1117018059967332392))) (node (node (node (lf 1122439) (lf 9150422830154240180278) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 16846028984) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 855780697230000164) (lf 6107619411) (lf 6107619411)) (lf 3293515)) (node (node (lf 10805715081) (lf 105559156768832) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 7453232278088559411208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 63778452963364) (lf 108864000622662) (lf 63778452963364) (lf 63778452963364)) (lf 136348502523990)) (node (node (lf 85231410240267290920763402) (lf 16846028917) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933327044768) (lf 7453205258689818394636) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 811059) (lf 936857587298123844) (lf 811059) (lf 811059)) (lf 9150593952646429409308)) (node (node (lf 15100813457) (lf 138001058578458) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147913) (lf 114361558548502) (lf 128106595147913) (lf 128106595147913)) (lf 3318163) (lf 837764095804915756)))) (node (node (node (node (lf 548899) (lf 900819985864507444) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 1130534359092019232) (lf 55528894308389) (lf 55528894308389)) (node (lf 113263389532298) (lf 828753601236353050) (lf 113263389532298) (lf 113263389532298)) (lf 3277077)) (node (node (lf 1155211) (lf 1035927976699150390) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1130534361910591562) (lf 3154468903) (lf 3154468903)) (node (lf 1549304248486510664) (lf 114360215863332) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 9060401192)) (node (node (lf 14161240211) (lf 1117002666804428872) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 1071957875511640072) (lf 12685107373) (lf 12685107373)) (node (lf 135805726941383) (lf 111062486286410) (lf 135805726941383) (lf 135805726941383)) (lf 7379472334386467536924)) (node (node (lf 88521223397525) (lf 1130488178260787212) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953832472922519257092) (lf 7453178241490100633620) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 974951) (lf 864791188308672552))) (node (node (node (lf 1597603) (lf 109957203165236) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1130514568285077542) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062963875027648652) (lf 909811793030365210) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3195173)) (node (node (lf 7527046280383705464964) (lf 8486367067296275890234) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 7231790284410349322248) (lf 3557187603) (lf 3557187603)) (node (lf 794711) (lf 127555698212902) (lf 794711) (lf 794711)) (lf 864791188308672523)) (node (node (lf 84023517546408279781031942) (lf 9150593979034708475980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 1044946173351772168) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 127556503666756) (lf 61030076604459) (lf 61030076604459)) (lf 819740900128636956)) (node (node (lf 4228112411) (lf 1130493676355878932) (lf 4228112411) (lf 4228112411)) (node (lf 43435608825923) (lf 114361558532116) (lf 43435608825923) (lf 43435608825923)) (lf 140754200477880) (lf 123151745466408))) (node (node (node (lf 13221568645) (lf 1117015860944044084) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 111062486523978) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 1044939577892519968) (lf 123709085573325) (lf 123709085573325)) (lf 3195205)) (node (node (lf 1302663) (lf 1116994970223067194) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 7305604282303086018568) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 909823893161197610) (lf 6913040483) (lf 6913040483)) (lf 1008916276754251848)) (node (node (lf 87970997764232) (lf 1035951066443415642) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115691389089) (lf 7305577262904345001996) (lf 106115691389089) (lf 106115691389089)) (node (lf 909391) (lf 7453367415764194721854) (lf 909391) (lf 909391)) (lf 8265042150715703230492)) (node (node (lf 10625756967207516225564) (lf 138001058545686) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1035941177416278150) (lf 828753600967917590) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 17249018081) (lf 900814488306352172))) (node (node (node (lf 1122313) (lf 864791190053584950) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1130512370872401982) (lf 95119232770189) (lf 95119232770189)) (node (lf 1720516) (lf 114361021792292) (lf 1720516) (lf 1720516)) (lf 3178845)) (node (node (lf 14027071633) (lf 105560230510656) (lf 14027071633) (lf 14027071633)) (node (lf 136902151184567) (lf 936842190108573704) (lf 136902151184567) (lf 136902151184567)) (node (lf 1062977070778040516) (lf 15570763952) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 7114276875)) (node (node (lf 102815008792731) (lf 1130488177992351752) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 7453250294686092181516) (lf 5033730115) (lf 5033730115)) (node (lf 2023635) (lf 127557309071428) (lf 2023635) (lf 2023635)) (lf 819749693805658152)) (node (node (lf 2617548835) (lf 1130514567479771162) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 7305766419586253045782) (lf 128107132035209) (lf 128107132035209)) (lf 3260681) (lf 864785693569187884)))) (node (node (node (node (lf 1204357) (lf 1026920777309929524) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 138001058660388) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 101166882177050) (lf 42336231399437) (lf 42336231399437)) (lf 3277079)) (node (node (lf 1155085) (lf 1026920777310224438) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 138004682096728) (lf 7449468967) (lf 7449468967)) (node (lf 6107521051) (lf 101166882275366) (lf 6107521051) (lf 6107521051)) (lf 94567328546860)) (node (node (lf 1243008891726479364) (lf 109958277054536) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12684992669) (lf 936853185225015304) (lf 12684992669) (lf 12684992669)) (node (lf 8781695141208057757862) (lf 15570960560) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 918820090991247388)) (node (node (lf 103914654638221) (lf 1130496974353940492) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931139) (lf 936836693355659284) (lf 13758931139) (lf 13758931139)) (lf 7986667575) (lf 864793387331960872))) (node (node (node (lf 1409359877) (lf 1008918473160097844) (lf 1409359877) (lf 1409359877)) (node (lf 126455045701766) (lf 138001058709546) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 792723705108398112) (lf 7449731147) (lf 7449731147)) (lf 3260711)) (node (node (lf 253969) (lf 900822186095870010) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 666607517547266056) (lf 12282388627) (lf 12282388627)) (node (lf 12913153246644708950046) (lf 855775194571587622) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 100064886997046)) (node (node (lf 819742003734659206) (lf 7114276950) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144299327646) (lf 1071971069651173384) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 60480320782378) (lf 127556637884486) (lf 60480320782378) (lf 60480320782378)) (lf 7379535384781250838556)) (node (node (lf 516127) (lf 1130507970007253012) (lf 516127) (lf 516127)) (node (lf 56630687899719) (lf 7453367392674450538516) (lf 56630687899719) (lf 56630687899719)) (lf 950364) (lf 125351037190184))) (node (node (node (lf 11074183301) (lf 7379535399074901999670) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 16845766744) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085556881) (lf 114359947427872) (lf 123709085556881) (lf 123709085556881)) (lf 3227975)) (node (node (lf 1187857) (lf 7527172407557188288576) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1044919785072312328) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 114361558712362) (lf 15369789635) (lf 15369789635)) (lf 1117002667811340360)) (node (node (lf 101165808386184) (lf 126450951569498) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115557105825) (lf 1044916486805815308) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449927759) (lf 936857586895470654) (lf 7449927759) (lf 7449927759)) (lf 9150503880653881835548)) (node (node (lf 12953329823) (lf 1130514567211335702) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 101166882144278) (lf 40136939708425) (lf 40136939708425)) (lf 3187075) (lf 7084369473998944649260))) (node (node (node (lf 9740205138888510980100) (lf 864791191127326774) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 138001460691006) (lf 97318390243469) (lf 97318390243469)) (node (lf 1605780) (lf 855785095276511268) (lf 1605780) (lf 1605780)) (lf 3285391)) (node (node (lf 1543675923) (lf 105560230543424) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 891809492369981448) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 104465416519742) (lf 1892455) (lf 1892455)) (lf 1035951068658057312)) (node (node (lf 711654513434574986) (lf 1130496974085505032) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 114361021595660) (lf 13356277955) (lf 13356277955)) (node (lf 2056371) (lf 127557309087814) (lf 2056371) (lf 2056371)) (lf 1008900880973791272)) (node (node (lf 11476967587) (lf 1130534358689366042) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747592) (lf 936856484699471894) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3195149) (lf 8265042159511796252716))))) (node (node (node (node (node (lf 286725) (lf 1035922479141044268) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 138001058627616) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 114359276339222) (lf 58829979607107) (lf 58829979607107)) (lf 3211535)) (node (node (lf 13490069641) (lf 8265042165009354391606) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 1130514570432561222) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348809) (lf 1071957877390688292) (lf 53332287348809) (lf 53332287348809)) (lf 85770967089180)) (node (node (lf 10134659219) (lf 918844281186779208) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 855785093397463048) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777123) (lf 107763951403076) (lf 131407277777123) (lf 131407277777123)) (lf 85765396955164)) (node (node (lf 18143888236565) (lf 1130512367248523272) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 7453340366678639755276) (lf 14161600707) (lf 14161600707)) (node (lf 991349) (lf 130855843250264) (lf 991349) (lf 991349)) (lf 109955995041832))) (node (node (node (lf 1335431) (lf 105558888153140) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1130534359360454692) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 114361558581274) (lf 114912724033677) (lf 114912724033677)) (lf 3244315)) (node (node (lf 95118293082253) (lf 1116992771199942710) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879678096) (lf 7305541231908302716936) (lf 11879678096) (lf 11879678096)) (node (lf 6510321741) (lf 127555161341990) (lf 6510321741) (lf 6510321741)) (lf 112159246352436)) (node (node (lf 1286293) (lf 1008918473160179788) (lf 1286293) (lf 1286293)) (node (lf 35738356211759) (lf 1044942874816839688) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108608659657) (lf 909831590682116158) (lf 128108608659657) (lf 128108608659657)) (lf 85769020932124)) (node (node (lf 846764701413179532) (lf 1130512367516958732) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13490495621) (lf 891809493175287828) (lf 13490495621) (lf 13490495621)) (lf 8121139316) (lf 1026926274868150312))) (node (node (node (lf 4630618117) (lf 7114244148) (lf 4630618117) (lf 4630618117)) (node (lf 2751774756) (lf 138002669322282) (lf 2751774756) (lf 2751774756)) (node (lf 14027448519) (lf 936839992695898144) (lf 14027448519) (lf 14027448519)) (lf 3260715)) (node (node (lf 81605370723245044590002182) (lf 102260621885498) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 63775231590420) (lf 7010438362724686807048) (lf 63775231590420) (lf 63775231590420)) (node (lf 53332555800609) (lf 936857585284857894) (lf 53332555800609) (lf 53332555800609)) (lf 918836587893719098)) (node (node (lf 12416458903) (lf 1117015860944044118) (lf 12416458903) (lf 12416458903)) (node (lf 1581121) (lf 6051198665889813790732) (lf 1581121) (lf 1581121)) (node (lf 130307430383788) (lf 13960151128) (lf 130307430383788) (lf 130307430383788)) (lf 7379562406379015110684)) (node (node (lf 12819095707) (lf 1130534358286712852) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 114359142121492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2105533) (lf 1035951066443415592))) (node (node (node (lf 188423) (lf 8412553067204515938358) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 138001998348358) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 936839992964333604) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195211)) (node (node (lf 10805715085) (lf 918839882871832640) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 7231862342004387381256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 63778453209156) (lf 909820589123387434) (lf 63778453209156) (lf 63778453209156)) (lf 126452897726550)) (node (node (lf 50031738724379) (lf 137998776573974) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 7453178237092054122508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 974965) (lf 114361960693822) (lf 974965) (lf 974965)) (lf 1035913683048022044)) (node (node (lf 15100813469) (lf 1130494776270176282) (lf 15100813469) (lf 15100813469)) (node (lf 110514274869385) (lf 855785094336987158) (lf 110514274869385) (lf 110514274869385)) (lf 3260675) (lf 8486322023603420708908)))) (node (node (node (node (lf 548875) (lf 1116987273641803820) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1130514567882424352) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 7453205266386399789082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178773)) (node (node (lf 221195) (lf 9150503894947532996662) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 1130534361642156102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691900407449987498056) (lf 7453376408669798318116) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 94567328481320)) (node (node (lf 10403111059) (lf 1026930672914841672) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 114361558433800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805324288167) (lf 127556637818950) (lf 135805324288167) (lf 135805324288167)) (lf 1026906483658653724)) (node (node (lf 51129505521685) (lf 1130534357481406472) (lf 51129505521685) (lf 51129505521685)) (node (lf 8338874188302428700867) (lf 7453160227091591118868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 991351) (lf 126450682724392))) (node (node (node (lf 1597579) (lf 1116998268757737524) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1130507971215212582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936861435992506508) (lf 936856484967907354) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211553)) (node (node (lf 112711552966797) (lf 864793389076840506) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 5534689829625983565832) (lf 1466419) (lf 1466419)) (node (lf 6510305367) (lf 909828290939273254) (lf 6510305367) (lf 6510305367)) (lf 126452897726516)) (node (node (lf 10256632915856606773254) (lf 1035940071327088716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148511) (lf 1044943974328483848) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108541542600) (lf 891820490707484740) (lf 128108541542600) (lf 128108541542600)) (lf 7379517370382741323804)) (node (node (lf 4228128799) (lf 1130485979774369812) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 855785094202769428) (lf 15369543813) (lf 15369543813)) (lf 141303956185273) (lf 112156226453544))) (node (node (node (lf 9463472261) (lf 136347495645236) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 138001461411902) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 909828290536620064) (lf 16040714439) (lf 16040714439)) (lf 3309887)) (node (node (lf 1695889) (lf 1008908577555562554) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 936831194992132104) (lf 30239992635415) (lf 30239992635415)) (node (lf 17181712544) (lf 1071971071664439334) (lf 17181712544) (lf 17181712544)) (lf 105562176667712)) (node (node (lf 12416360585) (lf 1117019159478976598) (lf 12416360585) (lf 12416360585)) (node (lf 106115691421873) (lf 828743704692031500) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449960527) (lf 130854232637528) (lf 7449960527) (lf 7449960527)) (lf 864776897476165660)) (node (node (lf 53330676293661) (lf 1130494776001740822) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 792723704437309462) (lf 927851487757353094) (lf 927851487757353094)) (lf 974911) (lf 126450951569448))) (node (node (node (lf 1237127) (lf 7379562420672666271798) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 16845832280) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728707) (lf 882802294994272292) (lf 1728707) (lf 1728707)) (lf 3178841)) (node (node (lf 11879456905) (lf 1008911876090413120) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 936839991085285384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474425541) (lf 111063023878218) (lf 128108474425541) (lf 128108474425541)) (lf 123154631229530)) (node (node (lf 85232590831888008332066826) (lf 138004682154094) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602263833815416992) (lf 936836692818788364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 531488534281470002) (lf 1044943978355015748) (lf 531488534281470002) (lf 531488534281470002)) (lf 9150611967044938924060)) (node (node (lf 15101075617) (lf 1130507970409906202) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035269) (lf 101165136805910) (lf 128107132035269) (lf 128107132035269)) (lf 3178761) (lf 7379562415175108132908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100061329932340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1130494776941264932) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163810721930) (lf 7453232287984164061210) (lf 112163810721930) (lf 112163810721930)) (lf 3162391)) (node (node (lf 1269899) (lf 100062672371766) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 16846028888) (lf 4228243499) (lf 4228243499)) (node (lf 1549304248956297288) (lf 828755801064947750) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 123154362794024)) (node (node (lf 7748434236364146507923) (lf 1008916274136957000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 7231979435594699227144) (lf 12685107357) (lf 12685107357)) (node (lf 131407143297191) (lf 127556906254410) (lf 131407143297191) (lf 131407143297191)) (lf 774704903854850076)) (node (node (lf 88521223397517) (lf 1130491476795719692) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940561512800755716) (lf 936833394820726804) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 974935) (lf 100061329932328))) (node (node (node (lf 7158066364012550996100) (lf 1008916274136809524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 138002669289510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1044946174559731738) (lf 1695823) (lf 1695823)) (lf 3162407)) (node (node (lf 7527046286980976582794) (lf 864793390150582330) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 7305577260705321746440) (lf 3959873587) (lf 3959873587)) (node (lf 6107619407) (lf 1071957877524906022) (lf 6107619407) (lf 6107619407)) (lf 900819990092513334)) (node (node (lf 12282159251) (lf 123151745499222) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 8781559980984648679432) (lf 106115691405495) (lf 106115691405495)) (node (lf 58830516477995) (lf 909835988728627270) (lf 58830516477995) (lf 58830516477995)) (lf 8264961085922410414108)) (node (node (lf 253979) (lf 1130494775867523092) (lf 253979) (lf 253979)) (node (lf 56629748359235) (lf 127555698065428) (lf 56629748359235) (lf 56629748359235)) (lf 136905708339384) (lf 126450683002920))) (node (node (node (lf 10000375941) (lf 1035953265466703924) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 138002266718282) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085573321) (lf 936856485370560544) (lf 123709085573321) (lf 123709085573321)) (lf 3342661)) (node (node (lf 1695879) (lf 1008908578226700346) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 7453178234893030866952) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181475939) (lf 96768432472106) (lf 7181475939) (lf 7181475939)) (lf 1026930675263766600)) (node (node (lf 101165808402580) (lf 123152416637018) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691323553) (lf 7453151215494289850380) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449960551) (lf 936856487383826494) (lf 7449960551) (lf 7449960551)) (lf 8486403079600620503068)) (node (node (lf 10625756967207516225552) (lf 1130507970141470742) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 7453232285785140805654) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17249018049) (lf 1008900880973856812))) (node (node (node (lf 40134925950981) (lf 8265006136212335362102) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915460059277) (lf 909831586185822270) (lf 103915460059277) (lf 103915460059277)) (node (lf 1720468) (lf 96768029818916) (lf 1720468) (lf 1720468)) (lf 3211615)) (node (node (lf 14027202705) (lf 1008911876090445888) (lf 14027202705) (lf 14027202705)) (node (lf 16711622839) (lf 101166882029576) (lf 16711622839) (lf 16711622839)) (node (lf 1062977070778040484) (lf 130854233178222) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 9329000538)) (node (node (lf 102814874558611) (lf 1130491476527284232) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 101166882062348) (lf 5033746499) (lf 5033746499)) (node (lf 2023603) (lf 1071971073677705284) (lf 2023603) (lf 2023603)) (lf 864785690750451752)) (node (node (lf 2885984291) (lf 138002669191194) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747652) (lf 7453340372176197894166) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 3293449) (lf 7527172396562072010796)))) (node (node (node (node (lf 1335429) (lf 100062672109620) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1130507971080994852) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 855780696558911514) (lf 114912724082885) (lf 114912724082885)) (lf 3293463)) (node (node (lf 42334217805837) (lf 1035927976699183158) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 138004683096174) (lf 7449600047) (lf 7449600047)) (node (lf 414381199000682522) (lf 891809494383247398) (lf 414381199000682522) (lf 414381199000682522)) (lf 1026915282369413164)) (node (node (lf 10537312403) (lf 1117002666804461640) (lf 10537312403) (lf 10537312403)) (node (lf 864795044787617948) (lf 855758701897170952) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076843046387410583718) (lf 15570698328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85767678754844)) (node (node (lf 720662262378037388) (lf 138000521592844) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 7453223277486374420500) (lf 15369543875) (lf 15369543875)) (lf 16712130791) (lf 102260353220648))) (node (node (node (lf 2483101701) (lf 6040502324) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1130507971483648042) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 647239) (lf 7453223284083444187168) (lf 647239) (lf 647239)) (lf 3309863)) (node (node (lf 385041) (lf 8265042167208377647162) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 5682272789415183171592) (lf 12550824099) (lf 12550824099)) (node (lf 1843297) (lf 1044939578295173158) (lf 1843297) (lf 1843297)) (lf 1008906381149601846)) (node (node (lf 10805764245) (lf 136347495645270) (lf 10805764245) (lf 10805764245)) (node (lf 105565935583414) (lf 127552476348424) (lf 105565935583414) (lf 105565935583414)) (node (lf 58830449360938) (lf 114362766786634) (lf 58830449360938) (lf 58830449360938)) (lf 837755298638151708)) (node (node (lf 10805829787) (lf 1130511268542185492) (lf 10805829787) (lf 10805829787)) (node (lf 47834057990211) (lf 936856484565254164) (lf 47834057990211) (lf 47834057990211)) (lf 2105595) (lf 126450683035688))) (node (node (node (lf 13221666949) (lf 7527109351664846848054) (lf 13221666949) (lf 13221666949)) (node (lf 102266125508746) (lf 16846225584) (lf 102266125508746) (lf 102266125508746)) (node (lf 1008921229322191048) (lf 127557308776480) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260743)) (node (node (lf 1140957193) (lf 900825484630753344) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 7305631303900850290696) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 7453340383171314171946) (lf 15369789603) (lf 15369789603)) (lf 112159514902604)) (node (node (lf 1269787) (lf 1117019159478976602) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 8781316788803793485836) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958118) (lf 891817185730150462) (lf 1958118) (lf 1958118)) (lf 85767947468828)) (node (node (lf 15100813471) (lf 138002669158422) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964745) (lf 891809493309505558) (lf 48933166964745) (lf 48933166964745)) (lf 3195139) (lf 7379517379178834346028))) (node (node (node (lf 79791760605864921497911300) (lf 9150449851752004452406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 138004280098878) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973401671) (lf 891813892295540772) (lf 5973401671) (lf 5973401671)) (lf 3252619)) (node (node (lf 1812111379) (lf 1116998268757950528) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 909823890879496200) (lf 34638576050203) (lf 34638576050203)) (node (lf 56631493189671) (lf 127556100948030) (lf 56631493189671) (lf 56631493189671)) (lf 1117015861950873696)) (node (node (lf 837756402579759242) (lf 138000521560072) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13624713411) (lf 96766419206156) (lf 13624713411) (lf 13624713411)) (node (lf 1859795) (lf 127556637098054) (lf 1859795) (lf 1859795)) (lf 94565113888808)) (node (node (lf 12013838499) (lf 1130493677161185312) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249731208) (lf 882787996242837526) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3244301) (lf 94564040491052))))) (node (node (node (node (node (lf 548869) (lf 1116987273641672748) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1130507970812559392) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 127553415872534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3244303)) (node (node (lf 900799099506311300) (lf 918834385582129206) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 138002669551686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769431) (lf 7453340379872779288612) (lf 66526963769431) (lf 66526963769431)) (lf 85770967367708)) (node (node (lf 10403094675) (lf 918844282260521032) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 882806691161735176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135805726957799) (lf 909835988191756358) (lf 135805726957799) (lf 135805726957799)) (lf 918820090991149084)) (node (node (lf 18143888236557) (lf 1130514566271811592) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 7453367388276404027404) (lf 15235342531) (lf 15235342531)) (lf 958565) (lf 5771788328))) (node (node (node (lf 1597575) (lf 105559156588596) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 1130496976098770982) (lf 30239321546787) (lf 30239321546787)) (node (lf 130306155323533) (lf 7453340374375221149722) (lf 130306155323533) (lf 130306155323533)) (lf 3277083)) (node (node (lf 112710479126669) (lf 7379562422871689527354) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995944592) (lf 7453115184498247565320) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321693) (lf 855785095410728998) (lf 6510321693) (lf 6510321693)) (lf 9060401204)) (node (node (lf 1220741) (lf 1026932871938097228) (lf 1220741) (lf 1220741)) (node (lf 4362592311) (lf 7453376393276635529224) (lf 4362592311) (lf 4362592311)) (node (lf 136904835915977) (lf 114361961480254) (lf 136904835915977) (lf 136904835915977)) (lf 1116978477548339228)) (node (node (lf 1302559) (lf 1130514566540247052) (lf 1302559) (lf 1302559)) (node (lf 15369609413) (lf 909823891684802580) (lf 15369609413) (lf 15369609413)) (lf 8121122904) (lf 105560230330408))) (node (node (node (lf 2483200005) (lf 136347495612468) (lf 2483200005) (lf 2483200005)) (node (lf 2751774728) (lf 138004279935018) (lf 2751774728) (lf 2751774728)) (node (lf 16040730831) (lf 7453250305681208459296) (lf 16040730831) (lf 16040730831)) (lf 3309867)) (node (node (lf 1187979) (lf 1008908577555529786) (lf 1187979) (lf 1187979)) (node (lf 522446697188851732) (lf 7231799291609604079624) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 141302345375905) (lf 936859784308146214) (lf 141302345375905) (lf 141302345375905)) (lf 102263910252602)) (node (node (lf 12416376969) (lf 125351439925334) (lf 12416376969) (lf 12416376969)) (node (lf 532542) (lf 6124985642184786214924) (lf 532542) (lf 532542)) (node (lf 1957999) (lf 15570960568) (lf 1957999) (lf 1957999)) (lf 864776896402423836)) (node (node (lf 12819095703) (lf 1130488178931875862) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 127557308678164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941693) (lf 123152416636968))) (node (node (node (lf 319495) (lf 8486340043499488362550) (lf 319495) (lf 319495)) (node (lf 3020242980) (lf 138002266783818) (lf 3020242980) (lf 3020242980)) (node (lf 1008921229187940496) (lf 7453250307880231714852) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244363)) (node (node (lf 11879456909) (lf 8265060184905422045248) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 936838891573641224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 63778453209124) (lf 104465954111550) (lf 63778453209124) (lf 63778453209124)) (lf 126450683002891)) (node (node (lf 32437673615379) (lf 16845766773) (lf 32437673615379) (lf 32437673615379)) (node (lf 9445602264933595545760) (lf 936833394283855884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 958563) (lf 127556100227134) (lf 958563) (lf 958563)) (lf 85769021243420)) (node (node (lf 123705863938193) (lf 1130496975293464602) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107132035271) (lf 891813891356016662) (lf 128107132035271) (lf 128107132035271)) (lf 3285391) (lf 7084387488397454164012)))) (node (node (node (node (lf 286739) (lf 837769590141796404) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 138002669240352) (lf 29140078370853) (lf 29140078370853)) (node (lf 927853687049044106) (lf 936836693758312474) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195157)) (node (node (lf 352267) (lf 100061598629942) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 138002669584458) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549291054346977352) (lf 936857585150640164) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 102263641554984)) (node (node (lf 12013723795) (lf 1035937872303800392) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 101164197281800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608413863) (lf 1071965574777389126) (lf 128108608413863) (lf 128108608413863)) (lf 85769020833820)) (node (node (lf 51129237020685) (lf 1130484879725854732) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 936831195797438484) (lf 1613893) (lf 1613893)) (lf 8121147495) (lf 136347495333928))) (node (node (node (lf 1335443) (lf 918844280247222324) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1130511269750145062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027697804) (lf 7453376403172240179226) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3244321)) (node (node (lf 6346382602072256233604) (lf 8265006138411358617658) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 792714907404632072) (lf 3691421747) (lf 3691421747)) (node (lf 6510305359) (lf 114361558679590) (lf 6510305359) (lf 6510305359)) (lf 136348502523956)) (node (node (lf 10256777031044682629126) (lf 1117004865827717196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228341815) (lf 936859782294880264) (lf 4228341815) (lf 4228341815)) (node (lf 136355080093896) (lf 114362364133444) (lf 136355080093896) (lf 136355080093896)) (lf 7527091322972686172188)) (node (node (lf 270367) (lf 1130488178797658132) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 891813891221798932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140754200477928) (lf 1008918473160097832))) (node (node (node (lf 10000343173) (lf 1026943867054456884) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 138001864065092) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071971074416656582) (lf 127555698163744) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3350935)) (node (node (lf 1302667) (lf 1035930175722438714) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 675614716802023432) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589553824) (lf 101166882308138) (lf 140752589553824) (lf 140752589553824)) (lf 105562176700480)) (node (node (lf 12416458889) (lf 136347495776342) (lf 12416458889) (lf 12416458889)) (node (lf 106115691421857) (lf 7010429357724455305228) (lf 106115691421857) (lf 106115691421857)) (node (lf 909415) (lf 130857454469230) (lf 909415) (lf 909415)) (lf 7527172387765978988572)) (node (node (lf 10625612834976808796176) (lf 1130496975025029142) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486430125394151096454) (lf 7453223278585886048278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909375) (lf 819749693805723692))) (node (node (node (lf 1368199) (lf 7527136373262611120182) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 138004682702958) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 891809494249029668) (lf 1728659) (lf 1728659)) (lf 3277145)) (node (node (lf 14026940553) (lf 1026926274868330560) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 792727002032717832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307766132933) (lf 13960151216) (lf 130307766132933) (lf 130307766132933)) (lf 126453166162010)) (node (node (lf 85232590957989897477251082) (lf 1130480481410842632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 828753600296828940) (lf 1597507) (lf 1597507)) (node (lf 2056439) (lf 936859786321412164) (lf 2056439) (lf 2056439)) (lf 1035913683316555804)) (node (node (lf 8265006124671624773776) (lf 1130511268944838682) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912455598217) (lf 127555698081814) (lf 114912455598217) (lf 114912455598217)) (lf 3211529) (lf 864785692495446060)))) (node (node (node (node (lf 1106053) (lf 100061598367796) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1130496975964553252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113263322349706) (lf 936839992293244954) (lf 113263322349706) (lf 113263322349706)) (lf 3211543)) (node (node (lf 1400971) (lf 1116992771199778870) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 15570960501) (lf 7449468971) (lf 7449468971)) (node (lf 6241869899) (lf 7453250308979743342630) (lf 6241869899) (lf 6241869899)) (lf 126452897726504)) (node (node (lf 1220629) (lf 1026930672914874440) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 7305766411889671651336) (lf 12953559213) (lf 12953559213)) (node (lf 9076870068535266394310) (lf 1071967773800644682) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 8412490002516081475612)) (node (node (lf 86322065875085) (lf 1130493675819008012) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342723) (lf 828750302298767380) (lf 112713432342723) (lf 112713432342723)) (lf 974903) (lf 100061598367784))) (node (node (node (lf 1089541) (lf 1026930672914726964) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1130534359494672422) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 8781559990880253329434) (lf 5302214727) (lf 5302214727)) (lf 3211559)) (node (node (lf 7527046286980775231620) (lf 9150449853951027707962) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550856883) (lf 7453151213295266594824) (lf 12550856883) (lf 12550856883)) (node (lf 745559) (lf 7453340380972290916390) (lf 745559) (lf 745559)) (lf 918834388870463542)) (node (node (lf 12282224791) (lf 125351037190230) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 114358336815112) (lf 106115691372703) (lf 106115691372703)) (node (lf 60480320979018) (lf 114362498351174) (lf 60480320979018) (lf 60480320979018)) (lf 8486322014807327686684)) (node (node (lf 4228112407) (lf 1130496974890811412) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 7305766418486741418004) (lf 47834058006599) (lf 47834058006599)) (lf 140754200363192) (lf 7114244136))) (node (node (node (lf 11074117765) (lf 1117018059967332404) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 13960085621) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556937) (lf 7453376406470775062560) (lf 123709085556937) (lf 123709085556937)) (lf 3162439)) (node (node (lf 1695903) (lf 1035930175990972474) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 936833394015420424) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 855785095679164458) (lf 7181492323) (lf 7181492323)) (lf 1035937874518523976)) (node (node (lf 101165137297544) (lf 1117015860944044122) (lf 101165137297544) (lf 101165137297544)) (node (lf 141300197744801) (lf 936830095748923404) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076833871) (lf 882809986475393086) (lf 61030076833871) (lf 61030076833871)) (lf 918820091930968092)) (node (node (lf 10805829789) (lf 1130511268676403222) (lf 10805829789) (lf 10805829789)) (node (lf 1646665) (lf 936839992024809494) (lf 1646665) (lf 1646665)) (lf 17248821441) (lf 1116987273641361452))) (node (node (node (lf 40134926016521) (lf 8412580088802280210486) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125901) (lf 1130514569895690302) (lf 130303739125901) (lf 130303739125901)) (node (lf 14094467220) (lf 127555161325604) (lf 14094467220) (lf 14094467220)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 1026926274868363328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711688377) (lf 855780695350951944) (lf 16711688377) (lf 16711688377)) (node (lf 1062975421309026468) (lf 891817191635730494) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 136348770959450)) (node (node (lf 102815008776339) (lf 1130493675550572552) (lf 102815008776339) (lf 102815008776339)) (node (lf 5570650179) (lf 891809492638416908) (lf 5570650179) (lf 5570650179)) (node (lf 2056419) (lf 127556502880324) (lf 2056419) (lf 2056419)) (lf 900814488306286632)) (node (node (lf 2886000675) (lf 137999044771866) (lf 2886000675) (lf 2886000675)) (node (lf 936859236700815496) (lf 855766398478565398) (lf 936859236700815496) (lf 936859236700815496)) (lf 3326217) (lf 900814489246040108)))) (node (node (node (node (lf 1597573) (lf 864793387331960884) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 1130511269615927332) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 891809493577941018) (lf 114912724082829) (lf 114912724082829)) (lf 3326231)) (node (node (lf 80999653353768227677749252) (lf 100062672404534) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 5460866824533992112136) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321755) (lf 909823892892762150) (lf 6510321755) (lf 6510321755)) (lf 94567328989228)) (node (node (lf 1220755) (lf 1008916274808094792) (lf 1220755) (lf 1220755)) (node (lf 1564735) (lf 1044939576281907208) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 130853695766616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85767947190300)) (node (node (lf 846764701413228692) (lf 138001058463756) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13758963909) (lf 828753600833699860) (lf 13758963909) (lf 13758963909)) (lf 16712130743) (lf 102260621656104))) (node (node (node (lf 4630585349) (lf 123151745466420) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375686) (lf 1130511270018580522) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731143) (lf 936838893184253984) (lf 7449731143) (lf 7449731143)) (lf 3162411)) (node (node (lf 647185) (lf 8486403096093294919738) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 6272568599774962565128) (lf 12550824083) (lf 12550824083)) (node (lf 6510321753) (lf 7453367402570055188518) (lf 6510321753) (lf 6510321753)) (lf 1026920779659116598)) (node (node (lf 10134659209) (lf 1026943867054456918) (lf 10134659209) (lf 10134659209)) (node (lf 105565935583390) (lf 5534689831825006821388) (lf 105565935583390) (lf 105565935583390)) (node (lf 15906676941) (lf 111063023157322) (lf 15906676941) (lf 15906676941)) (lf 8264979100320919928860)) (node (node (lf 10805829783) (lf 1130512368053829652) (lf 10805829783) (lf 10805829783)) (node (lf 56630151012419) (lf 882786896731209748) (lf 56630151012419) (lf 56630151012419)) (lf 2056429) (lf 7114276904))) (node (node (node (lf 13221798021) (lf 837769592020877366) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 130853695823982) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8265082710607389065360) (lf 1071944679627096096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3293511)) (node (node (lf 2214731789) (lf 8265042170506912530496) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 7453205256490795139080) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007363) (lf 7453367404769078444074) (lf 15504007363) (lf 15504007363)) (lf 1008918476045942860)) (node (node (lf 32437673631771) (lf 136347495776346) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695665) (lf 7453160222693544607756) (lf 141300197695665) (lf 141300197695665)) (node (lf 1958094) (lf 1044943977952362558) (lf 1958094) (lf 1958094)) (lf 1008892084881113116)) (node (node (lf 123708011454623) (lf 1130534358420930582) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166948361) (lf 909823891819020310) (lf 48933166948361) (lf 48933166948361)) (lf 3219847) (lf 819749696221659180))) (node (node (node (lf 9740205152082650513412) (lf 7527172402059630149686) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 1130534361105285182) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973401623) (lf 909828290805055524) (lf 5973401623) (lf 5973401623)) (lf 3187075)) (node (node (lf 1812127763) (lf 1008911876761583680) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 114361021562888) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 1071961176730878014) (lf 61029808136231) (lf 61029808136231)) (lf 1035953267681312868)) (node (node (lf 837755303000948874) (lf 138001058430984) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161584323) (lf 855785093665898508) (lf 14161584323) (lf 14161584323)) (node (lf 1859763) (lf 1071984267951456326) (lf 1859763) (lf 1859763)) (lf 1116987273641295912)) (node (node (lf 15235063971) (lf 1130494776672829472) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1044943975268007958) (lf 1663051) (lf 1663051)) (lf 3260685) (lf 1008900880974135340))))))
set_option maxRecDepth 524288 in
private def p28002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x228a74cc5b90af615bc0e08e1b05d60d0a74bca3309fe2a1274ac6810bf53a4e4f289f309fe37044f84e9180ae02ba747c08f00ce07dc73a82530c6e3a3634086409cb3396431c4e8b80ce39d2744c1a9030e031405086030cfe17e2743c093009a02ba742c5b90a96235a741c5c102863a0609f819e9cff1704026804f0345380e2218e029cfb10ec21f8a848bc7178c73dc607018939e633e865a8c6b18d473a465f8c7a19dc32f4e7780ce01a45184e7583ee08ba701c0931c0539ce1ba8e7189060f1a737cdd51cdb00bc1304e6b9bfe280a734c43b087e399e52a8dc114a13996299837509361032111c0950445398e30c812c9cc303e407f8e1513cd393e03c800302591c560288daa8cd319a45258e351c0e01bc2e085b905aa386c1a18239019e035c0e2803303f2068420b8a0313d2267450c8a3914aa061c24d82650e2919a6037866903f2393a72fce5b0189179e2f380c49cbb19f430c4e5b8c32396633e86068bcf179c3044e57811a023c4f34e5580ae0872729c093033237ca728c67f0c2919a6334806f1c9f08e416a8a4a9c33019470c4e4d80ca00f40708e4b80f239260628df79bee17b271ec4830265378603782d5047119a62e085bf0126379414485db003a00cc6f080cb01ae069c05980af082e10640c18a39005e38540478e3d13d2295407f8441093614cc205866902d9391e33d86269bc317042df80931bca0a242de85b9067e0d0c16a8de106da078c0574e3d8b7238f41a182d505c2274a71ec1c713a137862e085bd0b72032c0728de0943f287c4bb83db144137962dc8e488bb717042df85b91bca176c0498e3d053e391c1448e4984020982723c29f1c2629ba722c4fb078d390e1a281ce9c7f084c49f4e138b720d44700c2d506790a7e71e8a250bb60a7c2bc8a371c02090c4c68a9d00d601340438e0987e211ca700ce01146e29847098de50bb609bc5248293011e019c2dc8df1018a181c2f186391bf60b2c7044e13946e37942ed8a6104de29241498e3d0aee15ec1058e27142628940f98093053e16e4070898d1532013471f81c7038a277c4fd80ff1c263826704833c9c27019c1658e129c8318ec2f3c5e70c3604b271fc06b0b7215ec2bc85770ade0d0c19f80d906a2110c2228d9d05d60e3409a8db29c7b176c6f2827b14c138de1a282cb0679383670686349c5706c40964dff832a38822efc67f0c69176e2ed80cf1c79176e4d58de51c6a389c50980df011638dc5248e2b1c7a034c0e381c513be27ec0c380ff00ca37c46ff8e17018a0a4c51b8239059604b430a86170bb6177c315862303a212c40b64e3d9bca38d42dc8e3c9c57379471a85b91c5638f6704833e9c5726ac6f28e351c4e284c0178e1513f6061c71b8a490b8216fc14781f9146e0a4c033803301be37fc04580d7038e105c4ef8a931be203fc24d8e2a9c771a043114e379356379471a8e271426037c6ff808b04c616e41358261144a00bc01980431c2a27ec0c3809f0bf2176c3108e37067e035c0e3841713be2a4c07f8e39893605b271bcde51c1238d62e085bf1c6716e414682911c63025c719429f9bca17042df85b9018e032c19f829f1c620a341488e3383f60982718c0e9153138be20f8a989c5b19fc32b4e2b82da03143118e298d021812713c1c10b720d5419f46698c4e19ec3344e258c56074270bc0ff00ca385a711c5b9067e03641a28435039e03146fb862a9c4316e470fc09502f937d66fa8187012626aa70ec57b0ade01b403782eb1bd9386e2dc81c106a60cfa70cc0ff018a385e30186050c0e176c2ef85e30c56188c30c81d102da12b40974e15838a3752709c12d045a384630d867b0c75383e09680790c2a383633f85ec9c171a043074e0986a229ba703c5b91c0b025c12e4e03883e104a2f5c5eb0c7937e631e80c50bd6182a111c5b91bf1087e10f801d044538066ff8a13034e16e419f835514c137fe0d385b9035206ac4fd89df1bfb02546fc4dfb83ee08b26fcc10d030137de33f86029beb060c0c28187138a26ac6f9c055015d37c621e84391bdf2a346e08a929bdb16e406983429bd716e46f4c0cb0685379e0fc82389bcb29841528de381ea2a626f0c36d067d377e2df857700a2014c27b4ddd80e20dec1e84ddb806608726ecc0531b39375e1d184729bab16e46e9c095030116962c685a49ba3035c19f4205840608142c14dcf8a4e16ba6e6c0a70865372e1cf84729b93167c2ea82f30b65371e0fe80349b8b14fc1d3842a88cf174c2d7445d88ba03342334dc39b7a025c0fd825a9b8302642248383082d36fe2e985b6861b16e4189830c9b7b16e41864dbb862e17226dcc071079936de32e8db58cf6186a6d9c0d101aa00d2275c58709d507f60fe81ff0b0536c60388449079936be03885af0b3a0f526d6c59d0b6936ae03583f3010d36a6298852d0b3a16cc2de85829b4f01ac07680869b4b01ac1f880869b4703c41ae82a8898f131c2e44da18936261a207c09906fa103a6cfc44500e20f841bd83ce9b3b01ac07783ef010d366e035844507d20f3a207c41d0886103a6ccc44507d20f326cbc5430af2365618d85c89b270c642e44d91880214ea6c7c5850b4936362a185c8893b1284200849c9b17174c6c4c2f50b65361e089817a891311b42378034890f121c440848b1121121e24384891109) (q (ReplayFast.packedGroup 6 0x69c06780630b7239c27a5c0c102ba1fac0de81c5034e035c06780630b72281c50e80e104be28f42ab867b0c3618c4738c12d039e03e47a540c182ba1fac0de81c5034e035c06780631e060b3c0608a07048608a411580e1149a287412f8a3d011e157c53f84410a66031453b86071b82105c33e8a7306de196c7384f038446071478189d49ea70d147a8c26305413d3e79689909e9b10e421e89db1b822762060c1bd038a033c03185b9059e3b5450380e100f217b42f7867f0d02180c30a85fb1e8e03041498a4d147a3b6c796826104c62684017809f1e97060c0bf4f47838a06f450380e1034e018c7a389bb01f604bc2418a731b8229dc0488f49887203127a3c1c5037a281c07081a701ae033c03185b91da6041c4d0817f0116060c0628439087a3ad453b4f45949a0b3c4e84f39834e032c2e085bf051e27f4721ce430541155e14981f7011e182431d80c5046a13ec2ab8f389e87036c07080dd13c2264c7a0c35d0e993b662dc8ed89e7f03fc0d8808f05fa0b3c0b58f21116b3974312487b90f622d279ec6770c8d38c62dc8a191c6228e2305c1f70c160ccc17e864d8b9e157c4fd460b8c92193433e86770c72182c11a8f3b818a13ec2208f398ac237c279bcf3713f5097e0fd825e9e6f0bf45244f35882e2952799c1fb0519198632786609e63039c7968a27052a28b4797c35105513cb604985b904de0972795c60501893b5e07080dd13fe3b5c4cc4f2981fa03ec4f28223139938062dc8e009e4f025c6f24f258306061c44f899e84bf16e404b826b04bd3c8e75781ce9bc307e46f049b980c6037479149b3807200ec4d9898f113e26e2791c09f00f63ab42fe4f2181fe04b2775c2fd04a138562dc8e149c6b01bc6f34e15838a0cfa46cc08f04a11fae392881d0fd6385448088d89c2b088c04a85c10af615bc2df81bd1bfe38d477582e88fd71fac392881d00e63854790815105e228640bec0950b8216e415080cb01ce05f46ea810703493c8639287eb1c2a02542dc81bd02fa078c0f082a114313856392881d1e3e0874111857b0ade00bc0fc8e1505dd3c7e04a85c10b72006c02d805702fe06040de81a49dd70bbc6f28da305191fae3f589018b0a16923f9c323068d1fae775820d0e4a088c04a881d0b7223640de8dd51bfe00bc4808845041e292c3f5880d06060bcc3f94a4b8b8216fc2dc8261051d24062bd856f05d2389c52548d98e4a207403988d902a20bd442c48d9903a1c94039815105ea0bc42dc89010606236278ec2891e370a3c763c0e705510546111857b0ade054476382e89e33173c78bc55f14253c5630a867f1e27183408d4f0580c603840d581cf025a3bee72e862e9de319ec3224ee581960aa2392c72513d126be2de8efa8e4b3b947718ee5103a15ec2b78ef11dca1c9478289ae9e2301c42228f0f86f60f32772cee505513bf632386770c013b9607a89f49d77278c74fc0e70e9b09ec1504725903a27ac178872513d21d0607882a88e4b27ac40e89e10e4a06b474f82d713d91c964f485c1022e067c4f5881d05e21c94762889f13c6039c04982cb0e9a27b477282d9138e379415080651d76279c72b82630c360a540fa867b0e813b9640e89eb05e23bac4f28ee504863a460a389728e9b27a42e08117033e27ac40e82f10e4a3b1444f89e301ce0b2c16a82d713ca271c150806703e63aec131826f0c36279c72b867b05261d0632282528e4b16e4392874d0e820c0e15883230605227e04980e704f63a4244ace2713d1207640e8efd065e227c25b88948bd3191c00a86770bd13c0e1118f029e1b173c4ef4f0b84f60a92784c3a709ed37de0628df700f53c1e00d804d034a05fa44ac32f11293c162e085bd028204f41b34f0381ae173c780c55f13bd207640e8efd8b723bf44684eff8b720d4419e4efd896e232277dc4c308fe13344a14ef98a4613d2422c84b096e211277bc5971b1d207640e82b506053bd672e8642903b2074779c2b106053bc617882e89ddf182c0624e359c4e38d2776c22313d53bae3df84b70f6d3ba62c482b105893b9e20b8a769dc3098451e48d58b72234425888d490f70d142dc887b1dc13b964f289ed0af615bc2dc89c705de0b3c43d88689dc70d444f5487b865e0c8c43d4ee1864e21a276fc2b105853b7653b843b14fd3b6e04a85b904b93b660e283429daf06f46ff42238386088a769c0950b723b4a76ac0950b7200e401d89a113763b4e083819702fd394e0728e529da3111c2af4ecf93ce14cc4f94da19b4225ca730c44701b138f60328a411cc206e471e4ecd9d860d0a754c43d08723aa2765c5b9038e0b5c1a14ec981c63a1a763c1071c2937ce06580cf1be53b167628ec7131e06144c94ec78316061c4d74ec5936227840c489949d87035c2af4e9f9d3e271c0d489c89d83152c2ed4ebf8af23af60a684749d7704b407f80fb135d156e03386090c7603142ad82349c53094c0628e290c8118fe33f863e9d73290c6e08a409d6f152c3e64eb588263a8c20c803901413ace33e86389d6304b44e74eaf8c5e3ab633e85f09cdf261c6e08984811316e4044808d011e279451381c51cdd3aae0c181ce9d5328cc6e08a309d4f01940628e5b02653a9607c80ff1c2a2792751c0991b82104c4d2841f150d3a860a7897a9d3f06ac0d889e09d3b11fc49d4e9b8a9e) (ReplayFast.packedGroup 6 0x33c2dc81f103ee3b8250ac1cb025603040e44557884a02c2125c34501c203040d380cb00c6092c11889e5011a3c8430a861b0cfe19ec2fc86091d52031450f8a15007a28a451582a11e62098c2ab8998943f03044f2808d068a03840658a29113e0a844cc8263136b00e42ab42318182032c11882a913d108c60d3823101c2018c0468f210c2a186c33f867b0bda182431d8ee5133a0c9401c824300f117ee27d85628aaf061c04f45159492097c512423181c2069c06580630a2a023479086150c3619fc33d85ed0c1218ec118824305520c960d380d71c6207dc14980c5046a39a427d856314c1092e1a281cb018217040d0824b0a2a02342e081cb0182068403181a70a2a3c8430c867d0c4a03fc0c18e39064908c607081a701ae018c2fa807905260a6c002803d1c6208c479684fb0ac6292228ac0e10182069c28a85f5052627a479689e68a2b03041218556864b03040d38063064a19ec30d8f21026227cc6e0848313e10c960e580e10be6145419245579d7627a228ac5c1039603040d080d7019e00fc28a84131c0610845404515807a1452192c5c1018206840cf806300e601e403d8243064a14565118e9f14a90c9602a80d7019e370420984170842287c0568dda849717040e580c10342060c0d3806313ca023407f8f210c3219f4312816d093628cc7018a348183069c06b80cf0af615bc2dc8223038a06f40608f03064a092c1778ed7145a27fc79d8f17144e3b6c1308263005e00cc0bf8417030628cc04885151ec228a47af8f2d0cf626642ff809e8a2b3cec76b81cf1e0a18c4794867b136a17fc769809f1331092e06b8f270a2a2a2c1254515811e022c048899b1486380c522424b9e4e0c9478181bd038a069c031824b147a28040708557018a181c28a867d0006398a2abcf2701ae0a742af8a488a2b3c0c0de8f271402038419281a70196033c03185b90c06181c33f867d0bf218ac30c812d1ce203e41a2817f1472060c1508e4504c6027a125c557064a3c0c0e281a700c6092c0018ed5025a0a5472f424b8aae0c9478181c5034e035c06980cf00c616e4125817f005e00c407c8417025a186c33d86090cba031414a8297047629dc53f84fb0a2a39cc539455781ba17ea125c1bd0496155c0e2824b1e72060c1928f03037a069c03180c50c06181c33f867d0c5618640988f1f14053ce614a8a4c8497060c0e281a701ae018c12585fb1c8a031414a82970abe29fa722c3251e0606f40d380630c06181c33f867d0c561864096813101f6391478fc4b303a139164ca8ed3136117ee0ae87eb037a035c0708a0f132a380c7228a0c8497060c793815d0fd606f40d38063013603742fd82630496099406286030cfe18ac79c81f91e3e08722fdc0dd064a3c0c0e281a701ae034c031809f137217f42fd83d70cfa1a0430c8605026203142418295052e29cc53f851507a5291e28a8562864b03040de81c5034e035c06780630b72291c76b8a2d13fe3aa479d8f17144e3b6c1308263005e00cc0bf8417030628cc04883250d0217ec04f89991e5a28a2192c6050c5a031419281ce9e2f030475481c5145a3b5c0ae87eb034e035c031808f052a0314303867d0cb63c5c51985331e8f157c51b4f3b807200ec4cc8ed313693c5e0608ea91e06035c06780631b82105c518836f06fa120c1e083db145d291e06b8a47151711042af8df0948f3c9c78181c51516195c32d865d0cfe19f433d85f90c0e186c5238a3d1e8e0a5c53f8e0f14f9291e545865b0cfa181c79381bd034e018c78b8a0101c23cec52380911c1e03147a5c29d14913c5e545865b0cfa181c0ae87eb037a069c06b8063011e0a5406280e11e7639162998f169443035c067806300e6288c6e0841714420dbc1be8483143e0f02545ca8b1e75090606b80d3019e29dc6e0841714e600cc1b784831c8a090279dcf27059606f40e281a701ae034c06780630b7208e4017803302fe105c0c18a0d14ee290c070808f052a0314301867f0c560c9c0e74a8b9e4e0b2c781815d0fd6034c0318a8b0a6608fc52384fb0a1e39cc5204a8b85963c0c0698063047e13ec7398a8b151a143c54e4a8b8a2a383c5454f1987b60f0a727c4fb047539061a282a89c1f035c285856281833c0c0de8e410182155e0708a02818339040608223038a15ec2b7822505de05743f581bd034e035c0318e0f048629345018e310aae19ec30d86311ebe3d847384e0f8182069c7aa82990beb018c2fa86770c7a08b400780051c1d39067208f188beb018c2fa861d1c9d39067a58f55053203040de81a700c6038406e89951da63cb44d88a0101f639046fd4f199e963d5414c80c1034e035c0318f190cf6182431d822d0466002c79d4f63888237c278ccf4b1eaa03047b18f5f1e31396672c82329e3306f406b8f189ec73d2c0608223038a15ec2b7822505de1e5a7aac0c1038a06f40d380cf00c616e476a8a0701c201e42f685f10cfe19f430a862f025a04c407c84b31ea93d862dc832310c13d7e318861b034e033c03185b9025a04c407c84ad1eab05fc0c181d09e97032c15481bd04863d5c06b83451e963d547af855f0b9e28927afc25f01ae157c7aec5cf14913d6e33d864a9eb3280412f89fc9eaf032c07080dd13fa3c2c4ca4f55818205743f581bd034e035c03185570cf6186c3188f191ce3))) (q (q (ReplayFast.packedGroup 6 0x3c9c06089a58fd6266676789fa881b14cc20649658642073a359c2951e95195e21e8ec3018200047938e57034e035c06980cf00c6104c20b841d0cae292451f829d0c9a031232bc43d1d8603040008f271cae069c0698063052a031432685cf15051936303867d0cb60dbc019806307b6393c1e1463d859608e230ace1313a517ee00085fb149a19a47078a5c80270a5417e8011002605c420282568bf729740008e0f0483173c5304075834e01d406286070cfa196c53b82411b820b2c53984831d4d172e0008f27147a030472b80d7019e018c01e81f5002a094c1b785331dcd155e73e8a8d086e2a4a1bcc6030189089e7018a768003035c2af800080eb10e421e8a771b8229ca000c001038e01d4044c08905360a745164089946e0a6453f4075844e00040df81c70182069c06780630b7201d451b89fb142629fc6f8808d018a180c33f85ed0112292413081fb1bb62892044c0c113f602340d380631be2031430286810c82188c06b80cb019e0bf40fb825104c637d40b5816f0006126c549841308323a2403ec9ab1c062a6203ac2270002071c03e807506f202242e58557048638c22e5c1c70b9e287a2abc441034e018c04681c7064a13fc2e784fb01ae034c06785b914e628f4130803307a90de600081c701820dde2e789ec80eb01f4060807513d101f622082270182069c06b80cf00c60ddc3f589e500fa395c4f38ecf018a14cc6e084170c0e3a4c4f8836f06fa19f44f7865b1e3101f606081a701ae034c06780630b720984796825f006607c44c989e3011600e412180c5064a180c27d84ff0cfe27c42f6807c86ef11041138001037e069c031808d018a180c33f85ed00ea0ddc4ff8ddb1eb10dde2208227034e018c04680c500ea180c33f85f90002071c2e7808d019e16e451e825d1e5a098c4da89a080eb110411381a700c6023406286070cfa18e432d86050d021994301867f0bf200040df81c701ae033c1bb8dc10826105c20c836f06f20df470185570b9601d44d281871d69172e0468a2f133200fc0c380a080eb023403184ff1cea0f0c03a83db1d12268a2abc06313fe282c50484ff1e310de600081c70b9e29e21bbc08d088216e42e7896914ee126c29988d1081a0bfc119c5cb0465077e2dc81df140d089e00081bf038e03042dc80e101ba27845038a13140626545078f2d1c0628040efca0d05fa14cc24d88d08003000406081a7019e018c2dc89c7139a02340ef8f4d044e273c130803303f6272c1218ec313be0a6c1bb832501ba3d3c4e8437781ae034c27d84ff07aa2762192cdf9045d089e00080d71e0200044e682931e9a03044e3808d12ca069c03185b9044e276c24d853311a2172c2e782ff13aa3a644e480e1018a18143408665081a08ce1bb83790ad9089e06b80cf00c63704209841713b210641b7837d09fe275c01f83db0786195c33f86510725077e06785b903e207dc13089ce800315ec2b7812b0002089c2ab8615063e0bbc2fd864d063e04ac06081c901fe0b3c14c80d7019e018c2dc832505fa077c119822d09f607c42b182611eb9077e0d3863d0cee187409984b3096e08a40ef88988c9b0304305c0d70c9917ee16782990182069c06b8063048617ec4f089eb13d2278c1ae825f1e861acc30589e68bf7090c1678299034e035c031808d142a280c7ab8f5903ee0bf419986490c9619f433d86390ab608d42fd8a12942b090c167832505fa38c450a835d04520594258872b03b221d250aca3b04be286a192c5b9064a218230ac0010c2a281c5318a4d06ba2852536c5331479185609580011d32032c5028f2f1405155e2ab8345000204ac0658a151d32185250ac0cb0552293203ec3cf07ae01f22abc227025615ec2b7831f05de155a3c8c3230f2127de13182508c2b0aa45014557859e3d8419183258b7212dc42f424b864e217a118c3271ec1089e06b82271e8d08a62dc8873065e22b2113c00113fe04ac74c80898b9e28b2000c24b142a0004113808905963bfc5154089844e092c50a80011d523a9404480c113ca03840d380d700c63c84782861b030e19ec4cc86091e5a031451382971e8d089e50a824b1452000607080c1034e035c067806304620c9470b85570c5e18c433e867b0bc217c430c86390c12000403c8229044e27a404680ff018a005421c836f1e69000607081a701ae018c0008003007204bc30a8229018a120c21c8ea314a9185607080d701a6018c04083d71c620a4c73a848309f60f4c5284557864a08c407081a700c6073c0c189f70c2a186c33f867b0bda18245368079006e00e401f80cb019e2674527855714b129b607080c1034e018c11489e9011a031452c8e691da229824fbc1a701c20754060806314da130c4fb4e17864a038406081a700c6376c2f685f10cfe19f430a862f03aa27a4536c1a701fe12cc097499f84c637ca192c2310596038406081a700c63bfc4f580ff064a286c6ed85ed0cfe1854097847f14d90c9606089eb011a03840d380d7019e018c12f8f251476073c70b82930c62031433d8439087a17fc75a8a668463030419289e913d60d441184325834e0384031808d01fe3c8478286150c36060c0c3867f0cf608c42f686090c76376c1928351133d376e0318243007a01e24cfc99f113e286a540c2fd0665092e2dc834504960b2c19e8a14943f) (ReplayFast.packedGroup 6 0x37042068a768817069c06580cf030618544de85cf14e6281c6e08185030e29dc4dd89a10a6601542058419016126f65098a7f1bea0bf41318171001e094230acf5d1479058e03a8163038218524d9c49b13b526b624d8dee9347173c546499193220a5414b8a73148e29fa4c8cf27147a290452386b28c971acc4de416382c60004793807502d2030432581c91322176c14b864d1cae069c24d89a31b82283470c89da934701d406080011e4e395c0d38a0b1c3227620b1c165030603040008f271cae17ec03a864d034e018c0b4864b039226442ed8297018a181c33e86190cb6181434086410936058c6e08a0d13b606140c389c1134e227c6f982631429058e0b181a713b212dc72049918bf6000406081c91c2601d406b8a4714c9193606b8a8a8c9701d40e386159d86172c24d85cf1bdd172e5398dc1093629da0b4c49b1d7101d606080011e4e395c0d380631d8610f403a89fb13ce26cc14b80c482c314cc53b407582c201d42dc816911a2172c76180c11d8207220b4c1610b9610f476180c100023c9c72b81a700c607242ed8169018a0a5c4d680ff139d05a60b481610c9905a60b085cb087a3b0c0b189ad132105862e5864b1d86000479381c1147a29fc0b089d5090629dc299849b127501d603a85cb087a3b0c06080011e4e395c0d3806302d2185406281c91346176a30ac5cb0c9617ec06080011e4e395c0d386050d02188c0b680ff0c2a27520b4c0750b9610f476180c100023c9c72b81a700c605a432689ad018926f651e829714fd26b60008f270182069c06b80cf00c607242ed8297139e120c24d8e411486186c20b867b06de0df432e83c107b628fa326c6070cfa1864301867f0c56172c2fd80010182069c03185b90392384c502864d039e38dc790464d8b9610f400080d701a6033c24d89db082e19341be89d68b97192c21e8ec3018200047938e57034e018c0e38a3d14fe0a5c06286050d0219940b08e6514ed058606080011e4e395c21e81a700c6192c7618a7f147a0a5c06280d701a6033c20b864d06fa29c203ac64b1d8603040008f271cae018c0b281610b9606fc0e089d5147a29fc2418297127614cc03a45cb9d86172c2ed81c700023c9c4c889a3852e273c2418559127526462e581c70bf60004709843d01823c9c72b81a700c60314303867d0c32274c32bc4831c81172e0c1864b087a3b0c2fd80c100023c9c72b81a700c628f453f8a07052e06140c380c513762684302889f1be61a0450e82630bba19042e5464b887a3b0c2fd80c100023c9c72b81a701a6018c18f86b3018a181434086230c8226cc32581bf13de195c4d1816b1eba003c07e80ff04a226b413189bd1ca6272c13289909347000479380c1134527be72b89a302e203fc78649a38b9e3cda32bc183018200047938e57087a069c0318ec30d6603144d9864b037e195c303867d0cb6181434086410bf605947ae89a313de285c4fb8a2104c6094450a81f51395288606b80cb019e16fc05780b5003e016420b842a942f227c4fbc5cf135527be0c48e389347034c06581a7000203047938e570bf610f476186b300c603144d9864b037e3d744e386570c0e19f432d86050d02190418f80d7019e16fc4de89ef1bf227dc70b8a1504c637cc4d18a2f085d285606080011e4e395c128825503ea28942998a2093df00e432b89ef13fb0f7454a49ef818200047938e57087a069c0318ec30d6637da4dec57b0ade379c4dbcda305d126ce21e8ec30002030406b80d3019e26d420b864d06fa27ba325c0011e4e3b0c7ae864b018200047938e57087a069c0318ec30d66031430286810c82188c2fd80cb05fa05ac0078251132f098c152464b818200047938e57087a069c0318ec30d66031430286810c82188c2fd80cb01a6033c0c189970c963b144d982fd138e05c400780fd04a226f41318059015d26ce5008185136d192e4cb81830cae03040008f271cae10f40d380631d861acc06286090cf6192c30286810c82188c2fd80cb019e26cc17e8a1502e227f40078df904a2098c05789a89367195c000899f9e4e29124cbc183018200047938e57087a069c0318ec30d660314304867b0c96181434086410bf6059450a89fd1be2001401e89b3142e265c4cf825093ef273c4c889cb1be607d44fb4e4180c604ba4fec187140227f40fa826504a137c6761843d018200047938e57034e018c35980c50cae05940b181830c0a1a0432085dd063e035c06980cf0b7e15e40e48df1030a061c71c81051bf2385c239839b082e00d421781f11be60054131837504a2290a71cc5cf1389385e06b80cb019e104c058849b134d37e60008f271d861acc21e85fb0182395c0d380cb01a6017402a899b138e268a6f8c0011e4e3b0c359831f087a17ec0608e57034e035c06580d3019e284c50089c703be2824517c37d082d28560008f270d66069c06580d303f228ba32bc0011e4e3b0c7ae8ec30cae26d406080011e4e395c21e81a700c61acc06286050d02190417e8df104a2098c50a4df19d86195c4da82fd018200047938e57087a069c03186b3018a182433d864b0bf6032c06981f11e4e1acc517c239059639041994a158bf627fe06582a4938f018c06286090cf6192c303867d0cb61814340864107b60dc41e184fb047608fc0f882cb04a23d4c19949b58002)) (q (ReplayFast.packedGroup 6 0x268c00985b900020cfc1a88e1d02d2286c3778a3501ea08cc2af80d91466176c04b86f50a66289a377c01302d2286c2af85db0b72000419f83511c3a1bbc5328a6b1b8203d453380d9012e1bd42998a3a8ddf286c00985b900020cfc1a88e1d02d215dc2b783b10abe176c29084ff14d61bbc07a80d8943706d400985b900020cfc1a88a1b14ca11145354a47800216e419f83511c4e281250dca490026176c2dc8001067e0d445158001002616e41a182cb067e0d441a28e27011a018c14d84ff018a291c30182430cfe281450d862b1e4a073a524c001002616e419f8351088e29aa523ce59018927f61498dfa8027004c53c80f502d200044fe855f13ae28bc53980711b8228fe53b80d9012e29b437a4a2f93ae28b42bb856f076228fa4fec01314f228b40b485770ade11142238a4714e5004e00989a39ec613f621a855e802727f42af8a490366023403189fd0abe022406284fd0762173c009425181ea293a009c1b3011a018c06286050d021994320862302d216e454c85151bde03d417e81f70026101c363816f04a2106404e818304c602d44d544fd82d215dc2b78521134628bc30286810c4606cc0b4808d0b7225b428a82fd02e2233c2e68103020213f42b649fd93fa02245454a958b9e2a62545c5cf0366023403180c50c0a1a0431181690b7225b454c851508860f3417e88d102e214d42e68a7f820604042b649fd83660234031844b088e11345478a35150e0dd414c80c50c0e19f432d899113fa0f0a538c6810cc9293e04b80d8882702642094a498b9e28da523c9d7147f1484517c4ff0a96256a512c9a11e5a28f2510c0c51cb604ba50bc0e71395285604c841693ef387406c49ef941a3c144ed49cb80de03624dec9a91e5a29124ddca491e5a26aa4cec0cd0549232603184ff04860c9228ac6030cfe17b452480971bca28dc6ed85148bc70b3c2fa440b853228a2113c257001e05aa0b4c40b133a05a42f182270cd22932113c40b133a05a42f18001046629e47098a6a82d3267400088c902d2038406e82270c9b272c1198e27141d05a60b4840b1192275c14b899d1b823d8c0da808d00c60314303867d137a294431c80991376103c221841706de153c32649bd88163d8c04681b502d223244eb829700c60314303867d0c7226746e08001046626ec5434233813208ca4ddc2970002018c2dc8a3514f207dc27f8343059608d2464c40b133a178e2e78a610132000454c8233888603d40b0c161082d05a64ce840b1ec606d404680010b7226ec4eb85e31e4e05a451e8343067e19a411982cb05c20d1471389cf140203fc2418f051d4e05942ac88c88bc7178c20589bb13ae267400085b9046626f4044829b067e28a41a88a2a937b02642dc82610066105420c841708860974131856f1b8215dc2908f63036a023403180c50c0619fc2fc89bd135202b44f3c54b0a9e3a140b2876e93af176c53f45e3937626746e0840b1ec606d404680631492289c51e829b0466178c30c80010b720d0c1658e3d139e3b2c51d49cb92d2380c52c49bb933a102c11989bb13833c9c7ae4233813200042dc80db01ba08cc130802501b2110c52c8f2d135126ee205831f011226747b181b5011a018c06286030cfe17e42e789ba937b00e405149bb813202342dc8a4904ba0984131803303f6105451284191c5e00f405189aa933b102c24d899d152517a607085e9141926d606682a8933b00042dc85cf14ee0cfc533835114a926567568642932313ec2ae496981ba2672326c0630cb60f0c1ed8a4e8bd3389c52a407d8b72025c130802500f9102e768840a80fb17042df85b9012e097413080d903f601f2205c0c103bf126c5474161804e0362060c44b0abd01f60748290800f025c13080330896105a000c0d70182001c06e8001132627d4701855f13690006000840b000e037406b807d1d46077c0e085b90bd2234432685cf02c1193620585b90bd2035c2af81df037e277c462847f153517a600080d7000e01f42af840b01ba3a8c0ef81c1037e0bf44ea8a7f14ee14cc74e8a7a8003035c000855f03be0704793861480fb077c0e081bf000e03740008f270b723b0c20586150bd20bf446888c50c9a14cc03e83cc8c9b120c4ef45e993aa29fc53c89a10906380c0b0893a88173b0c0ef81c1000e0374113807d09360f3203ec5cf00f90f362e78a92844f29e44d0849b044d08ce4cd8a450936380c52141df800e03840008a0303be384c50241df800e038406e8995141e380c0008f2714023b0c0ef8a1282c709ec72a407580c600f40fa85e904ad001e00080c101ae01d400389f11b82291c4da400780ea03040008f271cae069c06b806302c6001c0df81c11322193406286050d02188c32086650bf6291c2fd8dc10c2a102c1e680ff02e20bf417f896914ee08cc206440b93be102c53f45fb93b22904539840b81fe0bf40b843cd93aa276c009840c800f000479380071d86035c03a89910bb60a5c2fd8e131475001e76180010bf601d4326816301823c9c72b81a700c603142058e130bb626f44dd8dc1018200047938e57034e018c06286050d021994301867f0bda058c003840d14cd001e06b80d300c60dbc00383cd07ae01ea4dec07514c926ee0008f271475102e30286810cca19043118e57034e102c0b7816d0022185417e8a7314fe) (ReplayFast.packedGroup 6 0x14cc4648a85088a2a3a118c0d5017e3c9c19882230b7203440008181005e03e47108183086a15ec2b7823905960ba44678233046227745228483011e3a9a467c0cd00261fac6d182a9068a2314467853313dd233e4ef8f05142523164e78f0514010cc600987eb000227d44fd82331d9d01f600981bb01a202fc3f580010b7202241988103118a088c0c0802f01f2098428a853300fa23266e08233150d01f603e8231088a2a12462c9f5088a27c2198c0bf00020cc41198a948663004c0dd80bf011203443f580010b7223141118181005e03e4130807d01c203747ae83310a6628346ff89a6918b10d406880130fd616e44fd89e513e63b3c048825f1e5a09844f1899303e20374464407d886a004c3f5806300fa023c06286070cfa18644628533146611544ed48c580c6277c22a8a3680fb10d4068806300fa289c4e78091059e031472d8eb08f7f06dc4ef89db0f7b14cc4e74455859e04b2198ca131bfe26aa0b4c0130b9e27ea05fced114f2157c05f8ed10462004c00085b901a210d422581bb02d227d45478223030202444ee80f909062314198845482d3004c0dd844d086a03540688ed10462000403185b902d227c404782950446060406289d901f2181c33e8619025a1ef41678a3088ab0cbc75340bf9da202fc53c4405812a38840c08023020e115406c40bf9da208c405f855e8463004c00080e101ba283c4d48dff13e902fe00981bb089a10d406a80d1017e0a540478ed10002018c2dc80c50c0e19f430c82310f7a27d41118181080a27723dec0130002018c2dc89f1044606044ec802f01f217a631e812c880b03e43774231817e023c14a81bb086a018c06286050d021774226844b01a23b442028231151d101604780130fd6000403185b913e228c4542818103ee101407c8107002a00ec4df40bf9da2267c05f445581ce03c40d242419c5a17b203bc013000216e44f68a3d012a01da05fc55f04820344225844d017e05a403e81bb053208c2120c0dd137908c604884350026018c06286070cfa196c4fa8991044639cc4ee4169802600042dc89f100ee290205fc013000216e44f28077144d01f600980010b7227cc52180779cda0602009c00102d2004c06d80e1017e08c44b48a0314b2024c70185e90482176c3de8a51088a01f451c85330f7e01dc4b3891a8483111c70d89f6846302fc00980e1148d02fe118824112da00040b4823112d608cc22a89d714ee14cc3df808d02d2004c05f896d046211544eb8001119e01bc49d855912d608cc53b840d0cce19f432d837500c601dc1e0847d14f511564b682fd000205a4009823112d6036c46785b90d8e272c3cf801302d216e403b88bb08aa2922467c96d02d2004c06e823112d6233c4d089d71c0629dc29989a30f7e25b411889d702d2004c06e896b1342380c53b853300ee246c1f38a7c934728b44eb85770ade148453984ff12b5233e2e788cf0b7205a44b682fd0f3e05a4009823112d616e403b88bb07ce2a72467c5b902d225b417e82310aee15bc29088cf0f3e08c40b485b911a2155451b801301c2284c2bd856f045629bc430899b828a0bba4b6c2310482004c06e8a250026037411885cf137525ae54a8a7892cf0f9c52e42319da208c2425ce3b0cb108c600980dd14b229e44de82fd02d216f42648a48845308c411448059b82148237ac41908c1004e0098169000216e452c896712d61bd4530866914521ef45288e67088a01f451c853311a21efc17f82430586212a3dec669145229842e085770ade16fc2dc83b109fe14844ad88cf0f7a090c71882490a66093452a88051c060a324b5c01304821bd60098ed114b1173617e82cf10c109061208a4c8a6b120c4e84101852628a2009c9a3036a004c793806f02d202340ae800100c617042dc81010a6a389c19f8343068a0b2c170896b0abe176c4b68297018a181c33e86190b9a03d411980d901261bd40d085330d1228340c389a692db00045228a01139e03d407f80d91e0a024c0c3899a92d70234031851502060a5c06286070cfa18642e68445151517360318f2113b914d608080131e4e01bc0b480010b9a157c49d85350c2924ee53c89d701ea08cc51f45358b7214d22e6c1030b9e156653c844514e5040e0818a99088a2a3228aca45088a2902081c447089a2a1a080c169000216e408083430596040c2af85148207040400980010b720d0c17082cb1c4e3c9c0b481030a2b176c28a8101002600042dc834305c23c9c0b4808d00c627744e78233052e276c062840d14e2181228ac08d01fe120c49d85591d4d040e04685bd088e133c52289dd149203fc241893b049e3a9a080c0131e4e05a4046800100c604042af864b018a181434086650206023403180131e4e04042af864b018a01bc0b480010b72145429ac2fd0d8e173c6f180d88203004c7938169011a0004031896b0c96031430286810cca0404081ca3d14f2275c119840d14ed04060468063018a18143408623019a004c03781690b72145417e88d1138e05c42e785cd1506040c080896d1532103c1e685350ad925ae04685b90896111c5478a7912d6291414a82fd018a234430285350b9a1a043118a7f02e12a2e79089d8881b0dd42064a6d92aa2996259893a949316e44668a1b89662312377c483025d0f1649d8555078914562e785148027)))) (q (q (q (ReplayFast.packedGroup 6 0x9400081df130203b406c808907621562044c0130492077c512825f143a010c516806702d23b744eb8a77011a16e404b826103e229cc1ba84ff0112275407f844f802a177434086591ce5022600080891301077e0b485b90026025c1308025003a3cb42bd856f089e173406080ed0112036417785e9151e16fc21789dd1532077c2e585491d35184e0768025003a180e1f580868bd303b41e580868b9b03d422280d88113004c04b85b9011209822e5c89d11461004445444f8b72004c04b8261004a05a42a680ed01b2113c2bc801d1b3a11ca2a6c00109fb173c4c641699da227d42af844d1da229e47688013012e16e413080c101122a3c2b7857b05de3b444ee849b02d2077e1678a3482d3223c241847f1511022601780250af615bc0a382e70275004e0008013011210140b481df09fa260453b89d701da14cc531814f0a6b00044c083b100e2172c53c83e9010e013c0268e7f1d8a1d9a27ec3cd05fa15ec2b782ef0b7213f424d88d10dce14cc1678a3689fb0bf42dc849b10c1077e0b48089080a077c53b89d70a660cc624d89a283bf05a404484050026077a118c729064e1ce20efc0bf00d608c20b4c61501133b444fa8013011205a4038844d1da215ec2b782ef0b7e02fc07680d9012610bc53c85b905fa1ac436386cb0d8a26cc20082cf146505a6768857b0ade0bbc53c8ed10b720bf40b481df1366126c5198a85059e120c42f41df845207b452441698b7a133c0ef8a48817f15ec2b782ef000216e44bc8971130236842e640899da215ec2b782ef000216fc4bd8a3d1486289c4e7806b01da0b3c044844d01b2024c36186bb085e100435b4089939e2904241849b111d004e0448013080a05a40a180890026101419883b102d213f453b8a070b96275c2998a7907d23a0c05f8767030e268227ec4050b9e0bf41d885b9142626b454c83e91d0602fc39e818713550cc60b481430ade15dc29081690b8216e41988a77145a29cc4eb8a2f09fe14cc46b81651d021dba198c06d0463173c2b785770a4203b41988231153110164cc87248663173c54e423187e614b46ef808682d300042dc8981130e263417e85331b422342009c0130286054676880c08027004c2af410389362922060c001131102260448614817f0134076806d010d02267688a4480273b445228013136901de24d8a6680273b442de84cf000217041b38e910002004c0a389808027000417e81471b422922000c08900ee02fc00085b906860b8400981b913a102fe0b480771c4e02fa044c0c10111040633d8612818301dc1118e99017f088c00981b9035e2722009c0770026040405f8103018219a2081c0770026040405f80010b720d0c17082cb067e0d1479380991c4e040c7108181080a08c40c180f90896231414b85da82070004009807702020cc405f410180ee0004070864c802701dc08080010b720d0c16a833f1e4e17042de80131c42040c0f1836c820716e4009800100ee0d0c0398e2702a1004e0098103082f3b444fa44058b720254000818101f200bc710818300ee0d0c17082cb067e0d14793806f00c6389c11888c5019a10d40478e23018a14d44e443318b720d0c16a801313d5040603b857b0ade02fc0808223080a08ce70a8ed906a20baa080c0e100ee004c44a89e0817f01dc000857b0ade16e405f833f06860d141658169012a088c71081811d320bac0c1802f01f20d441308101118905a62dc807700020cfc0098ee313d102fe05f807700261fac0b4854d0bb505a627e80bf811216e404a8001030203e40178e210306088c03b8063067e0d0c74c8261068a0b2c462808f018a180c303867f0cfa18ac30c81cf025a2722044c23300ee004c000857b0ade16e419f834306a23bb4175407780ee293403b8089017e026400085b902d20604018841708862a520b4c169017f004c000844b142a00c46ea89e88113004c3f580bf01123c9c08182230f7e02fc0448f27020616e404a8001030203e40178077080a088c35980630662276c521808f0bd23d8c06245e980de14d603186070cfa18642f44331817e022479381030b7202540008181020e03e4018802f00ee101411186b30662018c0488f4900261fac793806f00c6181c33e86190a6a14cc31e8eb08a6b180c33f85ed00de018c4e28a8d007601ec1eb8a9d0a1e0f42044c1bb00ee0cc473380bf011201dc1198439012216e404a8001030203e4202822300c60314303867d0c32018c4e8845588aa28a2198c0bf00ee004c3f583311e4e040c11184050f7e1acc08185b9012a00040c080f904460ec42ab80130fd6018c29a8091018a181c33e86190cae1b9e3de89de8a6b018c52189db011e120c510451594aa28e42998a60866306ec05f808900ee05a404a8223080a16e4000818101f20ec42ab80630a6a0314303867d0c320cc405f8077011205a411185b9012a00040c080f9080a0ec42ab85148a6b15bc1d885770a42024454989db1d2e120c373451594aa3d144e8853501223a9a05fc0bf0abd101600080e11cd625a2198c6ef139908ce00989e8817f01dc03ec44714b101de00987eb000216e405f807d13da275c04a8181006201dc2998a77082e110c53c407780ee01f605f807d000205a4118c5c10b721012081c013134901f605f80130fd600040dd807d1e4e1acc11881030a2a) (ReplayFast.packedGroup 6 0x17041b480130662113c0a6815100ca06dc03e80cb010e0f5c21c82291362284407d847f06ed08a62de84cd0b72296c23f84c311da0c8c463407d802601dc2e0833102a206dc032844f00de02542dc8e210302069407c80e3010e0f5c114807d04ba0dde097861b0cf6197452c8d9d07d2282450583730781097623f8a10845301bc0edc43501b101f603b833102a2004c2e08e21034a038c04a80771e4e296c03e8515135d01f6037807c82a301dc0a8801282fb00040be8ebf130105f6000857902fa3af44c3417d8026088c2bd856f05de16f42e0807706d208a4205815d103a076c048840302a206dc12e80cb01b605f4062425d802601dc111857b0ade0bbc2de85c106d20cc4227806b010e29641f985af05f105f611181db012a16e40c080f9036e181c33e861908a9054611189d0820703ec096407780ee01bc0098223012a15ec2b785b9020606f40c0802f136e08e2081c0770026054453b8a6302ba00044c0806f01da3c9c51e8103103a08e4299802f13ae3b0c6ea415180ee3c9c0378013044617042bd856f0b7a16fc0a8836705d205f46f38f1a82a301dc037801302ba15dc2b7825d103a08e411f801d005e00cc6ea80cb02a2021c1bb8d991da20fcc28b4377802601dc037825d047200bc6ea822302ba207406b85b90b7a133c1bb8a0d13b62a44261847f11220cbc46343779e4e157c1bb415180ee3c9c000898712f60544299898c84bb0974076810284bb03040f1c0f502070bc41544077802602542dc8077037a0604017810302d316e41304103802601dc111857b0ade0bbc00081690b7202540de81810036008c0178e2101e237fc0ae881d044615dc2b785bf0206072404381e3079a14d420b8d9d07e60fa427984310a323d74110825d1496288c54989a71d2e09943f244178b7e10bc20b453582ba20742df8ed1085e2a3c202c40504510f361e689d2839300044bf410386ba053c11480010b7e25e44c3897112f60b3c200853303922634768842e80ef004c03b8a770002260404a85c10b72040c7968261005e05fc0d2814d14c5040e0ae82230af615bc177881d147a14cc08189d689fb03b4154444f809e02542e085b91e0d097611486e7080209740e44417951e08a437384011532072429982cf144d0dde5228533153109761678a270a6628da03bc07701da17042de825d06ed101620081c8879b0b3c51541c9839221ba12ecebf00ed076e0328067139901de000815109f9004e0098f2700ee10142ae850b13f102fe20b840480ef01dc531807704ba02fa0b4c559130101de05f81db02d2053c0a1857b0ade0ba403b822882d302fc0ed81690c11076e1988169817e15ec2b78535079a10340a1814f05d229bc0ed816914cd076e05f840d029e299c009806f017e3c9c1e6840d0af615bc2e0844f0b7e17a4147804d028603c40a782e9047207c411f80870126078c0ed80b11396106421a83cb0aad17a607882a4881b03c420682a8889f053c2274535817e14d40a84557817e0a540d980131e4e395c0f18e8704c63bac32386770c5219ac24d85fb06ea101a2a6c1bf01b114d62bc814908e9113e037857b0ade379c0a182e8881b00041ae897e879b004c05f80011e4e25ec0a78a3a817f02fc5268013017e0f344e08f270b7a0bf4266851511a90f3676880bf14b10f1650780df135102fe0098f271cae01bc00081b5017e260453b8a3d140e03b421c849b0206275c32585330de214d4539840d0cce199433e86810cb6181406280df1342013404383d714f611f41e241039da229e205fc0bf079a3b4454740bf8026040c2a680ed055203b479385c10b7a16fc1b380bf152a113c14782a4889f03b403785770ade013404382f107e60fa428b823e8207004c76885bd099e3c9c0818a44817f01bc1788de68027004c05f89e884bb00040a78980817f02fc0098a4c83bf01ac028808683930c8c0ef41698b720bf422740bf84ba02fc00081c8817f02fc12e80130af615bc24d8169133608a205fc5bd002617041b280bf04ba053c2a6425d817e155c1e641c98392261a05fc013017e3b0c2df85c1012e16e412e826103f60a44012800112fa038c03ec07d01b102fe00980bf14a907260a78a66817f004c2ab85e9039202fa304c5c10b7a053c1b240bf8026000405f8da1028a05a22f4c49b02d2000475045cb8c1203122abc5bd0b82004c1b483310af615bc24d81690452051c1774331800225f20e4c49b029e05a62e0857b0ade16f41738365045102267408e868027004c044860b13d9022600980cf000215dc2b785b902d202244c08331039228f413080330c2614646cd8a788393022419889d7002629dc0b485330aae00044c081c90ab3053c5314557819606fc29a444f8a6621ea1d8c0671e7d0dde1b382a886633b0c00941df8b7221a4430840110b9040e17e810282d3023400980d71cee157c2ab808914ee28b44eb8a73143e0dd427f816913aa03fc0ef8533147a289412f8a1d0086113a0efc0d70abe0cc20b4ca2d01ae157c4eb8a7309fe15bc2bb85210b8206fc503849b134614cc51e8a251e5a061c0d087648113004c04480d70abe0f32044c57b0ade022417780130392126c0ed82288113004c06b855f0b8215ec2b785bd037e15340a382e706ce126c1144013802605a41bb89fa802716e4009809704c2)) (q (ReplayFast.packedGroup 6 0x394141819b015d1c7e1c0862e8e2b03f4789460f8c1e01ea378c1a9030a00ec30246ef89e2087a373c4f1084a0dec1d746b783ea00f435b46cb830a03f401d86c78c1e01e2021c04303ea1b1604f8efd04a51b0e2fe83818c22046a1bfc38106fe160a35bc2530c863ab403c46b3829e32b2358c1890c751a260a38bd88d03052c2f8467f88ca155c230463b81fa08ca176c66b0c7636d433442e585ca15d4176465f8cbe0f0a33ec14b195909760dc825c864b019c192455b8536156a33dc0df1d1101d604780748cf306ac7264233852a08ca33bc08f1dd519ce21c8e728117022c4dc41038356040a301c0710c05173603885cc8ce30a4c747407980c601e203fc06300fd01ee031807a8103018c04044e98b0e13a20b5c08d02d508b6033822c8147022c0514253811e094a0b6c08d02d905c60468170878701a41e1409f8116027a204c09108110f0603483c0878f01a41e3416f811a05ba11ac067046908be033822e82670194099412f80ca04ba098c065026104b6032812c880f024420340a181160282163c589058d0b162c482c48593162416442c38b120b0a12bc08f04ad169e2c285a684ab023c12a44e58b0e1392273c58709cd178633e85e08c2319f430843798cfe0de22ecc67f0bb1198e33f86628c9f193c33c466f8c9e19c232ac64f0ca9194e33d866e8c6319ec31845dd8d021772319c6810ca517963408632895719cc25540158bca00522f0c5e1002917762ee80148bb3176400a460581c2018c302433385fa06cc14a83328cd7019c4fe466981fe019471545e9835217a2333c5891dbd19962ce8dce8cb701c46cc40b7812602da059c093016508e603782388823026420844158132105211ec06f047908ee037823a847f01bc11f4261812e098212dc09704b50c262dc8308879f01c41e7413b80da04ea058c093016102be04980ae816b024c05a408780d6021a187c5b9061d0c2e2dc830a860f16e41834657812a361a0bdc09502f505e604a817882ff02540bf43d180e20f421e9c07107a501f61ff807c8c9b0004737464b870636c2324c0511b4d191e07787148c8300044c6463d8002262a31cc001130d18d600089848c4f00044c14623800225ea310c00112e9186e00089708c3300044b74615800225ca111c22319f1183e2f786810c1e046a309c1471a49182e6b083e91ab118260a28d248c0f14fc2e446059e4601e22fdc263043917c655b8189154d088e1118c21193e334c04681b305fa0a640fb82570c8e19dc3148ced028a31242f48141174d17a604680fd030a05aa2d2c14519b1156611381ce8aaf109c26345358a860a2228ac515030e06145aa451596d606245cc4487828e308a22ac147027e2ec2227cc4d030a2ec2119c08f03660bf4119816a844f023c318862d0cf61a043228623044d105e2eb83171b19102e5dc8405829a3492201c14f1a490f5632183cd8cfa18641bb43c58a8610aa1cbc14f19b10e360a78c2286ef06cc03382cf1e41088e1118cf886d712b40e8424f80ce093c1ea85ed09f619fc31a424f80f2020401f83d71e1e354a062c0ff03620234033816d0c4a188c33e86810be2186431c860500f20204720822f018a00fc1db84fb049d0bae0a58bb88447088c64f425d8c86190433e86810c32181412e812e8447088c1754363811a060c0cc816b068703f45c642eb98420a64033808d0366334c17e81f704ae190c33e86191e422f7a14fc36f077e13ec21a8d0704bf01c41ea425d896a0312127cd531ab2367c6b0423384ae08a6778862684470b3c5ef418181e611820b4c29900ce06cc5408dfb0c7219f4324415186d617141b14135995a02261678be880fb004c2bd856f00fa088c119407d8026389c04885c10b7202241a18deb1bda033c06b81a7038e04d412f8f2d1c0e05a40d08263003a157c2ed807d02a2060411487248303004c04485b90686035c2af8ec080fb000403e897082a315dc2b785190c06148209ac1350e4a004c71385bd0936133453641358112004c77f85b90686035c51d85330abe0a7a05fc4b30ff902260098e270b8215ec2b785bd02a20bac0c080891e5a068409f8ec50b6602fc24d89ea817f1c7c3b485890b4902260c080130ade15ec0a882eb011202fc09a422993ce153c4ad41359c4e1c942e081a1027e3b1424d8766811303b4009856f0af60bac70e8e270b82022400981c701da024c06c804d1c4e17042bd85770af209ec09f80870416067c09a803501620f241cb838c817f02fc0098e27030215bc2bd815105d608a42e081a109361a2409f8ec48453004c7138229140214cc14f8ed1141d08a60da849b002615bc2bd815105d6071c70e818101da03642e08e27034202442dc8a3b0a660a7c768844d078a39dc09f8ec50e7a093c71141818392054600985b906a23b9419f407d800225cc4ba8da112ee25bc07f8043030e037c04f816d0bf201de33f8620802701f4533801300fa298a009c013044601f40a881bd0af615bc17480770b7202540c0817d804605f203bc01302ba15ec2b7822300fa0ba440e85bd00ee17041b28151066206f47108dff0b7e0f34202842f08620fbc2d981e513a6296c23f8487112d054603e8a6300ee01f42de85c106ca05441148a0482fb00bc11c407d80ee01f40a7833080fb01dc526807714aa01dc0be806f0b7a) (ReplayFast.packedGroup 6 0x2b2c09e8ab68a9b0ccc00781f70a9a2e1411983b101fa2d7c09f8b548a9b0ccc007814f0d660664205cd2503ee08cc07e8bb08667003c14981f7011e019c2a683d506662c6417e82571d1a3cac21a84410abe2cd2199c29303ee0ccc1ea8183052607dc04780671d92098c1298e8d1e5607dc14981831d92098c12986431cba25a46288185081525a621a83770abe154c60181471a8515360c1800f052607dc04780670d662c6455382fd0366024c12b86431d1a39747958377086a2b2c036854c8d67003c14981f70d662e1417e82570c8639741bb814316bd1ace14981f71d92098c12986431cba050c0a78d2506ee2fa233ec1b303622fd2199c33317090f560d981a918a10cce28a82fd027e095c1ea8b5e843b060c76480af15be01540c28ab6801f00dc00780f5198d003e01b86b3001d01d607a8460801f0874575807516e2037401c8c97182a00dc65b829505fa19f400785f9013e098c663833301ea310c2ac8715868a0a82199c21d15d6325c65b829500ea2dc406e867d0072305400785ed00f617e4050809f04c61c545d08cc707ae10640d98063011a00dc0788969086a0a842e58f5b066525a607884608e2b003c38a467d982a01d45b881870312310c33e8ba086670d141ae8333027a04d203ac03701ce01d4359cf2f195901d603a8c97182a32dc3598c15192e25a46218cb7052a01d410e8aeb01c20bf42ac83450352089c0e8800f0bda00dc073808d00f625b43a68c6292db0f5c25e806303ea095c7468f2b086a1194663496b86aa0aa203ac03701ce32b4797803701ce060c60a8969188606145d08055015e098c10e8aeb01c206a444f8c63195a00f464b81f500c6023465b829505fa19dc3218e8d1d5a3cac03d807501fe05045ea407587ae10d464b807506de0ecc6dc8cc292d300dc6d18cac92b7003c2f680790d67000c0028232801f0bf414a80770c7e0954007825684ab0bf40d9816a843b305401b821d04aa32b2314c3410bf70adc6de425596e203b464b82551e5e32da12ac255029a2e8212ac18901fa0a5417e81b30d6205ac0f881f50c52318c79e80510bf6095210ec037182a325c3598c43195a08744ad8cb68ab306a42ac496786e20f024adc35101da0a84131808d009a3a7c0a68147010e318c5d08bd503ea011c07e806512b602f41298cc70c860fa41f785e119860dc465f495b97aa2e840c280fd199206a444a421d85fa0a540d4804d029a2e8407e8185045207c40fa8c6304f6087201bc03719d924ee082813a9237071c0368e6091af13ec1e747258072061c30244b5810e35041f98d3c870304fc5f44037806e327c6108cd314a62de414981f7070231240d4818701be010c63884b515fa00e436382630e4a2e9c0a08bdf01fe087c68a84f11a06344c1ef807b0bda235403b816c8e4b0a4c0fb81870072037c02181a9011a019c52980fd04520bfc1a980770bb20de40b6836f086a235403d83d707661c9246ac0df0bde3a5405088cf894216ea25ac14d16f2327c1498c211892061c06f8043174e010464f8293035207dc07e822905fe023403383531ca201dc1bc816d096a04bc0a38bde80870994021438199a630845bc814f15fa0e040a58ba687030a4c0fb818901fa00e406e808d00ce34540a28bdf03620e042fe8e7b014210d420c8d1101e6233c23046c78072037436242ed831203f401c80dd0d8d0a7e07f81a90447222c67141db81de36aa080c189023500de1118093020218e464f8c2119a62bf403381f7052602341768c490352038468880e9006e090c6388d1511aa0a7c5ef806d038e05045d380fd030a08a417f835303b60de246ac057007e340c21284f107da0ebc0198220853f03fc07081a9011a233c14f807b0bda39441bc85d9025e10d41b783bd0e4b36e4683429f811a06a407f88cf18e20a7c68946e7888a36e21a9c60d0586046214fc3df07ba340c68380570dcd00de07081a9011a00dc03c85ef1c160a7c5ef8141174e03f40c2811a853f023407f829e806f03a414981f700ce00dc01f8d03084a02cc13182530ce2190c74684fb1d5a3cac6cf80810772341a14fc29303ee019c03c85ed0bbe0de42ec829f1d150bb6610808d19a60a4c0fb8067038203941a9814502962f7c5d381b101fe00ec68882ed048631c468a80570e4a155c0c1822905f6233c33f8445088e0cec6838d1709060b2c27f88d1825e384411a48cf87ce0fb46838d131a0612041b8812f1b6a0052176c1b11a2203fc1a981c1052607dc17682cb119e01fc3f585ec919f0d4c0e088cf03061ce411448cf91a2016446748d181ca02c421288cf9a260f7c68148c9888a117a33fc0e50cfd0a16065833e85070a1414185c8918b0dec6dc48a380660eba080c0e3009a344464f8c2119a6019c0fb808d029e31240a68ba7030a03f46ec80871a060fa402481011a0d2256261847f03a23bec097488b87de0fa466f8ce10092120408d887b825e394430648698092040242fc3791c4904061b8811b0202005240ec37b04bd1ff60a58b808fd707dc2ef863f045a095c16587388fcb172429f821e845305ac11482568f7f0dec1e747bd81ca00042ab8d3c8edf060c08d45578162155c0f74765888a097a39cc2fb06750a2e21380b2850f0a2c2e382868e53067c2e381df043a087c0ff83a109e6191c215472580ae))) (q (q (ReplayFast.packedGroup 6 0x3cf47568e5d1c8e18c4795860106ee10d40b4825d05da0d8c12a800300f60f5c0a08b81189a02840e88419097a117c69e4363828210145c042ed886a2d7c5e58039030e074403d80a1097a0f5c20c845f1801097628a8255000603f403d8b5517320f5c05081d1083212f422f8bc282d3003c14981f705fa095c3218e5d06ee00dc02180890486040c062813d02962fa2062c169028a03145c0416996be1ac45c641038002040c6438d2502cf09ec02b80b302be25b43f2415f86be0aaa081c29303ee023c03382fd04ae190c3228e8d1d5a397472386311e560ddc081815f02ce095400180fd00f605a412e83450e9a0f5c21a8c3d03a212f42328c9084bb0bf42ac824f828231320b4cb99173a073c13d871482cf060c44f8c7f187a06140a08b9c82bf00040af81830336095400180fd00f60f5c0cc84350cfe2f0a0afc89f028a31fa081c2fd179e227c13d818306c6390c5e540898086003c14981f7006e022408181b307aa05a45c2803900f217b42f7863f1c16095c0af8167027a046c5dc416983660f5414981f704ba394c5dc80fd007601e42f685ef0c7e382c12b815f0235040e01b800f0086022414981f7011e019c0b4808104ae0bf45c2803900f217b42f785f306f23a547058631086a040c5dc813d18a2061c05081d1083212f42318d6081030a4c04780670c863a347568eb31e5601e40408e8b086a00fc01c83d7077213ec5c387bf171105a601b800f008602240b48d2502d20a4c12e824f18a21b2c0a08bb8849f01b414981f7011e019c7298bb901fa00ec03c85ed0bbe0de42ec8e8b086a0dbc1df824f1ab105a614981f7011e019c17e895b04ae060c3218e8d113e3ab47598f2b1bb601e40408e8b086a00fc1eb83b909f6322c3df8c8c820703f408040c58d622ec2044c29303ee02245fa82fd12b6095c0c186431d5a376c03c8bcf0072184a044c67d052607dc2fa82cf14ea05a46288089170a00e40c3807911aa0312044c2930cfa17d416780ff0206321c044874c82d30a4c33e85f5059e349407f8103190e02243a68b8505da0baa081c2930bea0b3c0fb808f00ce00f46ed85ed1ca2177c1bc85d9025e3a2c21a836f077a13ec12f8d5881130d1414981f702062fd417e895b02d2095c0c180890c860d747568bcb1bb61c945e78613913e2d7a081c345052617d41678d2506ba0d7c1ac8c510de22ee43928b8502060976131827b0d6e321a081c00100aa02bc05981830c0a172401f84291aa5010e00780370086040c12e8ad48c1703b44b5425d81da0974154448792d6303212ec3511845040e14981f70206032c07680e701e22a9c56f81870352121c5658b0b0282097455b82fb01fa08a2243c1a9052607dc07f822905f60cfc1a88b0a8207040c24345fb95962c2c2f4c14104ba2adc17d82570c8a391c2f4814515bd121e7978b0a85af1a042014227844e0a82081c103013625ac16b81c7028e121c09f819d0bf606a462645fb852601ac0fb808f00ce31342fd862b039e0d14150826304a61a2c74680d9086a3caa2fdc63f0bf5121e0a3840485af25ac14981f7090e0b5c2028be901fe313444a8d3e880b061c62642d781360d440a682a10a2a098c1298f3d0c02027c0208045177637645e1421d831205245d84103852607dc202821d02062dac0d4813f0a2a2d5407e822905f62e0412ec1c706a20b5c19d4103838e01ac14981f7011e019c049814701b210d462681a902063bbc2e581831e7a18c40e78f5304a5087614981f700ce121c10e8b5f1702023c1a882a104c6094c0a6851504b908762438f2f043a2fa414981f7011e019c12e85fb932e094a10ecf2f090e0a4c0fb821d04c6094c3218e5d17d203fc097847f1a7d09763228e4701fe09740b64487835206c45e544058286101222ac33f06820c542fd4405880a060c201814f17d1100e0e08355052607dc0d880ff04520bec19d82cb080619a2202c1c1029e2fa414981f700ce06c40818b808807185c1508e8d044f098c129410380d6023c0498ec901b2098c21a8e28808700dc02180ed01ea2cba021c00f006e010c6138ad506a6089c5b2838d181a019c167816f172601040c5810301f63c52113c353071a303417f82271822308c026827b016605343944227859e0bfc0c18227008f0a4c0fb80670206011c07d86170c3a382c74685eb0232094c107866a85ff0a4c0fb8ec904c6094c3218e5d05fe0d4e2438bc885ff019c1678103044f2e4c0b7c14d1845010e007829303ee023c0338037044e100c1ea84af02de0a4c0218455190e1924309829300860f540fb8bf501fe08a417f840517ea03fc1ea8bb900820d4c6b18e510c1511560fb86b107621152257c09b052607dc0c3851515be314417e82570c8639741bb813f1795100e0fb896908062c6435883b10d65100e20181f70d620ec4257496981360a4c0fb81890a9a2c642f882fd04ae190c72e8377027a2b2a2a6c403052607dc17e82570c8639741bb84af828605245c64333826a19aa113c00f052607dc0478067066615341ea896902df2c6456f82fd044e095c0e886451d1a391c79584af02dd25a600789690c2625a44b78bf48c1704bc240860a92df314407f83d5112a358a4b6c359055525a60fb8233076203f422ac455171a05345f4454d8666003c0fb854d163208cc1d880fd0d67) (ReplayFast.packedGroup 6 0x2a9c06f8adf1616050416b8aca82cf05340a4816682c702240b18b0b06a2040c597416380aa053406d84b481170a04145408983ee02f406d808b011217c455380df15be100c2fd40898112058c0b3cb8101be31320b1c0890286036c5c0821d08062fa2045c08b156e2c2c05e80bb01fa07dc1a885e91596058c72e812f08fe2cc20b1c0bd01b6190c113408b83ee02ec05e80db009a25ac0448c4d010e34f404583f31762098c154818504a60d14322863103a6130c6c0408b9d92067c1a682a68113036c7974081811202040078043017a058c0458b0a82c7053469283b10701022600780430102059c58580bd022e02242578183027e058a0b3c0bd029a022e0a08166811315340db8b0a8103003c0fb8043017a0204044808b04ba088c205429f913e09ec0cf83190555097612e80fd04662e1406f8c5084bb2e6406f8b54844707dc05c80db00ce051c026808704462ee407e8d611bb20fa46a988691ab1088e0fb83b1068608ca045c00f008602f4040840b001e07dc02180bd0102053c044cb190c762ada040c1f70446020417e82570c8639741bb80890116051c2274223830625a40db816302862c2a0b1c1f702c6059a0dbc145029e059e0fb8b1915960bf41bb8ef504ad058e5c08ec904c6094c3218d25079a2fa2045cab7030a2b7a044cbcb030a2e32040cbb9030a3142021c0370086020466c83510206338a040c04319b2010c60c8cdd0366003c14c8081011a290c03380370112090c633811916e6022c0b1816706ee05045ec41678072185c6da8e950be6172c050807b086a10641eb807519c5058e0c3814b188d022e5218c6702322dcc60c81b30532019c5d180fd0312058c1bb8bd9011603d4671408b9832290c633811916e62e8c0c4808d028a311c04582631c86062407e80390e3d022e01c808b013e0f5c2fc85ff06f218c421a81d119c612f4232416380723c5208cc0e702cd022660c8cdd03660a642f18bd902c62dcc01c8223011201e42f78e0b0bda01dc14c81b30bc62f6407e81b7023205ac19081690ccd088e0c4808882c7337414c8c190366178c5ec8163011105a60f98ddb1c1a08b20b1c2990366178c5ec816901fa00ec03c85ed00ee177c0b581b7064208b40f881f302c6319a0dbc1450de2311a0b4c145188e0614044c141174502060218c19006e2bc40408cd901da0d440a3814d01120a845ec8ba316e625ac13181b101fe01040c48c47013e17f42fc85ff1cba01dc318812f06d605b2044c14d174603b43058c47030a051c5ec804d010e0a7c6724081806e010c578800f19ba022466c8c19036605340408ba316e603f40208189036e382c71d81690232199c0b541b78c2e0ddc344416980823a54705809f041e0462044c04319ba00dc5788cd9183205345d1808116e606240a6814f033a1c3a040c14d174603f40d980ed009a051c0a7808717b2311c67281850445010e0078037008602040448c2306a230c4081c0f5055102d6078896a811306d414981f7011202d45c0810301ea34f2081c2a906aa31340c389970d8d02d679780f506a22e2c05a81870d8e098c15140b581ea03c462c4089811202d42f986310206090c763834506a231fc6268eab113d040e14980b50bda07dc31f825304c617cc3188103189a05a43658bb082d3039c02a80af0306390a0afc06d038e0362081c0b50bda0a4c0fb863f04a6098c0738351054102d60738ddb1d8e0d447858c7e81130d5476340818112309c04081ad036e303404ecbc9028a308a040c043011200dc00780b5184e040c04080f5186102066068081186a090c6088b6500720a4c0fb815f00f617b42f785f30c7e18cc318825304c6390c04e821f09c613c41ca8c2a82bf02046118c35048630440af829303ee05045e482cf02d2094c131821f09e230ac1ef8c3282d30f5c14981f7011e019c3218e8d1cba3acc7958131046a10d41db84fb07a630ba0afcc0d16ca00e414981f7011e019c5c9818b0d8e098c72183d70c5a18ac74a8379014210d420c84611861040e6138c2316ca00e414981f701e20d740a5810300f617b431f82268207308c5b280391726040c1eb829303ee023c03382cf01f604b430b861d1b6a17742f585cb06de0ecc11a843511ae30ba040cb6500720a4c0fb80810bc601e412b8bc90bda177c33583211846051460686050316057a05acc2701ce02d40d68c0d02d2090c6088f41184505a60d68c0d02d217b46ed8079182200ec44f8199172505a614981f70bbe18fc335832d04ad02d60738c27000205a460680b5048630440b38c22816b308c14985e3179207dc05a825d0bda17cc2ef863f0c6219ac4b2825684bb01e401d815f82822e4a05ac0e700020a4c0c1889f18221adc13180b502be30c421382ab04ab0d642e441699846039c0b482431e8230420b4cc270526178c081c1451791022600780370112039c07880f51ac20a4c0fb82fd04ae190c3228e5d1c8e0ddc081825501fa2f0c60081411a79040e28a836316be061c5e54089811206cc1ea86090cf90226021800f0112090c14981f7011e019c01b810302d234945c2803904ba31440c386c704c6390c317862d0c563ab474a837900f6028421a83d7083211846b0425d86ba0bac0c48f510d8d05a601b800f008602241218103052607dc047806705fa095c32186451d1a)) (q (ReplayFast.packedGroup 6 0x1d3246bc65d1cf236d473d8009025d235626c84f4911714c429784d909ed19ee06485310a820a9228fc08d0cf5139626984e48a37147c2b8851a8ecb13c43b246c383161b0a434c2cf05320e1a3f2c543015a10ca37fc21509d51b0e36180a08c03167c17986008d7f0abc16141d386e2074a35ec07100de3272356c4850d251a8635686bd0a461a8235ec6bd090a21a2356c6ad0d43005c0128221019201c403682a90d42090c6378bcd18e6120444588688d5b148c29487e48d430324154806b002e00941108ae300d62bfc44586a104261afc11586fe8d431a8411586ac916b090c580489586e20e4a35ec6bd04561bea445c0d50192149c23242cd85ea1a4c35c86a704860b3416148698dca1ae41158692846716e4119436386360d8a3fec0c905511fae1218c688fcb1ad411586d68f7f136428e47bd80e233aa3b2c017004a08823a6c0d501921192394c57d0b02082a392c2b70e3f0c4c184471586e20f641e0470f83e61bc614d822e8d97007c013802d00661b1e24484768d8b36cc1e746b7889a0f3a210c42108230df420846b3840a08e2345c3150b9105c624d817087170e2c2c14235852608d2344c11102751a060c182fb02ca387c56b467d81c6021a12bc257099d0dae188836a83db01b403581ed02a519a6037823b00560362114c5b9045119162eb8dba87f30fe43b283fc8c8711ec23683ae8c771354272462d8382293a2edc55d0bb517e626c85f885af0b5c16246138a92135c29b460f8636150c056828c8c170c9c1a4460995d232a41ed8caa8c0b152465a46018baa16c22ffc5d50b6517ee1d183f88bf3149427945f5805608e22f8c45709a117a65cb8b91030e2d322f1c5410b9117860498097051a0a1c2a0853a8bb30abc16245a58126025409281a28ab3100429b45058a0a160a2a6c54d0519155e26a84e68a9b031c154453b803200ac110451588ca10ba289c18b030a2d9a180c201047508261268300840f081c10485828a2307e411d44b585da0c6c05844af8196118a243c0f508c50a86078835d0541117e048843906f102ce073826f0165113e0e2830502f1102e2c985d0880b111423044038cde17da1eac49b080d0f36024811a877f0f7c30743bd81f603fc5a043b995a214cc56543b780ca28820b5c0fb031206c40b588b5025d0ed602f84f104410ece02f8034876316842c1439789ee14fc2a080b6872b033411d801d010d0e360e1810d02750e1e0d58e5f02610e0629c8377863e0924183436f81ce02ca1b5c335056e0c1a1b1c0ad03490d860f685d509990d6e0f684cc86a7134c273434d8baa17221a1c10702f10cce2a585d0865b0e7c23d43218afa13ca17fc5890b750bb607480b285d7072c26642d78ad61392155c3a308f50a9e2eb84c8853f152c29d428b83d20d9a140c12908f109fe26e84db006909762b884f684af079c0ec80d8849f049423a423386261722114c3110b91089e02c80b08447016c110421d81ba2dea099c065090619cc6db813283a700fc1ed83c3048201ea0dbc1351a160f7c680413587b60f74682412d809a02c208cc54308610316066855e817303b404ec0531b49020614981f70d89011e07a82a4808714442898582806f0e1c1c28582801f00dc007804301b602f4023808115e2038406e8c4719c62dcc60c8a43013a319c02b808b02dd0276062824303e6337404e85a517b1027616783771c2208b2040c047008602ec06d8081188e037c5b98ce3013a053466c409d988e30645d180fd030a33640268147010e2f644458ce481030e5c023c043017602f406d800f006e07dc023800101c203740408c0d18622d9405c809d1726015472981990116098c13f816704a6155c32181c1037e052c7598333184d027605c8093007602741aa81c10b9a1fac61785ed00fe0f7461940b98002090c608811918450276613809d059e03ec3358e1102590206021804701ba038405e800f006e02045b58b8b0ffa02e45c280c586aa040a05cc1f705fa095c3218e5d06ee0312040c043008e03840078037010204d405c81b700aa0d540e08e530332052c13f87bc826b000412181d31ca609ec6d18c7e81730204021804701c2003c0fb80bd0172314417e82570c8639741bb824f179502e60fb8e5304c6094c3218eb30cd604f40a581351a4902060218047006e02e404041d3987a046462640b981c202e40dbcc59189a058e1a881028173036c4b540818086011c070800f03ee02e405d80bd00ce00dc0408c511732316417e80fd0076095c114864303063ab475985e1113e0dbc61e824300fe3a2c1eb83b509f6022462b4081808e000400781f7008602ec05e80370102090c0b18d25176231fc17e80fd113e060c114416382c603f40db8119190d06de0fb82fd04ae190c72e83770466060c44f8145179d058e08c8b9c8103010c02380b9017a003c01b80811b462ec407e803b02c634920b7c2a902cf0d841ad85c882c707dc03382fd04ae190c7568eb30bc201fc745836f07ae0ed427d8d35011311141e7408183ee358417e82570c8639741bb8c01028a34f2023c04301b6003c01b808115aa011c613808916ca037c24340899862013406d8dab1869011e0b7804716ca037c1c68c0c808f2e4c06d838d181a0bfc0c1829f18220d4c16780468103010c06d800f006e0204044816302ce) (ReplayFast.packedGroup 6 0x159e0eb80d88a7b16ec2b3853c8bf30e842fc495b85d224860e1810d02f521ee07984648f7b148c26c87bc90d312dc4a14191839a06423fec4d50d251ef62ce85168edf12dc4a04765803e088231ac63502b11d3629085190a4e36e21d5c3ab0e47086c27b4717864e1082388c54f08151c360de80d8870f01941c346a380c21a8a381c20104c11bc607081d0826706e409940bb80ce02ea371c86912e905c60da81708d870794266440581ea101233bc2950ced19ce03486728c9f080c32745ff85ee17fa045c0e90115180e07686028d7b16e40bf80311c3e035c50a81c5002519f6026867c8d5b045c23c46a1856e0b9a349c21309cd1a1e23985730b651a0622b84c88cff08441a9467b805e006c110464f85a608f231ac93b02b508d60fb82348c4b153c2a589208c372ce433d8d7a8c2301341f9867c845b07cc14c822c825b038c09645fd8b060dfc2d3c4e10069163e28486b6896b080412d41138226374a0b2c1651939122e24584b50e22084c38b44b5841e0844391448b8e061c3410a87048843153c2e8435f840a08ea166c5e50c6d0a8602c80ae83db163c6c7416b855e15b204fc4ff0de10186030809f00da05ac1ee83db17fa0f5c035861b180a0a845f0416b80da01ac30d83d7159e0f645668ac705422b0208dc0d50abd04060ca80b0804f009c06a8a1480c3018408b816b03da027c08083dd0236169c069806f09061bac36682f50d720c9c1a082cd197505ae0308101013e00ec07d811b022e034c064806d00d605ac24180a10c2e1bac0a98e0b05ee1dbc0f7416b8202027c1ee85a68203027c037806b06be1204080897715da05ac371848b02361b8c37582f705ea1a84356416b813e0d7c1ec806b02022c8c0308481022e0354069806d00d6008c370815303ca1a1c0bd868115ae05ac5548421089f126c597410180c20d7c04f8481022e01bc03681010396256c0f686cd08ea15cc2c08349063e0bbc19386b886bf018408b806d00d6054c0358b37013e01841eb80d50192119407d80d3019201ac0118017097a06e421e84830142187c0f2864f0d0e12ec0bd8ad90312126c5558b31083e02c2150c96b01aa03243a6810282d303ec050411b80d6018408b80a380da055a050c1b9090604ba04fc06100da027c035811702ad027e08d809f00c20f5c038806d004e005c2fe86111a162f746848d0d01420ebc27882a10d250286038806b0c6a12d45bb80dd00de327420c80a10bde376c3b28c6e81430374038806d17ba01bc64e803b00463a5405080a30eca060c0c482a118de307c132835f19a205a422782cf19ed12d606a80c9002e19fc21284b48c23018408b847a8bfb0d743fe419b833617221afc07100460a641498cf7089e3342150c0710d7a05961218c6e82370184080c11706bd027e038806b00c22c24312809e8177023c0fb85dc813f01ac038806d022e034c011809f154a02ec569817b032a054a05dc06b00e201b45648117013e2a9407d80d5036204bc30b8e3b01761a1c370847b02ca10840b88b26817701ac038806d159203ec0d8812f0c2e382c71d809f154a03540c1811b02da0124590842109362c9a04fc06b00e201b456480fb013e2b4c0d8887b0201027e020806b00e201b456480fb01a6008c0bd8183023618343088e510bfa04bc05d81ab013e2b7413182a115f51896035807100da2b2423f8b2a8203010408044c78c2218921afc06b00da054a1acc57308e9095602080df0d8506de2be847882cf0d7c12a41358a9e0c9c205406180d6018409a897302ce06dc59b87bd00d611f41ac86e30296131a3dec07100d62ca20dbc071036e34221acc14b099506de1ee8d18826b01840368359036e0f745f0806106b206dc1ee8d1d036e01841ac87bd12b60f745d5848307ae25a44bc8134836f0184038806d17ba01841ac87bd12b60f5c0388ba5036e342c4b4847f12f234323dec35900c233c41ee87bc8d2711fc349435980c201ac57a895b00c201ac580835900c225bc038806b15f60f5c4b4806b08fa0f6457c897980d625ac4bc83310b9125e62d689010dd525a62e2896c86b301840358aae80c30f5c06a80c900e201ac4b4806102ce0d6455a8abb07b22acc081896b0e9b25e4232435980c2059c4b483d701920d641ed83dd177e1d34081896b12f31914152435982ce01c4036806b175e054c1ae810282cf01c40b38bc107ba2f120b3c06b15710186030816706b225ca263c4c315c10d661ac87fc82cf17142e3896907ae03540648465099a059c081406192d20f5c06a80c900e201b4035806112e625e45848b0f07b22c1c263846492f325cc4b483d701aa0324038806d00d611944bc8d3907be131c696497992e60f5c036806b07b60f7469884c792d6131c0ac497380e225cc69b83dd1a8925de035867b16710186030835f0ff925d66b683df1af921a61ed83dd1aed01864b485c90296133403087fc8cf70f746c1406187ae1d34035835112ee018443482f70cf625d2434c06b166d1a0e24186e280c310f4037806d00c20f7462d8ccb180a359407084830d0621a24bbc3d70e9a01c46bd82f70cf525d61ee8b3892d70354064896a92e701ac5864971965a0f64592496f80d62c0a4b6c14b099925ae211846092d30354037806b004e285431cc07d0c711aa610986a892cb090c640495b87ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2772126c24d04cd27de04381528d970e7436549d38b9e31ea4dcc095012e36f24d6c5c50349266604c8998934f33545be826518e91f6619383230fb126661be8034927f105426d837d09ed22de07d812e914b14cc129487d942a004a42dc94510b324f42598956832f06540cb815a903f0c8c1a4479b8b4221642c1410b8216207a3c9c32310b51e463cd87910f250916107824490d7083c33348698222160a42cc2b9057600d23cdc327065e1e6a40fc8b7065e21f2408c489006a048423a41d7834a068c0eb8dd284970c8c125480d83ca132a3f5cc9b0fd62bd2085c327064621aa084c1090216160a2c6c58d10d11ffe291859d0a39159e0f085668dff0bd417346d986461c42140ca570b75079e408832f103d07664fc890103b20a040f38859024a11ec1c786ff1019079e01389f7062a0adc4e985d3135a0ce436c883d03ce13420ecc90103b10a0609289a708f507660ec82808b2f165c199437788d21ffa140c8a5062a0a044cc8377127d076601385d3062a16e44b581d90b0226e423941d9804e0c542dc896b0ba607624fcc0270bae07a426649f7873e115c23d84c90b8610cc0cc84ca93af15cc23949d588da24d61cd847285030c542c084731b960a041cd888b13aa0afa0f3c027062a16e44b58545135a0ce42e981e7004e0c5426489d708a624d24fac5d30d0107664eb81d89367032c1a0499986ee2132452c80d10b226cc45241d9804e0c542dc89dd03b226624ebc9d7032613324f9c4d50a6d27c6225816093af11ec4dcc423099126a62c88d8e933306842e48427099d24fe40389b311410dde1bb88ec926b274c4eb874891e708442ab48698b2a165c44b4377892e0dda41fc59d107d212625b88f2907f174c6e745f18ba617c241ec45b08a603623ffc11708e91f8615682c4804f240401346a18afa11b44bd45a789be169a013c83d004e25144ab42af927e2542013c83d004e0abc4a882af107a009c49f42af907a0abc4344569856e26a435042af8ad2266441e82af0ffe20f42b489990fc222444d9883e8fc320f42b48999096e0abe26a8849100624d444c8215055d15a641e87e1135a0c7c47689ef092e15a2476c5870b751f8647689b913be1f824dcc9f10a9625a44dc49f1909226cc44c49ef937a24d2163c7af09421ee20b0c09902c10abe157858713de11a416349ef855e166c2b649ed82ba067a4f5c5ff0ae6093a41ec9ed13d620f410a89b1071e13aa4f6c027135d27ae25880be8a73135429c454989ae16642a489e9845614024f3c39f13610e2e225838b1429279601b825e93c7382c32c49e180b2068a4efc54b12d127761a0830893b7157467a4377853e0ddc2b443b189b20ec2210c597084114560498099018e034428a4021812a008418549d9857e0c1a4ebc02501b1275604a80cf06820c2a4e9c09500561d22013c027139f20f44e749d188e6170c190483d896612c441e49cf909212dc41f430b86120c2c04b82be939b025404b830a857f0af415f8034938307840d280e302a525e626e820a9247129424f88868aab25e421844998862102e0748464804f009c24c85890962029c1d389c08703135c2aa83810815009e4e68499004e0e2625985891246029e25285ba804f1624532854b0b76009c6e2853f0862029c1c484bf098211ec7298c5e939b12c424c49c78a4616d2492c4b311d5126643484991006152c4808957138e23d44cc8899055e24924e4c5730b5d271e4e389691131271e49a8595135a0c7c2e849258586083c3dc4499893216242dd83a71249271610782c2893321a401384990b1216ec492c4a1124912662c48dc50a7e10c407483890a9612640cb847a893312642dd4389888e15741c484648933125c24c8c3692f7147428c85f9889a36e21c4c53f0bf1009e013838912f52706259892287130c5429f83a7130211cc23d8433032e0e224dfc89909422222492c4b712491ffe25b87fe935b167c15b8315135926f62a589bb8b2a1742476c8f5096e23b24dcc4b7112115a62a585370ad217424bdc4150066007c4bd49b7841e1afa4d6c307096a26b21c4c57d0b020e246e184150a7e13da114c5d5045121a643489549367085435f49b1824a11ea4d7c4b112e926b617a86a08ef70854109877a926726b4250849f126526b64ab84a5125d26ae10a82130efd251625b84b112891dae4d5895709461daa4d5c49f094e1da24d4c4b5060d13a62be857309d11d2612d8dbc8e13127c38446ad8e8e127c3a444e9846e1482163c2c70d5a13a24d3c38f0c7520ee10787c28d5b0e3c356472189521c2a305c1cd0c151c6e38d883b09521c8238dc4a5094e1c6a4d2c05f00b611e24d1c5b9056e167c2c149a184261afa3bac21504261dd24cfc2390a4124fe25b893e8c5305ec314830a9337120c5a94999856e0dac19a859f05e612d41734997803a08e24c9c59f05e60b9a345c5b90d150e2e1c4838a931b0c4415b83350611262e02b80b0931303a4058498784260d4a314c17b0c5126160de81c10615260e15b8339060d260620e844308e611b450a497f8b3a14824bec0cd142925ee04c848908e611d41be8121006925e650a8443086525de06b834092eb12cc49b428187520a024b9c317069925be2c2858710ad222e03086da8db3018436c44f9911613e24b5c5d30b9125a62cb83270ba1) (q (ReplayFast.packedGroup 6 0x2d145a881f9047608e42d082df02720dfa169c2d5169d003600681e31162263c0aa82d305b60ecc01b839516b50ece4588b59167e078c1658b4302562d4c2408a8f0c3e198421e84c30e2a2a243d941e38256289411c820315262d4c0f18b3f16b212044588b430f2a193c56541e39692071c0e18b4f16820c3c5ac82fd08fa1e72095c1e31d8608e41d9823f16ba04ac286c5cf169d078e5ab8b4d03c62d2a1d9ca9f0a1a144411f8b45076600365a58b3f001a040c5ab450d96b62a7c03181a7019613ec285850f0a1a2d745a9843f148a2cfc0e381c3037e2d3c5a08b43053a023407081d31e562d447468a9d154f08e451281f1169219dc13182a516952a7606980cf131e08dc1d982df02720dfc5a24a4581962d2c154800d969a2d2c1ae8351001a2d0a33ccab30475197e1c284788c9f0b2c5128b49052e023c11c81f9168a007411f80cb154e2a7c33c8b5b087e143c5a9400d96b62a7c0708b4f034e018c00682cb1c6a289411f8b451692143c2858b5316ba10fc54e8ead148a0f745ac400d96b62a7c0708b4f01ae263c5a68e0f16ba00345a9850f0c9d00360d3829d087e120c32f8387011e00345a483c709f60c02565cec316b92b261658238825708dc017812b11a22cfa095c8b102562d2c5ab810306a20552563caaf169523460e3813a8017173c5ae40098012002c4684a2d848628b255dc1ab035a2ade59f82e1169d2ace2858b5a90d30b8409d810f10d108be0fa8293048608ba557c0f516ad2a562418a9494772a6c5ab45079bb22d440778087155e2d4c2838b4d169619740b18db514762d3a557c01f0cb62d5a1cac3eb0a1e0e541e74aab8032031c553cb5b010e0fcc5ab4aa3830605e254ec08f052a39ea128c293169609445a44a9b87ce2d6a1d9c243169a0b645a3437f86fe0eca54cc2d9167d02d6101820103f20a1c1898307016a08041898203061a00bc0d2817a952b04ec59f4a93952a00745498086952b03345488a9387d62d6a548c0331b711c5638a8dd916a1265e1ae8b4c9163053c5a648af85b22d3243cc997010d0b5616a8b4c90ef0f9454248678c962d52432c1471699141e27f8371087e0f1a282c5070a09029618d80a503490d0e23a824f0685215e6b883db166d17a642b85e88fcf1f9c43b832f11611f9e193832310c91f6e43c83270646219a3ecc7d90fb60cbc3f3487590ea0cbc4574a8b86262a2a547c1ab090204c2540c08f15012a3600883c095170c340e2830695130774265486386460c9c4314793864e1e4a3c1c7830eea1e92543c0ed150b014c0434a83842a199a36fc53f074e284236eca830dbe127c36e4a83894212943764a81852a019253fc5431b2919162a0864494fb025c04a82b7061929ee5778aa304ca2b8a3dec0d10abe1ef21dcc3b9157d212e0c381d08ce719cc42581708e7f0aa414341b7874e06dc50f473d8e7e2334253873c8e7f128c24f873e8d5b1ab425384a311e91c8e2a083ad0e4529e614780e7016129de26e8219143d29d62a083a7015a155409286ca94e7129c2dd483b84de3b22404c789109e08443ea477b8ef620ec4044a6d9c7e1eca533c56b05852996716866c8483090437d4a63884a089a530c0e901c60fea4f4c5a105dd16662cc89e882d713540b54a5d84b20c3252dcae707ba323a451c01d1145296626c853f074e13ca27ac54109e9295e1d3847294ab2c0c652824318ed294e019802b004a007418a89d894a321f41be8012948f0174239485794a2215c5234a518316291a459c18b030a2d8243cc8b3065e21e22b2c5bb0aca1742526c44507a5292e26480f309992926373801f010d291e5b4818516c5215e0c48c0a8f1f1f2c3c782150efd1f8e107821110ad1f3e3e7881b041e1f8a3e7c21304221f3a2fac5f501b1291601e807a948700b41d74a4181fe04ba51fc1fd0445068618c81a0947b041c0bd4a3b859e04c230ac6bd0c2928e60af8158946f12042474a3587c23c42519c03900f528c606580d708c128be00d8031075d28b60f9822e89a3174c2684a29913e09bc1054a2789b23be2512c20104711126224838304bd19d61f48086897726d42b0416d897605b471d8674944713fc69d4a07837a05e245bc543054500561b9804b002908f6102823c8c9f193c12f89e500660b6c11e47ff837211fc45b46fd887a1c5237dc43706ea0f021dfc0fd035205b21abc03b077d0d3e1ab834f0b911b8669584ff1a45027e21f81f3013d046e08d84b309621b8237cc07100da2f9c23e8bec8007000c09746d3890632aa34acae909fe2c2208dc11b0d291a0e038806f00da1684503857f05dd046e08d86828d531364038806f0ffd1a0e48086fd00c21b4c51186fb0a9e01c403686a90df214a460486831afd1aa603086d314461bec3548352944701c403785270a35288605681188757150c1d54a1f8a7e3c22501c5d30d8510161f3840492df150450148d78b1225ba2f3c59f1b1505ae2c4816a80cb01942f3435b8bae0d6a0b7c0e902dd197e03288d6813f13fc32f809e943b06ac45b4a1386461742508c093013210c2507c6e3167928362418d3888ab15cc2ba811480430c5404a8097019e11540104a0b86462082504c31903d20692503c5a10a39281620a80129407137410c84f4940306f46e949fd994e090c58249fb806a05d418549f98382) (ReplayFast.packedGroup 6 0x6e621c83d48367035c25741ad818e033c0f741a780aa26220bec107037a05ea0bcc0e502e301540584167849621c20b1c59f0b6904e618d819e800f150c14382910626001c2174133886610bc1be8a148263115c2194111927212cc4a9410d8ae6160417440f98bae0c6414540e78a861182006c06f0019036e2a084f681a70e3c1ff8a2081770c9c1a340b58a86009a04fc5c300f310ac218806581d202ba023c31906d1010e073826f054900360fc837e80132b1c5ab8b4b001a2d6c004844500ca2d1c0218071149e2d240fb83e708ca011c5ae840502220a8c45b826300f218dc746813910cd01e615180f9153e263c1178235168a0b2c13c8b4d12d60be2032c50f0cd1010e5ad8009088a0f9c4c78065054900260888b5b131e2d4c0048b57008e2d7415480d307da2d441b880f9153e0fb45a8803f07ae10fc1e186610bee010a032c461082e1192005ca251c6a0a3a004c065054a10d407c8a9f00c60024006826300f2171c154827104fa2d245a2808f03ea090c5a38b4d1b460d445a181a5169e03840d6800b052a3bbc11c8f3d016a19dc06d40798552263c03c406596a601945ab407982ce2d32032c111086a2d6c07c8a9f131e011c081844316ba0a945aa831700ca00fc01e8b51168a0fb4278827d069a14c2032c263020601945a3809f168a01e45a485330ce1027e38782cd013d01961ba810d078e196432e8e8d1b6a04cc16580bb00ca04c459f4133847228940d3410d80120034086409f86ea098c4c7870f03e6027c31b821707ae3a342718531027225cc1388b488087078c021411182222d1c5ab84fb16b600340238b5d09fe2d4c22285cd07ce00b41e7411189f61444180823f16ae040c1528317051e15046e482da821b2d342418a99152903e65ad8b57045a2d2a06dc179168102ee0dc81bb156d002e5a68b4b052a023c55d80e10596003416c8b3f16ae002c1c38a81077a02542e6899a801703d400684350176272c0058b5c808f2d2c5ad8447131e03d4046804701a711845a680f50206059c2a182a4808f142c5a3822d153e13ec1eb83ed16a200fc5a68da302c62d0c5a780e103c60a642f680470bbe28b45a2408d888e1582032c2e10a19010e4cb8b42804703d4730400b801200ac00c802d01322d545ad843716a614241f386c4801304345a9843d005e00245a38ac900122d1c0058043167e06e40868b530906008c5a0825101f20194753808f16920c143814065805e0192005c009168e00bc046800b00cb04cc27d823a80172d3c0868b5301f2010c59f808d0372120c1288ea700ca002a046c00901a62d1a004c043167e002416780db169d00260868b53011a2d7427f8043167e06e4241825101f204cc0048ea681b72d2c00682cb02222d32046c043167e06e40868b530906094407c8395076e0196018809116aa112c50a40239696008c014800d00ca2abc06c406580ca0ecc5ae4065821a2d4c0be8b4709fe010c59f80f9004600a40068065011a036c09980d916ae2d2c1678443169e2d345aa83510e7219ca046cb4b00862cfc0be8b4702e22d341678b4f00ca00340884065821a2d4c21f817d168e13fc0218b3f0362023412880f905960194099c10d16a6010c59f80f9004600a400680db01b22d5c221813316a905f6017823b005e05f416a823882fb010c0ae8455005e2d6c0be8b57169608e4116810305760ba454f835d01c22d0a0becb5b0a162d740698171821a2d4c21f8043167e02340d880f904a20192088c35106810436086844516ad04360188b57153636e2069c02f1591010e0218b4f01a62d5a021c10d1682043c07c802f063e002c0218e470222112c5aa817105fa0b4a088c00b0222043c4c7817d0a0a2d6a0bec5610015010e018810f0222002c0868b4103660234128817d168e019c1ca85cb131e10f45a9804314761ada1cac0230052003406d83b301b10b4e5a4826184c21c7c12d417d915e05f2128c251005e08e4128839516ba0a7416943b3888e2d5a1cac251005e19e21bcc71f096a0c3a128cb4700462d5c14d8b5d001a111c12842df87ce1b9a16dc52b16b502ee21f843b16ae2d4c5aa80990b99011e2f7816307ce0fb45a78b5316a20a641b88079169207dc05d80f900f22d240b18b4f0be618c42f6863f001a040c0238da3068a098c5a188d90cee06b417d8b411546073a116c3f301ea00340358aab1cc22d74043801f045a2d1c16d86e716a50b6e4588b43035e219459f84830a0d08b607a83f309fa21e41788b4c83c7038403d41a7969207c409cc297114900360068b568257187c337848e801b2d6c0068a9f131e2d2c1f980d701960a940818465082e28c2006c00d169e034e5a68163169500365ad800d168e069c14c80d3167e070c0df8b41168602340708b4b0272078c315812a83c700345a38067034e117c1bc8b55088210f45ae8b5307ce0e0c2c74139868a040a095c1d509862d62069c00d168e0b3c0d380d3026211fc5ac40d3801a2d1c16781a701ae18746da85eb01a6090c5a28b4b169a011c6d1826b16862d24070808f03ee08d42ad84fb0ac22d72069c00d168e0b3c116866b168a2d245a5807984d6011a006c00d00f22a7c45781e280f3034c00681bf168603840e18b41038e2d3c09580cb00f217b431f8aa7115e0032069c00d01a6033c4c7803d007e))) (q (q (ReplayFast.packedGroup 6 0xc4c018801b061605dc06c4111822212c43b747078e5e129c254888884a7094c3d784a70e0d1cbe39784a50e691e4e25084a512a51c06380828881cb039414647858fea12843fc4777905e12844194349864e130c1a447518952128c443474f89b21efc1bd897a8e770e7439d47458bae364a39dc4d9075a17f2386c3a708b90aee06282ba8e03262c14646eb875a09fa190c3a70642295a372c0cd01ae07ba05bc0b701ed0b9609e82e48db701640d246d78c720cc22fec2ef0bf91b561d283fd009e11ea368c6cd08ea11cc1cd83d48d9b11b417783d5075211ea26fc4e109bd0e562be839508e9137e2be84df07aa11d22e5c46d0b951b26144829305191b1e52384748d4f111401b4335856e0cd44ad898c866f0cdc06c46a58d4e1a943a846c1923e129448346b9922e12dc486444b889612c425b890a8d6b22f425288b881ab03540568692808f175c0f480468d5f1e4c4368793065e229a355c49f0ea11aa617784748d4f128c25489048d4b12843a746a38e8a129c46f46998e5a128c44146978e76128c45d469388ea11bc0eb468f970634f420d8d2e856b1a3c3c240d588ea11ec237846d075e0ad402c80d48d23374c0d0468f842a1dda15ac2b5075d1a163fd849f0ff1187641a84a5105d04262be85810c39005e00b81088d07005c363462d802e1c3208ac01702290f5600b83d4872b005c1ca45a7802e169a1bfc01706fd008e00b80228bfb005c3cd427f802e09fa2fdc01713b117d600b85f488bf005c22f4567802e159a2f8c0171331164600b88108b17005c41e42bf802e0afa185c0170615161600b85fc8913005c3164359802e293a06cc01701b100d600b803485df005c2444257839a0d2a11ac2e103b107b600b80d71462095a08dc54312e5035650081a4819314fc21940a3802e024c01a8489126901c60178259140101be07a89ca80db34e465884ff1a99005e08d835b002d01ae1218bd080c30d6423340258a82365200bc0a300c20bd411a80170d3207b434b4017804a005c051806100da088411a82f5019201bc03582a90a562952036c07100da162c6c740718146018411a82f50e021bac11a80d480db161403882350146018417a870100de01b415682ef063e1c42038c0710146018417a85850d5e0b1408b82aa8b0b08d40f68d8f0b221b9211ac235068e1b32292ca670d2508d603086cd00de01b418f89e9056e08d4191868e846b018405182f5046a1abc4d486a6846b01bc030806d063e27a403886830a4a0adc15686cd046a084c161423586461b22038c0a300c20bd411a40618be201842c286db0d6a1a8c03086d100c21a44064807100de01b415486bf04261b5435486c10dad17c62f8868500e201ac2fd46858be2028c29482f88be31a1442580a305f217c408d4685901e212c035806d02a6045c35c86ab0b0e176434286a510af12a42dd46ab8bb21aaa425c1cb06961b32407c06d00d604940a981e502351dee18d854112d51be62418be08d8308ac5e88c9d0902328a35cc6b905f2028a35cc11b107e1b0435c80d581920aa406a807100da153c2b0877a8b0b1614051c6cd00de01b403581590396028c172831f0691028e37c86a70146045c2ec86b88df301c437c847f14191c3e3878c7c901316742d947b18a9e33d23bdcbe31a1e120468f470f89fe3212367c70f17ed1b3636684b70d9d0ad602e89e0814701ac05142b1856a0ac440c47538a520e8c4e885ae8e9b167c6c4473981d62a1423d44058ae6375a084c10908e21012395c04f010d1c863bd8808830f1c840c4818717351c86004818516d91c563b184b70ebd14ce2998cec8e1b025438645658a961592389c313060d1c3e241847f1ab91bf623e8be68d8b079409c41158afa0452098c54302611ade675848117b51a2e02882208527015c1104253894a1c820fbc1f70526094a1e1c47f07851a2662e84c31b0519e66a78a23196519ce24086fa8cdf36dc1e1466981ea1192327c47d08fe2fca31bc5750afe146230ec0370a41180652b857d143d04ce2e381328bd71d4c25189148b970dec23945a38032290a2c7c58f0c5d16162d182f884631614118458f9cba0f0a2c2c323065e1caa14cc3270646203a08ac1150b4d0a5614c82951929156e0c2881e8a1b043c46845078f7212cc3d843d5823e049c01a41a983520f520ecc4e303b1141607a82ba82c70bd40b144e78126285a269c0dd14650efe23e86fc833306141df4021805a00820bcc19902f105f60c9817c895f070c6fe446181d2298a22fc31513f511562ce874c80430064010444b921212cc48a44418c963c44217443b81ca089a21ac5850b12213220bc3e1119104060728100880b016c6e343d581be212a1e1c1b114810ef61de885707ba0f6459143bd9af235ac1ef8b288767174c2644395825204842d34387804e150c345437d8b3a1efc71a88d486f30ff440e83fa86d30bd416c42f3846e082a07cc2f301f10d76344893b08e90d5e1cc847286a30b9c174892106f10c1608b89ec85fb136450f42e18a8608ca16dc4d30b310b662938dac85ab148c30042d39072208c09a8812859b152c2a789628577111c232428b894e1c4a137c4ef0a59094610a8a6709cd08ee0d2819d062a044a11ac901111500de01b8db8845f152c29c422d887a130c23e83c114ca123a0ddc0fd06ad) (ReplayFast.packedGroup 6 0x27742fd8071004d06fe2c38589106d02d60c081bf07ae16042bc857307163b0c15d80c5085e02d40f741bf87ae06fc0a7846d0bf20604067846908ba186c1de8da3076a34640ee850b090a151c76180c503de0c5401381a3050e057412485a50a2a249a285c0cf03020abc067818108da0f5c2fc845d037e17d40a7861b1b460ef41da82870492151c2858539128506fe2378739037d17d60a7821f0e420772285c18107ae117423685f90a8e033c2378ec3018a04ec0f789b1004e0ebc029805f037e186c6d1850b050e3464124806b0a721f1a2d2c539108a084c3db41dd94b6324a0c0c019019e11ec2b981dd0bce20fc2be83b3146a16943688181088e267a2d2c83f0b16228a28ac947093a24da0d6c63b0f4d042624e8848819f0064006c46d0ae615f406a852312f611bc2c085790b5e11ec2e1800d144d00662c085790ae6034400c80d5006e1ef200cc0d1019e031c2bc8573003220fc2e985b30abe042417a85f48033006401581ad0b4a26c42e385c50cca14542d148b981d60272415ca0b10450c3e15f830e8fe321bc68547838b8610ca3abc7570f0620ac10787f0916b13f414848b18b8a170c1518ee506b20a3a402c52309e90ad60138e04826f04dc15a46e387162012044c83301121b8a457c33d002522ae092836303ca06921dac8a3076922a612785730b6922967288e2d090610f454680a090df11fc23e8bdc80d705942408bcd00d62b02353cee5067509f613e82a2899f1a9c26744e1806613842af84548e9327e438f425b84b605ec3a447238b3e20f22d8c5230b61137626e820708e5144e12c82f2830f061c60781870a262e5227cc4b110f1086e2a0821b075a13e226ec54109ba086427b42078afa1c8c17740e581ca1c020fec1fd040d1bae09283a708f51b6e25189588c53026c134460f84ca33422fec6eb02410dfe151837e8a63279c1b186da86ff14c463b42e79d921dd20adc9e7126504de10982110fa5034e31d80d30a6d02963a6859f0b6a14b426f85c50b7a170c2ff847508f61604237846d10de04dc0ad801d046e228c173833f0bfa18a405282a90c1d056e237858105de0dfc02c805305221d040ad488b8b2616543da477d908a084c42282150ef9212e0ca828c8edf170c2e3836c8883192c2208430840f081c42544ab8d9612ac202876e8eaf138c3ab48898a962112437c86f02ad0fd612c8a52878b0fd41e240a5824a029236dc9b1024a0e9436d4887824a1a4a441c9ff02a11d960198764860b3ba41828ef28e13357c27f8cbc8ab7156c253870890f312cc3ae48558aae21123a9c3a508f518de115885485b7153c16d44ab8d9618da179c4e105e5101624f84aa81ab10143a940a38636035202ac05501451ce60a4873890eb376439dc14d08f51a4626c80db073a1c8c2dc85fd0d211b6e0f28759034914be297859088f3048c36d41218afa048423c469185e61cea2fec5b904b217f2179c2b905e507a649f8012834307a40d0869090e3059c35783bb0fb506fe0ad8157037e04ea437ca8501d605523d6c3011e391d6e4fe8c7a8aff15fc2c1473f812e024c063873e8a2b0cb428a82ee8aff082c177416582ca2bea1b7c05706dd0b1e3d682c6895312a43b484a10eb512a625484a3125d04562bf811487eb11241fa47ad893e12943d6453d880214f23bac7750855218e431887484b7096c434486d860e0d04434c307038a36f2433c4230a891a8623a85730d4121960df835c90bb217419783271151217642e832310dd092e372887a82cf059c197824b1155212e53c8288907b174c2d9476f894e24aa172c2e502a1104e2df801314a2104a04cc0930132031c068876e8cd3267433442cf97d6349c1678cae906b126c59946e38dc6283a419cd831ae60f7c59c47938f263512404c5d510110f4600f83d0905f328c45a8c748a67333c2998cf486cf04141b344138866104a408c03b00720022371c6e312e1203e4a484b712b11e4e58683dd1a6d11de2c084768d07026421640f381e6118a0dbc683036d1d6617684ca8e171e4c496849f12611b2e25284a109521d8a341c6df074e14fc365855500ae1a0c53b80af019a03a450a8dc48557049415544ab894612843ac44078956198c203455b8e16128c3dc43038606156c77447358e6a129c24f87328e6b1cd425188988ff3248c4df454d812e024c2a647f5836e0e9c53b821b0d05078604b8093051d02960f080a48fa319f405c82908a5f14bc4b74643824a0c4c4dc864307a91b3636f8a770d9a295a3bac44907ed1b0e1898643857a09646de8a8b1479067e0cf83638b8a1b0a155c1e50636069405583630c86093a0cfc1e5024a0aac0cf847b071a0eb44e089f685fb083417e41218252048413f47578eea1e0c10887d08d7b0bbc12c87288c6f18dc3ab450d87a20e161c2847282ef00a40bb42dd85ba14320ebce7f00361af42e085b9009a013c0eb47bf80c6392a0dac1c710d105b60da816c86fb148c1be434382260d0a00ac091002917ee4e685fa821315cc08447af88e2160a3cdc65713b91dbe232842c834307a4504810703410e5612789b1072a15cc1f2851c8273049409c472f8b861714144436f84f60dba082c159020a2342190c53f064118de24f8758820b056c082815886af16042ba86b30c6d0c2e23a835707a90abe4d782ae82ef)) (q (ReplayFast.packedGroup 6 0xa3c0118c95052a0a5c0fa8ca7196a005448d85050c62025404984bd11660742011c07717a6326c01d8ca902562e7c04b8023196a0a7465381c70b9a32ac06c8171196103660958b9f0306062c41d8b6e80470ed4656843902562e7c0118505038612f4609818502d901de01d8ca902562e7c50e807715d20b7c5b7867d02562e7c07d83b5195a10e41eb83e9078632aa03bcdb50be6397431780bd02562e7c01d8ca9009206bc147807300f618241eb844508ca12f409781d4807706bc0958b9f081a01dc5e98385143a3974317803b017a073a01dc07717a60e140958b9f01f600ec1eb83b5195a10e40d78091076e038464d8a8715d101de6ec8ae900ee304c04a81c301b232c20f1c38708b90366070828f072e036203bcae901c204ac5cf840d076a32b40d7849b033201dc31581cf839e04be1a28103193500ee658840d035e04ac5cf84c3025e00ec0f18eaf0de110360958b9f0306062c2308b6e82ab04ac0e5815487ff018c1ef80e11c9206a21e1c0a10906187c330896687830a3c43b43b5825632bc207847a87571ffc6db83be872f04ac5cf803b088611146568cab07ba11f4120c24100f50e1651a86d285bf04ac5cf80fb0316010478a8a1c82e30efc4f183cc829311f4658412b829204ac5e98171027a132a0b8c1711956111416f8db902e232ac1cb838485bf05c4655817d87ce32ca095c397195232c4147812b07ae0f7c16f412b82fa304c6588149097a11fc09583c282fb05f4658847f02e232ac1cb8ca9029212f41478c4109960eac57481a90be6194c24743ab809e19d20d4c03f03c505c61cb8ca91962052425e83d902e22f4c51b88a50cd905c60a48397195232c41ec8125097a0a3c09e89211882304c09f8ae9007e038403d85ef0be618cc3188895035210640b843a18b1e06a21cbccaf066232ac6588dd915d20f746578dd915d204942308b6f066232ac26985f30ca632c40a484bd08fa123a198ca35195d04be6ec8ae8802338b472883c1002204ba0b8c17116dd0b7e3958ae8829332bc147814905be32a419888c9195632c41c9c3d908fa02d2198c2df19520cc4656837302920a3c1eb8cb1024a05c45b7804508360e4c32886551c5a17dc2698ae907d204fc655867317a50cc60a4828f06610b7e0a4828f05be0cc6221846285bf0b7c1f78ae907ae05241478417195632c4656837508fa08b41988c4102f22dba16fc45d0293052465589d505be32ca1c5c90110b50526658814918820e2c65483d906e208b21c5c149188232c420e8cad06ea0e2c09f8ae907ba08b2198c3dd06610e2e0a48cb302b20aee05c8c9a829332c415d8425083a2dbc6568149027a2ba45e9838387ba1204198c24109a50aee6588ca902fa04f46098bd308fe19bc1df42b38aa232d2147ccaf01ea326a069c4d501a509ce2cf86fe84d7146428e844d0abd096e1518c7684ab083c13489c505920d2c1598254823316742d740698aee150403484f509e60e8408c84250cfa030208cc5c102322a1c7194119851e004c36b8de1039101a62a08069023209ac2788273057610ca08cc5b900d21c0c2e0857b0aee15bc2bc854104b60e843e88119052218e4147c41d0181046621280c080d315dc1d585c114ea1504034828f072e14d421280b9018101a653a8069113e046415dc647066104662bc80c11c1219f2034c4f10b8229d420c8541051a04642198ed107fe191c32086190c9a189c30a862300d210fc02282970a3e103431042a9929a12dc4ae428781c2217a12dc4f70b7e160a085c901021508e66b28239163501ae035882e849b193c367423987ba356a0b6c49b02d906d60da878e825304a417741b5836a1f8c4d587d6836b1f2c3f1880a80fb08e40da801f035a00c4019825b0c7201f4126425b803e06b4198424d8be2193431383d90c7908e60198238836b007c0d68033047216e40da8ecd1d8603144f88012836b15dc2b786410c4a14841c186d6835b16e433e8087019a03bc6f48412830316744e3415d896e02d2084c59d0b6102d64188911016a243c2c485bb0c26125c48440b5906202d448687a90426155c48840cf8426199a05ac0b50a46240448940b5816a20c42c485a11202244c52c89030b761294233890a816b220405a87f70f5226dc41840b5910202d42918ef7122502d62a084d909e625bc48089130b3a08e43a740a5841e0932051c9b3055101c623e8483180d001e0388181000e199419685c50d2612ac00cc2ff139d001e0c08071019e0064236857d016a028c05282af0dca21ec3a08109041a0a1c5128455000e12ac4764109939e0bfc333873c814b0bd405240b5819e0604157847b071e13ac31d877c80e30604067801908de16042be85790ae601c417a874d05b2171439c80a502ae15a401381b50dca138412d4071803211bc2c08071016a0c4c3a4815d037a05ec4d8856710da096436881ad136a04220d6c57d0ae60f2c29385168213033c1c78181039611b42348739075e228c02f8239055e112c1a582bb0212121441781ac8213239408488ea8577239c47f849d11e904ce3e184b10f7502d6038818108da16042be80270dca115425a886d0b8a199423d887b02660604067838f055e273c05a81dd842613aa05ac587058e16ea038c019030202d4225846d0b0219942e2847b074a0bbc76183410f36) (ReplayFast.packedGroup 6 0x93408887091ad10c5e0e08340862313e438a42f786261b9431681ef0e920ce418441838306204a088c2ed0222179c4a0884305fe127c49c41119126044447889df1295029e053825485db24041544149873a05220d1c1a3004d0a1e10c851280d301a4322408f811e0a1a171c08f0f7d0b7e04785dc85ab023c19242bb818e2a12159c55f0a2d0ac61d482ee853f37440094295803214aa0f4c54100d207a2149c7fd0f810a3e0a8845e84cb0c544b5422d999e0994634404f809e03bc6a3404f810e2a140278d33176a0a3c69d8d4b06e20f641d5822d17de050c627428f810e007c32d8d46847307443454097812e122451c41ed8a961dc20d0c5d703da068211ac4830169018e0338063048d05be10383b08123179c0b7408f8122023c14f86f3096e1ba20eac1d5139d08562dc88ae83a33ccc14841b7806a0afc52e418b934a0882097c12f017905461fa802680a711ec02986a8823707e41494105865e1082073c61b1bba20ca00cc2f7042a3724073836103a20d8407385d50b6615c42ba85730b6e372400c8da881cf08d414a88090baa16dc6e480e7051e0412073c0b9117206dc04e80e702a104162ea85b7056214a40ae82951012377427883610b6615bc082818b02361e4a0c5c5d50b6e14a40ae8809052a377427785b30ade15cc0c5834f02ba0d9418882b304720cbc0af84b30f390ace52b845c831719a43c941058baa16dc29485b30ae2372408286350316220a158c29506c20e3c11a88091b920a3c14ec4e5026500a60148a2e852b1754343428f845608fc008411b82361172120c7c509661ed211ac80902230d6c088421586b6273a0dbc0b911720db203cc6cd0dd627540db83a70a7e049c03c4209936222ac212880c83ab3ba40af41d392ca2c320e8c58913d617fc2b98a570e0e16ea00cc1d113ce1cd400c41d1939e1fe417f4029805e00a436841cf8cae11d20e3c3bb1af1070e1d184dc83530f7c0d441b989b220120dac6df0fe906c602c8758835f29f434841a380ee07944d888ab06c61bac23c87588333174c266418f862a16e411a86070d7101f603e8a0482bb05743d5418b862e036c2a087d106cd061618c834c83071ae40c186b90dd6162434c85ba830721fc0c1872d05fe12940cf8884830721fc2c4885682fb135c2ac417193be2112094c129034505be0be802702de20a418885b902e2240442985d50faa1e2442288f3109e0354303852308ba1c6c54b85ba82fb05c4480885302de20a43ea8789108a057c479884f05aa2064158832f041105c63c488511202214c0b78829108a37242a4881882df22243c488451202214c1a282a302de214426b859910320bd44ed416f908a1f543c488f3109e24044298523068a0a8c52c80d508ba346a0b6c21504d21624164818f0b7505a61cf84570d021e0c72984ca80eb26d403a415f919a12dc463415b8b720c544b580268233148c08c415582ba24720a4c4db09ed04be121870e825b1f3c3c08773042a1e62095c1b5190503ee171835e81a7152c06940e7862237a206cc45b1b9902be0db83a70a7e049c4ea86cd00f31554057897d00f1030e2a78736817b1a5458940a1864626f2045c3f10e7501de480821f036a0dfc46b8077011616ec05087d70a4a1dfa050c0a10946094442640a184a214c4393408b843e06d41bf807711ae16ec36d85310ed901de10f81b506fe235c2dd815b0ed5012617f8854805b0bfc4164023854a1dba00ac54f1d6d004600a801102fa32ba00ac01500ee32a40168ae907be32c200accaf0022022c6dc801f005a2ba400a8c41051e28ac02484d316de326c011816e80930ed465680490022022c6dc803100ee32a41b98015188217b433181b9182606f40bd81e5089501266578011051e0122045c011088a32ba03bc331002100b600883c1025611ea008c02d002a310400883b5195a32ac0a18ae919620f7437d865d0ca600ee4808492802332ac5e98011090232c2008ccab076a32b41ba843717a600ec1e3899119560ed46568375086e2f4c008803b078e01dc30b8a710c0a102203bccab17a604ac0b48b9e807704ac5cf80fb0cba36d4050401182562e7c5e980fb076a32b46558437083200ec654841b16de004430483c2802304ac5cf80fb076a32b421b80151882013409681010306304c65881b107b212041e680110c1900ee5e98cab00762dbc03b8ae9057632ca03bc3b5195a0e0c658403b995e00546208a2b19360164045816e802b00546574023884e039c1764015996200ec65483b5195a04ac5cf80231826024421c81af002a0ffc5748155124212bc6598315039618440d24049888a1bd2011c0fd030a126c1e684c703310056147801500462ba40248149149232aa024c3e90059008e00a802302fa00b60a48caa804700ec0958ca9004632ac32f86e6804702f41da8cad0872074c27d808d0565005605e812b173e00ec6548049076a32b403b8bd3002a2ba4011802d19561824120402d851e111437383d3005a057c6598ca70a120a7465a402382562e7c01d8ca900920f5c03d85f30ca632c4261848e802b0ed4656803b19520dcc00a83d707d232ac1168cb0802b01dc5e98c9b007632a40958b9f002a03f460980950386173465580b507b232c200ac07717a6326c3248c61018602f401d8ca9035e0ed4656812b173e)))) (q (q (q (ReplayFast.packedGroup 6 0x93c03480a5111e028435d80d5074e067c006806308ba226444e8ddd090a071a052c0bb008e280c15783270176049402389b1049e0e9c17f86dd001a1c4438540a1913601a605080a5014e02fc05d80b50dda0c6c023859f0696072c034834702be0c7c2dc82b70e4a05440ba82070bfa160a05ac0bb14ea0e22053c97512a102960508263068e0294191858902be029c3cf40a5804e02ea050c5e7008f24044af804712b20a4c4264047814a02ec02385410b7202843a28858814323f44af854b014225a445040a18142029405d80470a821bdc0e1821b035e052429740a1814a02ec023895f0a9623f42dc831b0dee08644b488a1056e0e040b782a8808f234c05280bb01921bdc4af80b51266070c49e859501420ccc47e831f008e0682052c807019e029446940cf8176009c1ad81a3017503260678959074e02ec06789590dee048406789590a7e13dc10680c901f2234a064c0d9019e256429f84f7041a02ec53a8807004e114c31480c881b3033c4ac853f09ee08344af80bb14ea201c08285b9062a009c3a280d911fa09a413389df01360924450843113060582082c8d30176033c4ac8a75100e02964af80a5109903e6333884c819f213409b87c0817705c405d8901019e22844af80f912b224f42cd85d906ee05aa07cc901017605c403c80f8819f02ec480817101f2240405d87c10dee042436882b9019e234c03c816900ed033e48080bb02e2041436c80cf0cce0aa417e8958817705742f380bb0e6605c42c4816d0ea216ea0b6c15d0bce02ec3cb87330ba605c40c1889d0232226c067816d10c20b843ef4183883205742f380bb0f2e04140b889871136095436687de817702ec0824171820a0574480884d0bce05c440b4105821204140c188f6820b04243d1810902ba240447e85e710e6209c2e9811911f226dc3f78541020a08cc456418382121e8c41387fd11f505a6368802f003a27543218259036e2a2c0e7415d82d206340ae816910f2073440f8a1a82d3273c084815d02be23d4181876282bb060c0ae81690f72273c0c789a112a1063e4e786bf136e083440181b912aa15244a9416982d20574305818d821224920aec16902ba042443982571131060e084816902ba240445088fd0c16255a0b4c15d02121d1c39989df0ecd0576480815d02d21da42cf82f5056e0d420b4c15d063e1d9c2a589bb0eb90576480815d056e05a44ab88030b3e063438f8921030506360b4831f13de25520c2c28702dd05a60b489ce83070bd41744169894e0bfa0aec9cf02120bfc35686cb04aa156a0aac3130bc502fe05f8802821300644808108826f084c292410986b62162052c0a50f8103e625482fe816b10d42dd409182d20cb2047c0d303b101f62a5896080c70554225836100c602440aa844b0ba6057408c808f021205541068213144e1ae2031c06311c2112c0aa8063021202d403e87f3117d02d60318755016a128c48c40b585fe02460aa844b0ba60064175834b1045023e29286b880c70c1427d809105a6024404780b5068a018c27d855d0c4a16ec1518a5e816b0c14411809180c60bfa03ec5b904c9018e0aa801900c601f440980910fa6023e388882b06260adc1c0884480fb057403e82db0d7101f60828063012205543e98821011e16e453a877b0c39018e031810500c60244084815500fa1fa411481350fd901f6031810902aa01f42dc8229062625ac05a81350966237a047c10902aa0c4c2dc896b045204d4351407d8d2e0b2c084815502ba268421086b9063e1abc53a807d12e5018e031809102aa023c3f487dd026e1fb407c85e703d103e6084815501f2061209bc09100c6023c36c87e881f3153c27d81550bb61a1436c80f90fd9023e2a784fb021205540478137063617242ae864114de075c17a81ac826f04dc34c85e702a904de2f584a70d55023e03181550ba6175404786ad0db21a5a047c1550baa018c04781550baa174c35a86d911be129446d408f94ea1ae406988e30fe62302031c0910212055411480630fda08cc2e988df093e2372031c15d0a9e164c0aa8711063e0cac19489870696060c15b8063058a15ac0c7850080c71304031818d026e140c123843d011d04de15b818f02a902462c98155026e153c04881bf04a2060c2e882b702ba0c7c0c78244837f024409b81bf02ba055433f820f030621ac16182450e22229c1568225063e264a0dfc0910a9e164c509815d04aa128445d40918122153c09b859302aa204c4108a131b92208a048c10902aa08a4411813704c60554409834b098202420c7c22504e504de0ae85930456153c2cc85030ad608d4168410982120d3409b82ab0b86055429f8543031e06fc38c8a730121042609b81090a8206fc3bb85ba82130aac1a682b7026e171c2e18155108a15141c0810910710d3609b8845026e204c18289df10450aae09b83051046208442280a1016904de2e385bf026e1ae429f85c30bc60bfc3c2815d02aa04dc2e1820f0d7e1d340c1410985ea042209bc2ab026e14940ae42ab8a860aac1a686c105fd0d363fe815c8557138c2a182ff05561a92182c01902a90a2e4e98c8482ab24040aa41e985161fea034c3230609011e03485d7004a011c1b781e886731c9c7748742866313fc69b422d845a2dd2095c21f02550cbe6c0849b18710c961cf842c8633) (ReplayFast.packedGroup 6 0x1a2043c0690032021c2ce81810b66170c2e280b90cfa029c45a8019032f0a8c67740a7814e087a05cc01900d2021c2ce85b303023514586818f032234bc69b8029001a231432581a301ae05ec1278125032e001c4d640879a8a02e404381a51619021e04380ed19dd021e05c83d1010d02e669b8d4503222c341c98d471a5e02e467741a5831e37746974021803201a42968021047e093c4d883ad04de13c435e815a826f006403483130b72363423a847b0b0211b423788a3075e014c02c8007034a054c09b838d11a209820dfc03303730afc12c8712826b3774286412b82560c2a050c15f00d2273c2e98135023221042c380a10b7504d600c806900aa044409a85e7102906c623d81af829601e20ccc3b300d106162c98595022105f625b84b10ebd006600c806882df126422e415d889e2b5a0a4cd6f093630b209ecbf108fe3532036c06d08fe1bf2098c111020b108444840bd95862c2405e80f389020442069c0d301e62c5c0c78d5c81e70e4c0318b1c81a7355c58a81911aa102fe5828d290322063c6918ddd1a4102ee0a5847700d2006437280f313ca019205ac7990bb21e2a054c06901aa1172048c14d01cd023e03485af0b3a039a03cc19900d300340478069012216ea034c079016a04c400680a900d2052425087f3017502d605a80a98152052205ac13d02ba02fc069815d00d204140068a83096e02d2098c13102dd05ce0e8805282df057c02a410582be041209bc58110d2195c6de412b88da0bbc1ea875282532c3c69880631a7104262368472802700642de859d0b6616e42bc852708e611d40a680130c960a7c46240138aee1674060840f00263804768852081f31b240fc872e808f011c22e40d9896e0442067cb83184a06245d940c99a6e064458640ad934e29ec0c8816e813707840fe8034812312840d7408f8b1203e2034c08f00d2026a047c02700d302fc0af806902ba024418f800d030a023c0674091819200340b9838b06b60084056846b017e036415b87130492024409580ce81b30e2c1ad800d015a11ac05f854b00aa25a408440ad80d2057418a80ad060e0ab415b858d017e161c26a856c815b01a40ae8249045e02fa048c2590a8602b42c5809108650326127858107160d6c0108315061a096409480ab05dd01a60068131017e29d418a81370a9604f42a08069080214dc6c8856b04920b0c1068f1c80d303244ef806901b104de00680bf14ea0bb409b817d035f12dc0674131801a0d6c09841a3834634f20d6c83515b5068e24d8c2483430d740a9419f87461c3203fc3d700fd01ee1eb807a82430f5c090403b87ae00ea086c3d70219018e1ed806283230f74031418f87be018a0c6c48500c50616250856480ef0a1c03b40fb81f608fa0c1c355062d05d6189874882e315ec1ab414991ae16ea07cc4b701f104f60af80f88257128429e40a9827a02840118063015e057405f80a9083204ac25e81490c760e4425b89f30972101a0b7cc6f0c1e2dda0b6c88b0ba105ae02a83270f2901c60388bff08fe35f20b4ccf909363072073c0e700c505861fc8088817f003425b80be82bf12dc006415d9202203a0a4c90103d904f648084a8826f2404166413192022512095c9010ed50486480848c821b240424a410b92021242084c901112d041648088ca81f3240442340d992022232067c9011251032648088e8817f24044a740bb9202230a05ac901100102a6480876080fb153c03e40a78cfa192411c40898112018a052c4b100190286251800c81230e6c048409f8a761cfa04dc1e5136222ac10481b081230ea42c840778a820c4c15b821904b225e41b587ac80d329f415b85b9030901961de83f700c5015602a88ef104a04dc3d0405580f223944128589119e0032011c023001f27d40074023873e26c4011402d867a0c640b384ad10c5008e00780d50045003e1c5802d08ae003c153833d05f2042c693402d93ce0e7c1c5832d012211cc09886c308de0152011c00d055e0c442c384a30b75003e1cf84730ae60cb409389d5136202bc007821f005a116422880651302155404f874d00ee0bc419a80231c0a04f40868337054a08b4346869b0d3e1ff434e402d873e26c4057800f043e11cc2c0857d0af215cc1968127005a01a411b82f30dc60c9404f8df30cca195c03b898d1c0901a64ea811f07aa0154341402d801e0e7c4d880af005a170c3a680770a560bc4480812a805b27541cf89b105ce1552007c39f136202bc23989d5065a150c016800f08561dd450a814d027e035c086832d073e0f144ea84730b02190c14a833e801f00b4480839f13aa150c2aa80a914221b444d8832d023e11cc2c0864302fe02bc093845108ae107c42d80190e9a058c2e281db001e046c3d6400f85ea00342c0857d145209cc04b855d0a66003c24d8c1a805b24041cf89d50a861554054809b14221b4419684730b02190c4d8857d0af215cc08b82370dc628a4215845108ae01a41b4876b067200b40c881d480d30bc419b82e4808f1104222840a801b011c05d8a03008e006400688eb096623d2006c069001a273a034c047140602ea006c00d00d202844d082510ef10286023800d00d202ec17f80a10ba6268428340a1940626841278d97058d01a6034800d026e011c2f3850680d3003409b8796801b02ec09280471362)) (q (ReplayFast.packedGroup 6 0x53403280c1024a11cc3258581001a00dc06b82290cae34640a4818f02b9017e08c8134803f2b340c78c04802f0004004804501fa0354022803b029a0304093811f01222ce46c18191031e35ec6b9837b118a17e423880d102e21612000c009008a05340008009002e017c56640178002005c0048199166e0904570847f09861eca00bc0010012007c11e8017048207a200bc05f159a090400b8ae080bf05040224017966e2bb40228017001a036423f84c3045600ec448401795da03040338045010606ec02f85c30b8a005c573410984be207408442418296011211ec009029a011200fc045001205340008b390106007c11f40198032096a0b5c01902d501a600c8f1c8027004c034409f8032027a016c019005908e600c887082b7056c034423580320bda0b1c16300d1046608c8068842b006410a42318032092a03ac01900e908be00c88b0800f01a400c8006845b006413e4229803226d2112c0190f21086e00c8ee482eb00640ba4181830201a210cc8a900d1085e00c854c820700640814213803225da107c01910c5059e00c816684130064436420780322172030c06100d107fe00c823083fb0df403441f980321f9a0fbc0190fb507d600c87d883df006427e41ed803212ea0f4c4d100d1079e00c88b683cb006414241e1803226ca0ecc9c900d1075e00c89dc83ab268c03441d388aa01a20e7c97f00d1071e4b58068838b00643a041c3940601a20ddc66500d106966df8068832f36b4034418580320c72099c5b700d103fe2d7806881fb16b403440fb8ba601a206ec5ab00d103562d48068819f167c03440b98b3a01a2059c0190e95028e00c833c813b00640f7409b80320cea049c0190681021e29180688107149c034407b80320a8a039c52900d100f62da8068807316cc034401780d2088c3b2853b03fe0ff42e485a9002d000600c8069007a00e40008073001201141fe83fb00ba0dec03d85c30b8a16a4151802301aa049408f8471147e026a03dc069003226d46d740578032028a01ec0391a3500ee17a8068807301a4004804500760bd403485270a5201142d685ab0002052c0418c4501c200f451f8038807b006465082a3000200f413e82790b9100f600c8ca10546098c07089b51dca000402b803d00f617b431f80931932021c0fa86a705f623642b082971999024e138826d0b91021e65c858104c6326438981f50cee044c60b408380d2149c11f4057847e319201dc03b00ae01a412185270a52007c42a8637103501f600c82a3043e31ca02bc03b04860b2201dc0690a4e14a401d82c90f1a0d4c3c5403b807617942f780568077006403481f3007a14a401d82170f4a098c1518281069634640e584c509a21c8201dc069008a008c2d688ed09920b1a01cc069008a050429385ab000211cc11e83e318ca332c6628bd7007a120403f401f80d20bd40224009978e01a44e1801f004611d42b9857d0b0211ec1d285270072002402282f51752024c059823f06de15fa01cc07d1736007c23d83f11572037401c83e317822f14022814500f62e3c2f984810ca600ea03ec01f08f60fc455c80dd00722f1403d85f30ca6130c086401f808a2f1c5e2801f00fa2f040c88ab9117219f404e8147173600240658b8f090211d411d846f02f62e5426183a080fb006400f88c5136a2ea200fcba900322ef45e38bc5031e2ae41c98bc10c06007c4da8db880cf035403440558032015202fc0450486053459c405b80320a640f3404b81421c12022c069010e351c293808300ce3204022805b00d2021c6a385290a4e012c03e8d48809701a40438d470a4e1572022c069010e351c2948045014e04cc0348087008a029c6a3852714d2008c12084e50b760e3c4d88252808b01a40438d451a8e149c022838d17d6017c025883d0ae6033c24080b91a6d033e00c818500aa1c5c088404b9a8a01141c68beb009634dc24087870f6612fc17f404b80d2021c022838d1a8e35145f5805f009616cc2b980b987c611ca02fc47f0f29012e03480190b8a170c6a280871a8e14a4293806719020114025805f059e07141a0406780d2021c16c806680ff01ec201803a80cf01a400c80871a8a351c294876500ce11f469b825f136a33ba033c11119de01a400c80871a8e14a43b284bb0a2226d46a4801104be0cc2022c0451a8d012e00c875706921c82022c019032e01a4022808705b2012c66d83010022019c03f80838aba352203fc069010e0b6400a40678032074c27e8cee8097012c03480451902021c29482d90aba352403e805b84262222025c0690492098c022808705b2012c008805b0b66170c2e2805f80321eb202dc0690032021c16c8a6b0ae615d42cf80fb061a1e44693404b810e011464081f51a8a309403380b90bda015c58683f107d6017c6978d3700960dc40414057807a01fa022c069010e14a429d87650cf6087c02b81b7006a07c40fd8cdb008a016a05cc63f0bbe19dc0fb85970cd5011603480870a5214ec33d876500ae00d40fc801100ce07c410f8d45184a0fc41f58d2f1a6e0dc402f804501070b7c32c83be808b01145c1827b19dd017e07f80fd17d604fc5d9405b8032098c0438c25161a33bc772827b067e2e0c69380dd007219dc4ca807a80af021c6a28c250106017c02b805b161a34bc5c180cf176603740dd40a78e46) (ReplayFast.packedGroup 6 0x9402780fb034a14b42a0805f0999009604d8649150e00e4099857101b614b200bc04300de011405b852d01f600e42b9801714ae01d200bc043008a293403880b7039203ec037852d004a1184278826f00161fac14883130146005a037c1a5016d010e03b80c48017002c0218a2500de031c05c81810072046c39740c7808608fa057c015018d010e005804300df086c11484e68087002c02180cf007217142e1803d014e02bc07c4043819e00f405383010086020c027400b8016033c0538039007a02242e185c5042e032c18080830a1e013c10d822903de01bc06440cb842e0a3410d822900de0112005c23f017200e42e185c50015031e1128d2a80e301c4094409b8452026a062c0b9032e020c01c80fb009d03061c98191008a33a46ec8af4815f01cc02740ad802233d427f8cea811b33ac0278099011211f40888045011a1ec204cc083032d013e05680af01820264022804f03b6007436840c1950a02fe06380050da102be05780b7808a0224526845d00e20e9c2968d3b03222c42057c0b90072170c0578047008902be0448ceb03222bd2056c45d0089026e07686490cfa08ba044ccf100ef040c022407180e22c240c78d2c80e30e4c0c88b0680cb02fc02a4063814607841098489030605d44258234804f028c013405f81d603ec0d280391172077c12e405d802a05b202acb1b1ab606446b2402b9aca356c1c98d54800b00140064027863201c40b34005804e045c00280ef0001009e002802901de038c23a80cb0476195c0c381e902f9007e02a805d00be2c02002c01f006600ac00e8027037200a4002815b02a2170c2664005803a00ac0028027003e00cc0dc8089005201e4057809a800b00142968062807f00cc015801d0372056c0a8803f0a89009e03180050a5a007c0f08077003a00ac017827f003e033401980cb03aa003450a8065004e195c057803b08ba068a04dc45d016d02260028063003e00ac00e852d00f601dc0f081be80c7001403180e708ba019607d8a4a80c70c8400280330112007c01488a301ce00fc07a80e90846018c2e281d102c600cc00e802b057e032c01781d704120ad40bd4063800a00cc04488a301ce107406580cd005200fc00680f5003e0f3c01781e302f606b419781911a19007e002801f019a158407380f503ca00cc1e780cb005e058c09d823f063208e4686401f805201e400f80050a5a0e9c066853f00660f3c0328a1502dd017e0318d0a803f007c006802f019a00cc00283cf08ba01940658dd3082200ec0d1403f88b607a200fc0cb019a00cc00283cf005200bc025803f0276054c01b8117003d00fe01f804b08ba00bc01980cd0196026c43e8029027605640a980fd14ee181c0928184809700a403c403f8a5a001600282030181001602580050a8600fc043821f009600142a1805f1c0a00fc0f380c5010e00ac017801d0b4e00a4179820b0a1e02b407b842900c902b60748867015a07d4069405f809603142e3802b005e00742d380cd00660afc183820100bd001601f8087006600741d780b90096170c01c800500ca06c422e40c583ca02e40258033003a16fc015802f0b4e033415f85831b720784066855f09d1012e0258237018300cc066802b005e00742d3805f818a074a025c0cd006636e402580290196017c23881a080bf032c03280f501d2017c0e883130136034c00680bf896e059a02fc06501d203d4025803f010e0784069805f044a07e40fa8211015a087c0b2882f03220e4c57240ad944a38d4056405f83c200ac017801d0b4e032c01980c5039e28941878a530cad01761c9818f15f5015657c8d0103223412025c02b005e00742d380b9019a00cc0f0887d040a157c0e9403f817200ac017801d0b4e03340198db9056500a60e5800d096e0d2c02a4017844a02fa004c471000d00160668a9080030114004814b03d200240228001029a030400b808f01ba007c4e780d900ba001401f84ef08e200a405a809f0fc21612002c00901b2017400f80450002053400b808f01ba001401d80c100be021c2388029009602d404f82330b0a0b04051820f040a32e458d8243191102d6390807c80bf00040228009029a03644e78017011e0374060805f0a5900de051820f049a04c200fc01f00020114004814d002e023c01b804501ba00240a5814d018211c402580b5098630fa05ac00908e200040c68055024a011406e8005029600ec0a680c10d6602d457081cd0e62176438e40b58486130c622401f808a0004004814d002e023c06e80050076030459b801f1ae211c40258c9304861acc665404b89e228fa00fc001008a00240a68017011e0e3c01b4005808a0004004814d002e023c06e804b0182001400f805f89da1f843d7400580020114004814d0296005c0478141000a00240258045007602d41c782d680970494025403f80020114004814d0b86023c09a826f00c9007e00080450012053400b81410296023c02f8005808a0534032852d09f61424287801f164631546ba8bfb198206ac070829b0aa60b5400282e2803f01140a6801f007e2b845768b3b03560a6c2a9854b023e0b5406f8aff155201ec02182630ce22bca08fc1f103e6088c573403f831e00fc62d8ccb1b0a06ac070829b0aa60b8a02fc045029a017c03240d980020114004814d002e023c01bc04501ba))) (q (q (ReplayFast.packedGroup 6 0xe3c080843b04ee1b140cd802114aa0a7201cc3990046005c23a8573074a0e8c20a838f009e00e42e180ff07c6014402b405980b22bda02bc02b000e08fc23a85730056001c02180a30b86171c004809f006e11bc2c0857d0af200342bf822d0506221c0bf805702ba33ec1268059843a204403f40518b8e00ac4c280930bf5013e026801708ea0024021802b0b02003400383ed07c2076403085c5001e082401640398732008c00b800d08ea15cc00483a50746027c0218037005616042be8579071e001c028804f00721714189831b01fe028c21d83e3043a204402b8d65049a01fa02bc1f709ca07e201cc415013e071c2e48289051a018c072828f00420834080803880a308fc114857f06f209e401085c8809f0e64011800d074a105401b804f02020572027c3990046005c23a857300120e9423783a3013e00d4026841503e2010c01b802b03a21714189831b01fe028c50383e3009e014402b8b01014612040b38af680af2afc5628abd15420ee43588aac80a32ad4552818915a5013e05181ff16350136003855c80170244005404990ea002a022c1410015010e0a2800a807705340054037829e002a010c0fd0015007e06a800a802f052c00540078016052c01b8083010e001c00988a30b4611d401086a88027002c0a5847a800f002c01d800b006e004c00f8083010e03f40a58009003611d423d82e11b1a027c00382b1071e0a0c13a87290a1e028c00b822500b607740fc401f801600dc04180fd0026010c004801f14fe08c2021c0370106117400fc00b0296070c23d8461003d01063f8886f0df100f60e08092806f00ac05c80ff0012003c0058037029611ec23a86a1000e008c21d4037838a02e407f80090056003c005814b001202e407f85c50b86085c0a28037032a02ac08a826a807300e424f8cfd009207e201cc20f02d100de05c80ff0b8a00242e1821700560a3451284df04d500ae01d800a80430164003401f800e11d2004c00b00f600ac01c800908f6053400f4009809600340058009033e0064277803b007207f401580a5007a00840518037028e019201ec9cf0b12006437780090c0210142dd4009801600ac00c80fd014a00ec296803d025a1c840e1848b0142176408b8475099a07ac1508008807b0064377800b007200ac03d8c7518de064403e887515c500e6005802b0032029401d807b026a1424043821f007228d446281990e42084c63c85cf18d500e60058019005604d4043803b0c96085407e80dd014a11cc23d8581022e052c26789cf0e420b22015c019005600c6045800a8057002c033821f0032020c01180dd014a01ec0158721143231d4571810d0ca617cc01883ed136202ec63681a9187500c6052802b00ce02d2015c00b003203f4264800b003203f41f6896d08f5009600583e50e7500660058019035e018200cc0a500f6006419080a91a35006610f87210031006e01180be80230c4c0eb400f8b8a170c5128e3500d1002e022800b001e03ec0d2803907da275a007c00b001e01141f380770119003e03b8cf28017002c03d800f018233c2007c00b008a01ec0218a4d19d5002e007800b0452029c046800b088a0112005c00f0036029c022800b0046121a005c00f019e00f400d804507ce33ac007800b0022022400d8099004a11f408884ff19e90096007801b0132158a00dc0a700ee013a00bc055150a00aa007c00b002e003c012838d0082006c06b82290276043c38f8031044a339a018c7eb19e601cc33d401b80820094007800b0086015c028821b03da04ec018825f003602bc008875b025e07da00dc043004a005c028821b027600c412f801b005e07b4005822100e60132028c0570082003c00b800b0086017c028825f0ac2017202fc55d015d017667380ad03ed015e0208025071a005c18989cd06120af40954041804a0e34007821303c20b7405180970619009600780170086002c012831f0426158402b805d19e2014412f80ad0d6e0442012c02500861572012c043004a0104084405199e61fac039876480830094007801701a2033406b844507920104028863502ae064c08e8123036e086400b804308920f8c3f2817900bd01062228198804b002c008804300de00940204051813a18d2020c5cf19e900960058043002e01b4008806f001e086c114804106b21c4c2ba8089017a014401e824300e60a2c13d802480a3005409e816a8083086c0788634804b08a410d83590e2616042ba82bd0072062c117400f802e010c0058025043608a40f680ed01260d64007804100a201b43898575057a00e401e822f00e61a2a028c025002e08a4021881d07d60142036c01100de059c03681f680df2f943708d2301e634a2020c00f004a03b4114821b06b2024c02181ed00160044131813f071a050c09d819d0bd200c40bb81ff04be335c6258d2b0dc22eb45bf80c30166037c02089df0101013633c815f0221003e00b8023002e0094076804d0452003c2438044801f070c00780b0804b005c01283f30089009601280170266170c2e2829101c6013401182190161009600b8023004a04cc2e285e1002e021403781fb025501be09985c50b860864380405193ae00f2012c051002e01cc1f88221004a170c2e281d101c6008c4d880b080bf1a3c05182071a4d009600b83f113ae00e200bc043002e) (ReplayFast.packedGroup 5 0x1423983990016000407f80cf08ea1b1c00180070013034406b8213051e28f4000800b01fe033c06b85750012000a003c0070016000407f8575019e008c00181b3001300440044007800a11cc1cc800b000203fc06784750d8e008c03380290006025408380350366118c0bd81e1007d0016000800b03b1000600080310076001415d847a8003003401580030002002404f812b003a00bc01982bd037e09640db8a8b11a205ec09289b1002a054a000c00d0a5a001c03c800d005614b4004809f0006002c09b811705c21174000400d800616e400581550011001601d805308f60014542400380560294001820f00f2004c001820f001a005c030400d802e000c0068007026a08e423d803700120894296823f036a13c403a8164801b000c0cc820e8007028c0af80030036001c4328135001a001c007400d802e003423d8475081e00840128037003d00966b1849b185100860de8112803f042c3368e51003e06445f987ff176d007e56287ff1561006e03c815f1122273c005802d0261000e0af800b03760444001801303d20412001c00b0376028c0af800302620fb423d80170999000e00580ff0ae611d42398045002e0fbc6b38bf9163e314c09080e1035619b403f8e510005003e09a803700a9002e004800b001e004e00a8012801f002c00d8023004203ec00f800f090e07bc1fd400f803e002c2e185c5042e04ac00e802b001e006c011802101f6074453080b108c604e41fd838d072a15740138151063e1a240208130803f002c2e185c5042e04ac019801d004600ac06680d7042608a40dc81d1068604e4058401b8016008c01585c50042170c00f810901a2033406b8213045211141e486d5001204ac012802f03a206e400d82271ba6005409c401f8b8a170c00f82170011007e004800b079600ac010801f09be003c2af85188037002c01185c50042170c4d8847b07fa040c0d381d0801700ac2e28021003e170c00482170016137c01c800f0b9625ea005c01b0b86171400482170042039c005809b0cfa05ca01cc5c30b8a00ac00482170042007c26f800f0a39006e2e185c50056002410b802101f60124081845d008e1b444ea801b001e07442328425088e146c0b0402d800e046426680a514da1afa00ac00707460e641d28023002e11d42bc846f005600dc0218009013e00d40268039049207ec12c8201038a00f40168051009e005452a882f07c601ac0b38058802b089400a8cfe80a304440fb8051002a1f2429c87cc80a333f41f1806a805b005c23a8009074a11bc1cc83a3013e00d401c804d005609641008043001a001c1f683e100c200b2027c1c5006e)) (q (ReplayFast.packedGroup 1 0x2e407f400380960014001803b08e9000e00380010006002c00c808f05c21172003c0050002000c00580ff08e61b1c23a80cf0732001c0048378800f) (ReplayFast.packedGroup 0 0x580010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28002 : (runProg 6 (evenMask 217) (s28002,get4 s28002 0) p28002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h87 h90 h106 h107 h108 h109 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u184 := (R (R u56 (R (R (R (R Z2904 u24 24) u40 40) u52 52) u54 54) 56) u64 64)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s28002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5283 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z6304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z7278 u40 40),Z1879,Z1879⟩,Z3378⟩,⟨⟨(R Z166 u12 12),(R Z5445 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1118,(R Z6612 u40 40),Z1118,Z1118⟩,⟨Z2198,(R (R Z7526 u28 28) u40 40),Z2198,Z2198⟩,Z3868⟩,⟨⟨(R u1 Z404 1),(R Z5648 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z6835 u24 24) u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7705 u24 24),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4702⟩,⟨⟨(R Z651 u109 109),Z5996,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1695 65),(R Z6995 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2963 121),(R (R Z7838 u52 52) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5328 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6376,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z7347 u24 24),Z1957,Z1957⟩,Z3441⟩,⟨⟨Z269,(R Z5486 u109 109),Z269,Z269⟩,⟨(R (R Z1229 u84 84) u87 87),Z6714,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u62 Z2356 62),(R (R Z7583 u24 24) u40 40),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u106 Z473 106),(R Z5698 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1554,Z6856,Z1554,Z1554⟩,⟨Z2665,(R Z7733 u28 28),Z2665,Z2665⟩,(R Z4945 u90 90)⟩,⟨⟨(R Z702 u110 110),Z6068,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1750,Z7101,Z1750,Z1750⟩,(R u121 Z3059 121),(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5384 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u87 87),Z6468,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z7413 u28 28),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,Z3519⟩,⟨⟨(R u7 Z309 7),(R Z5528 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1282 u90 90),(R Z6753 u24 24),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u47 Z2458 47),(R Z7607 u40 40),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z4350⟩,⟨⟨(R u76 Z575 76),(R Z5797 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6885,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u126 Z2816 126),(R (R Z7757 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4975 u117 117)⟩,⟨⟨(R u71 Z739 71),Z6148,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R Z7153 u40 40),Z1787,Z1787⟩,(R u126 Z3199 126),(R (R Z5170 u84 84) u109 109)⟩⟩,⟨⟨⟨Z88,(R Z5423 u109 109),Z88,Z88⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z6532 u24 24),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z2079 u120 120),(R Z7491 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3651⟩,⟨⟨(R u7 Z339 7),Z5593,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z6788 u40 40),Z1384,Z1384⟩,⟨(R u121 Z2548 121),Z7667,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨Z605,(R Z5853 u117 117),Z605,Z605⟩,⟨Z1652,Z6919,Z1652,Z1652⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7782 u40 40),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z5027 u107 107)⟩,⟨⟨(R u76 Z795 76),Z6236,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1845,(R (R Z7244 u24 24) u108 108),Z1845,Z1845⟩,Z3321,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5292,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z6320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z7292 u52 52),Z1894,Z1894⟩,Z3386⟩,⟨⟨Z194,Z5457,Z194,Z194⟩,⟨Z1124,(R Z6640 u108 108),Z1124,Z1124⟩,⟨Z2250,(R Z7534 u40 40),Z2250,Z2250⟩,(R Z4092 u109 109)⟩,⟨⟨(R u65 Z421 65),(R (R Z5672 u107 107) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,(R Z6841 u28 28),Z1496,Z1496⟩,⟨Z2645,(R (R Z7713 u24 24) u40 40),Z2645,Z2645⟩,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z657,(R Z6012 u40 40),Z657,Z657⟩,⟨(R u65 Z1703 65),Z7016,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5345 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z6408 u24 24),Z922,Z922⟩,⟨Z1969,(R Z7366 u108 108),Z1969,Z1969⟩,Z3447⟩,⟨⟨Z289,Z5510,Z289,Z289⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z6726 u40 40),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2368 62),(R Z7589 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u106 Z484 106),(R Z5723 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u63 Z1562 63),(R Z6864 u40 40),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2706,(R (R Z7737 u28 28) u108 108),Z2706,Z2706⟩,Z4952⟩,⟨⟨(R u7 Z707 7),(R Z6084 u40 40),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1756 106),(R (R Z7123 u24 24) u40 40),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z3104,(R (R Z5129 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5390 u90 90) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6492,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z7438 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3609⟩,⟨⟨(R u71 Z319 71),(R (R Z5555 u107 107) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u154 154),Z6757,(R (R (R Z1314 u28 28) u30 30) u154 154),(R (R (R Z1314 u28 28) u30 30) u154 154)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u111 111),(R Z7619 u108 108),(R (R (R Z2501 u108 108) u110 110) u111 111),(R (R (R Z2501 u108 108) u110 110) u111 111)⟩,Z4398⟩,⟨⟨(R u76 Z583 76),(R Z5805 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6889,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u56 Z2826 56),(R (R Z7762 u28 28) u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4984⟩,⟨⟨(R Z754 u111 111),Z6176,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1792,Z7182,Z1792,Z1792⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5427 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R Z6549 u28 28) u40 40),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,⟨Z2083,(R (R Z7512 u24 24) u28 28),Z2083,Z2083⟩,Z3666⟩,⟨⟨(R u71 Z364 71),Z5606,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R Z6808 u28 28),Z1390,Z1390⟩,⟨(R (R Z2585 u54 54) u178 178),(R (R Z7689 u24 24) u28 28),(R (R Z2585 u54 54) u178 178),(R (R Z2585 u54 54) u178 178)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z618,Z5918,Z618,Z618⟩,⟨Z1656,(R Z6936 u28 28),Z1656,Z1656⟩,⟨(R u57 Z2939 57),(R Z7796 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z5034 u109 109)⟩,⟨⟨Z800,(R Z6252 u24 24),Z800,Z800⟩,⟨Z1851,(R Z7251 u28 28),Z1851,Z1851⟩,Z3325,Z5223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5314 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R Z6336 u108 108),Z877,Z877⟩,⟨(R Z1920 u117 117),Z7314,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3415⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5474 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R Z6660 u108 108),Z1128,Z1128⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z7552 u40 40),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z428 65),(R (R Z5676 u107 107) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),(R (R Z6846 u28 28) u52 52),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2651,(R (R Z7718 u24 24) u40 40),Z2651,Z2651⟩,(R Z4921 u90 90)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z6036,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,⟨Z1715,(R Z7058 u28 28),Z1715,Z1715⟩,(R u57 Z3021 57),(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5354 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z6424,Z941,Z941⟩,⟨(R Z1975 u110 110),(R Z7383 u40 40),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3472⟩,⟨⟨Z295,Z5515,Z295,Z295⟩,⟨(R u57 Z1242 57),Z6739,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R (R Z7593 u28 28) u108 108),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z4316⟩,⟨⟨(R Z518 u12 12),Z5733,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1568 63),(R Z6870 u108 108),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7744 u28 28) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4957 u107 107)⟩,⟨⟨(R u7 Z716 7),Z6112,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z7131 u28 28),Z1765,Z1765⟩,(R Z3119 u122 122),(R (R (R Z5157 u84 84) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5398 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R Z6508 u24 24),Z1044,Z1044⟩,⟨Z2057,Z7455,Z2057,Z2057⟩,Z3632⟩,⟨⟨(R u71 Z326 71),(R (R Z5562 u109 109) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6763,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7636 u24 24),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u76 Z593 76),(R Z5817 u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1637,Z6893,Z1637,Z1637⟩,⟨(R u56 Z2832 56),Z7769,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4994 u109 109)⟩,⟨⟨(R Z780 u12 12),(R Z6192 u24 24),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1815 u107 107),(R Z7216 u24 24),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5434 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,Z6572,Z1106,Z1106⟩,⟨(R u106 Z2171 106),(R Z7516 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3732⟩,⟨⟨(R u71 Z368 71),(R Z5620 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u76 Z1426 76),Z6823,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2602,(R (R (R Z7693 u24 24) u28 28) u108 108),Z2602,Z2602⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z625,Z5964,Z625,Z625⟩,⟨(R u1 Z1663 1),Z6965,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2955 121),(R (R Z7808 u40 40) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z5052 u117 117)⟩,⟨⟨Z811,Z6268,Z811,Z811⟩,⟨Z1860,(R Z7256 u28 28),Z1860,Z1860⟩,Z3353,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5320 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z6360 u24 24),Z897,Z897⟩,⟨Z1924,Z7337,Z1924,Z1924⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5481 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6688 u40 40),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u47 Z2299 47),(R Z7573 u40 40),(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R Z4182 u84 84)⟩,⟨⟨(R Z461 u12 12),(R Z5682 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1542 126),Z6850,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2661,(R (R (R Z7723 u24 24) u40 40) u108 108),Z2661,Z2661⟩,(R Z4940 u90 90)⟩,⟨⟨Z689,Z6052,Z689,Z689⟩,⟨(R u106 Z1740 106),Z7076,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z3033 57),(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5358 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z6452 u24 24),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R Z7393 u52 52) u108 108),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,Z3501⟩,⟨⟨(R u7 Z302 7),Z5521,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),(R Z6743 u40 40),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z7600 u40 40),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,(R Z4334 u107 107)⟩,⟨⟨Z531,(R (R Z5791 u107 107) u109 109),Z531,Z531⟩,⟨Z1591,(R (R Z6876 u40 40) u52 52),Z1591,Z1591⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7750 u28 28) u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4966⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z6128 u24 24),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1771,Z7139,Z1771,Z1771⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5165 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5413 u90 90) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R (R Z6516 u24 24) u40 40),Z1054,Z1054⟩,⟨Z2069,(R Z7474 u40 40),Z2069,Z2069⟩,Z3644⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5582 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1375,(R Z6775 u108 108),Z1375,Z1375⟩,⟨(R u121 Z2535 121),(R Z7646 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4498 u117 117)⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5826 u109 109),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1643,(R Z6897 u108 108),Z1643,Z1643⟩,⟨(R u63 Z2840 63),Z7776,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z5005⟩,⟨⟨Z788,Z6208,Z788,Z788⟩,⟨Z1820,Z7232,Z1820,Z1820⟩,Z3317,Z5208⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5438,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1113,(R Z6584 u40 40),Z1113,Z1113⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7521 u24 24),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3757⟩,⟨⟨Z387,(R Z5627 u109 109),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6831 u24 24),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2612 u122 122),(R Z7699 u24 24),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z4650⟩,⟨⟨Z646,Z5980,Z646,Z646⟩,⟨(R u1 Z1678 1),(R Z6986 u24 24),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2959 121),(R (R Z7823 u40 40) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z6288 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u108 108),(R Z7263 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3372,(R Z5250 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5285 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z6308 u24 24),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z7282,Z1885,Z1885⟩,Z3382⟩,⟨⟨(R u76 Z182 76),(R Z5446 u109 109),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1119,Z6628,Z1119,Z1119⟩,⟨(R u47 Z2207 47),(R (R Z7529 u28 28) u52 52),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z405 1),(R Z5654 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z6837 u24 24) u52 52),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2638 u52 52) u179 179),(R Z7706 u24 24),(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩,(R Z4904 u84 84)⟩,⟨⟨Z652,Z6000,Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z6996 u28 28) u40 40),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z7844 u40 40) u52 52) u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5340 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z6380,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1962,(R Z7356 u28 28),Z1962,Z1962⟩,Z3443⟩,⟨⟨Z270,(R Z5499 u117 117),Z270,Z270⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z6720 u24 24),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2358 62),(R (R Z7584 u24 24) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u76 Z477 76),(R (R Z5717 u107 107) u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u63 Z1557 63),(R Z6858 u40 40),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2694,(R Z7734 u28 28),Z2694,Z2694⟩,(R Z4946 u90 90)⟩,⟨⟨(R Z703 u110 110),Z6072,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1752 106),Z7112,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z3071,(R (R Z5119 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5385 u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,Z6472,Z973,Z973⟩,⟨(R u71 Z2007 71),Z7417,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3521⟩,⟨⟨(R u7 Z312 7),Z5540,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u154 154),(R Z6754 u28 28),(R (R (R Z1310 u28 28) u30 30) u154 154),(R (R (R Z1310 u28 28) u30 30) u154 154)⟩,⟨(R u47 Z2461 47),Z7612,(R u47 Z2461 47),(R u47 Z2461 47)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u76 Z577 76),(R (R Z5798 u107 107) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6886,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u126 Z2818 126),(R Z7758 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4977⟩,⟨⟨(R u71 Z742 71),(R Z6152 u40 40),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z7158 u40 40),Z1788,Z1788⟩,(R u126 Z3201 126),(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5424,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z6536 u28 28),Z1076,Z1076⟩,⟨(R Z2080 u120 120),Z7495,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3661⟩,⟨⟨(R u71 Z361 71),(R Z5594 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z6795 u24 24),Z1385,Z1385⟩,⟨Z2560,(R Z7673 u40 40),Z2560,Z2560⟩,(R Z4594 u107 107)⟩,⟨⟨Z606,(R Z5864 u117 117),Z606,Z606⟩,⟨Z1653,(R Z6922 u28 28),Z1653,Z1653⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7783 u108 108),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z5029 u109 109)⟩,⟨⟨(R u76 Z796 76),Z6240,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1847,(R Z7247 u24 24),Z1847,Z1847⟩,Z3322,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5301,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z6324,Z859,Z859⟩,⟨Z1895,(R Z7297 u28 28),Z1895,Z1895⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5459,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z6648 u52 52),Z1125,Z1125⟩,⟨Z2259,Z7540,Z2259,Z2259⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z422 65),(R Z5673 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,(R Z6842 u28 28),Z1497,Z1497⟩,⟨Z2646,(R (R Z7714 u24 24) u108 108),Z2646,Z2646⟩,(R Z4914 u84 84)⟩,⟨⟨Z663,(R Z6016 u108 108),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z7022 u40 40),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3018,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5346 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z6412 u28 28),Z926,Z926⟩,⟨(R Z1971 u110 110),Z7371,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3469⟩,⟨⟨Z290,(R Z5512 u107 107),Z290,Z290⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6727 u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2370 u42 42),(R Z7590 u28 28),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R Z4290 u90 90)⟩,⟨⟨Z493,(R Z5725 u109 109),Z493,Z493⟩,⟨(R u63 Z1563 63),(R Z6865 u108 108),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7740 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4953⟩,⟨⟨(R u7 Z710 7),Z6100,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R (R Z7124 u24 24) u108 108),Z1757,Z1757⟩,Z3106,(R (R Z5130 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R (R Z6496 u24 24) u28 28),Z1027,Z1027⟩,⟨(R u71 Z2019 71),(R Z7444 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3610⟩,⟨⟨(R u71 Z320 71),(R Z5557 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z6758,Z1341,Z1341⟩,⟨(R (R (R Z2502 u108 108) u110 110) u111 111),(R (R Z7623 u40 40) u108 108),(R (R (R Z2502 u108 108) u110 110) u111 111),(R (R (R Z2502 u108 108) u110 110) u111 111)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u76 Z584 76),(R (R Z5807 u107 107) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z6890 u24 24),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4986⟩,⟨⟨Z758,Z6180,Z758,Z758⟩,⟨Z1797,Z7196,Z1797,Z1797⟩,(R u63 (R u47 Z3228 47) 63),(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5429,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z6552 u28 28) u40 40),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z7513 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3668⟩,⟨⟨(R u71 Z365 71),(R (R Z5617 u107 107) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,Z6812,Z1391,Z1391⟩,⟨(R (R (R Z2586 u52 52) u54 54) u178 178),(R (R Z7690 u24 24) u28 28),(R (R (R Z2586 u52 52) u54 54) u178 178),(R (R (R Z2586 u52 52) u54 54) u178 178)⟩,(R Z4614 u107 107)⟩,⟨⟨Z620,(R Z5934 u40 40),Z620,Z620⟩,⟨Z1657,Z6940,Z1657,Z1657⟩,⟨(R u57 Z2946 57),(R Z7798 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z5040⟩,⟨⟨(R u76 Z802 76),(R Z6256 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1854,(R (R Z7252 u28 28) u40 40),Z1854,Z1854⟩,Z3326,(R Z5231 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5315 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,Z6348,Z879,Z879⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7322 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3417⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5476 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z6672,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z7557 u40 40) u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z5678 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R Z6847 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2656,(R (R Z7719 u24 24) u108 108),Z2656,Z2656⟩,Z4925⟩,⟨⟨Z679,Z6040,Z679,Z679⟩,⟨(R Z1734 u42 42),Z7062,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u63 (R u57 Z3029 57) 63),(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5355 u90 90) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z6428,Z942,Z942⟩,⟨(R Z1976 u110 110),(R Z7384 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3489⟩,⟨⟨Z296,Z5516,Z296,Z296⟩,⟨(R u57 Z1245 57),Z6740,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R (R Z7595 u28 28) u52 52),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z4319⟩,⟨⟨Z519,Z5736,Z519,Z519⟩,⟨Z1574,(R Z6872 u52 52),Z1574,Z1574⟩,⟨Z2735,(R (R Z7746 u28 28) u52 52),Z2735,Z2735⟩,(R Z4958 u109 109)⟩,⟨⟨(R u7 Z719 7),Z6116,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1766,(R (R Z7132 u28 28) u40 40),Z1766,Z1766⟩,(R (R Z3120 u108 108) u122 122),(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5401 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z6509 u24 24),Z1046,Z1046⟩,⟨Z2058,(R Z7459 u52 52),Z2058,Z2058⟩,Z3633⟩,⟨⟨(R u71 Z327 71),(R Z5564 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z6772,Z1369,Z1369⟩,⟨(R u57 Z2509 57),(R Z7637 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4486⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5818 u109 109),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1638,Z6894,Z1638,Z1638⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7770,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4995⟩,⟨⟨(R Z781 u12 12),(R Z6196 u28 28),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1816 u107 107),(R Z7217 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z3302 126),(R Z5196 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5435 u109 109),Z141,Z141⟩,⟨Z1108,Z6576,Z1108,Z1108⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z7517 u24 24) u40 40),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3742⟩,⟨⟨(R u71 Z369 71),(R (R Z5621 u107 107) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1427,(R Z6824 u40 40),Z1427,Z1427⟩,⟨(R Z2607 u122 122),(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z628,Z5968,Z628,Z628⟩,⟨(R u1 Z1666 1),Z6976,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2956 121),(R (R Z7810 u40 40) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z5058 u84 84)⟩,⟨⟨(R u1 Z814 1),Z6272,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,Z7258,Z1863,Z1863⟩,Z3355,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5321 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z6364 u28 28),Z909,Z909⟩,⟨Z1931,(R (R Z7343 u24 24) u28 28),Z1931,Z1931⟩,Z3427⟩,⟨⟨Z247,(R Z5482 u109 109),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z6700 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u47 Z2310 47),(R (R Z7578 u24 24) u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R Z4192 u90 90)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5683 u109 109) u117 117),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u126 Z1546 126),(R Z6851 u40 40),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2662,(R (R (R Z7725 u24 24) u40 40) u52 52),Z2662,Z2662⟩,(R Z4941 u90 90)⟩,⟨⟨Z692,Z6056,Z692,Z692⟩,⟨(R u106 Z1743 106),(R Z7077 u40 40),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z3034 57),(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5366 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z6456 u28 28),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),(R Z7400 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3503⟩,⟨⟨(R u7 Z304 7),(R Z5524 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z6744 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2423 47),(R Z7601 u108 108),(R u47 Z2423 47),(R u47 Z2423 47)⟩,(R Z4340 u109 109)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1600 u87 87),(R Z6877 u40 40),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7752 u28 28) u52 52),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4967⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z6136,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1773,Z7146,Z1773,Z1773⟩,(R (R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64) u190 190),(R (R Z5166 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5419,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z6520 u24 24) u108 108),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2071,(R (R Z7479 u40 40) u108 108),Z2071,Z2071⟩,Z3645⟩,⟨⟨Z334,Z5587,Z334,Z334⟩,⟨Z1376,(R Z6777 u52 52),Z1376,Z1376⟩,⟨(R u121 Z2541 121),(R (R Z7647 u28 28) u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4506⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5828 u109 109) u117 117),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1646,(R Z6899 u52 52),Z1646,Z1646⟩,⟨(R u63 Z2842 63),(R Z7777 u40 40),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z5010⟩,⟨⟨(R u76 Z790 76),Z6212,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,(R (R Z7238 u24 24) u28 28),Z1822,Z1822⟩,Z3318,Z5209⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5439 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,(R Z6588 u108 108),Z1114,Z1114⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7522 u28 28),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3823⟩,⟨⟨(R u1 Z389 1),(R (R Z5628 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z6832 u24 24),Z1447,Z1447⟩,⟨Z2613,(R (R Z7701 u24 24) u108 108),Z2613,Z2613⟩,Z4654⟩,⟨⟨(R Z647 u109 109),Z5984,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z6987 u24 24) u40 40),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2960 121),(R (R Z7825 u40 40) u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z5066 u84 84)⟩,⟨⟨(R u65 Z843 65),Z6292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u108 108),(R Z7267 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3373,Z5251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5287 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z6312 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R (R Z7283 u40 40) u108 108),Z1888,Z1888⟩,Z3384⟩,⟨⟨(R u76 Z185 76),Z5447,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1121,Z6632,Z1121,Z1121⟩,⟨Z2247,(R Z7530 u28 28),Z2247,Z2247⟩,(R Z4058 u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z5655 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z6839 u28 28),Z1487,Z1487⟩,⟨Z2640,(R (R Z7708 u24 24) u108 108),Z2640,Z2640⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z653,Z6004,Z653,Z653⟩,⟨(R u65 Z1700 65),Z7003,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7845 u40 40) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5343 u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z6400,Z917,Z917⟩,⟨Z1963,(R (R Z7357 u28 28) u40 40),Z1963,Z1963⟩,Z3445⟩,⟨⟨Z287,(R Z5504 u117 117),Z287,Z287⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6724,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2362 62),(R (R Z7586 u24 24) u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R Z4270 u90 90)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5718 u107 107),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1558,(R Z6861 u52 52),Z1558,Z1558⟩,⟨Z2695,(R Z7735 u28 28),Z2695,Z2695⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R Z704 u110 110),Z6076,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1753 106),(R Z7121 u24 24),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R (R (R Z3093 u28 28) u52 52) u64 64) u188 188),(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R Z6476 u40 40),(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148)⟩,⟨(R u71 Z2010 71),(R Z7418 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3522⟩,⟨⟨(R u7 Z317 7),(R (R Z5551 u107 107) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u154 154),Z6755,(R (R (R Z1311 u28 28) u30 30) u154 154),(R (R (R Z1311 u28 28) u30 30) u154 154)⟩,⟨Z2467,(R Z7613 u40 40),Z2467,Z2467⟩,Z4380⟩,⟨⟨(R u76 Z578 76),(R Z5800 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1606,Z6887,Z1606,Z1606⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z7759 u28 28) u40 40) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4979⟩,⟨⟨(R u71 Z745 71),Z6168,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R (R Z7163 u40 40) u108 108),Z1790,Z1790⟩,(R u126 Z3203 126),(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z6544 u28 28),Z1082,Z1082⟩,⟨(R Z2081 u120 120),(R Z7496 u40 40),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3663⟩,⟨⟨(R u71 Z362 71),(R Z5599 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,Z6798,Z1388,Z1388⟩,⟨(R (R (R Z2581 u52 52) u54 54) u178 178),(R Z7674 u108 108),(R (R (R Z2581 u52 52) u54 54) u178 178),(R (R (R Z2581 u52 52) u54 54) u178 178)⟩,(R Z4602 u107 107)⟩,⟨⟨Z609,Z5886,Z609,Z609⟩,⟨Z1654,Z6926,Z1654,Z1654⟩,⟨(R u57 Z2933 57),(R (R Z7787 u40 40) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z5031 u109 109)⟩,⟨⟨(R u76 Z797 76),Z6244,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1848,(R Z7248 u28 28),Z1848,Z1848⟩,Z3323,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5308 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z6328,Z864,Z864⟩,⟨Z1897,Z7301,Z1897,Z1897⟩,Z3412⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z6652,Z1126,Z1126⟩,⟨(R Z2263 u42 42),Z7546,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5674 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,(R (R Z6843 u28 28) u40 40),Z1498,Z1498⟩,⟨Z2648,(R (R Z7716 u24 24) u52 52),Z2648,Z2648⟩,(R Z4915 u84 84)⟩,⟨⟨Z665,Z6028,Z665,Z665⟩,⟨Z1706,Z7047,Z1706,Z1706⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5350 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z6416,Z938,Z938⟩,⟨(R Z1972 u110 110),(R Z7372 u40 40),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3470⟩,⟨⟨Z293,(R Z5513 u109 109),Z293,Z293⟩,⟨Z1235,Z6731,Z1235,Z1235⟩,⟨(R u47 Z2402 47),(R Z7591 u28 28),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z4294 u90 90)⟩,⟨⟨(R Z514 u12 12),(R Z5727 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1565,(R Z6867 u52 52),Z1565,Z1565⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7741 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4954⟩,⟨⟨(R u7 Z713 7),Z6104,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1758 106),(R Z7128 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3115,(R (R Z5140 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5395 u90 90) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z6500 u24 24),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z7447 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3611⟩,⟨⟨(R u71 Z322 71),(R Z5559 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,(R Z6759 u40 40),Z1355,Z1355⟩,⟨(R (R (R Z2503 u108 108) u110 110) u111 111),(R Z7626 u40 40),(R (R (R Z2503 u108 108) u110 110) u111 111),(R (R (R Z2503 u108 108) u110 110) u111 111)⟩,(R Z4434 u107 107)⟩,⟨⟨(R u76 Z586 76),(R Z5809 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1634,(R Z6891 u28 28),Z1634,Z1634⟩,⟨(R u56 Z2828 56),(R (R Z7765 u28 28) u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4987 u117 117)⟩,⟨⟨Z774,Z6184,Z774,Z774⟩,⟨(R Z1813 u107 107),(R Z7204 u24 24),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u63 (R u47 Z3230 47) 63),(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5431,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R (R Z6556 u28 28) u108 108),Z1104,Z1104⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7514 u24 24),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3725⟩,⟨⟨(R u71 Z366 71),(R Z5618 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,(R Z6813 u40 40),Z1392,Z1392⟩,⟨Z2589,(R (R Z7691 u24 24) u28 28),Z2589,Z2589⟩,(R Z4624 u109 109)⟩,⟨⟨Z621,Z5950,Z621,Z621⟩,⟨Z1658,(R Z6941 u40 40),Z1658,Z1658⟩,⟨(R (R (R u57 Z2948 57) u61 61) u185 185),(R Z7801 u52 52),(R (R (R u57 Z2948 57) u61 61) u185 185),(R (R (R u57 Z2948 57) u61 61) u185 185)⟩,Z5045⟩,⟨⟨(R u76 Z803 76),Z6260,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1856,(R (R Z7253 u28 28) u108 108),Z1856,Z1856⟩,Z3351,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5318 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z6352,Z882,Z882⟩,⟨(R (R Z1922 u109 109) u117 117),Z7326,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3422⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5477 u107 107) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z6676 u40 40) u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7568 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,(R Z4162 u84 84)⟩,⟨⟨Z436,(R Z5680 u109 109),Z436,Z436⟩,⟨(R u126 Z1536 126),Z6848,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2658,(R (R Z7721 u24 24) u52 52),Z2658,Z2658⟩,(R Z4929 u109 109)⟩,⟨⟨Z680,Z6044,Z680,Z680⟩,⟨(R Z1738 u42 42),(R Z7063 u40 40),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z5093 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5356 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z6432 u40 40),Z943,Z943⟩,⟨Z1977,(R Z7386 u52 52),Z1977,Z1977⟩,Z3498⟩,⟨⟨Z297,(R Z5517 u117 117),Z297,Z297⟩,⟨(R u57 Z1248 57),Z6741,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2412 47),(R Z7596 u28 28),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z4322⟩,⟨⟨(R u76 Z522 76),(R (R Z5789 u107 107) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1580,Z6873,Z1580,Z1580⟩,⟨Z2738,(R Z7748 u28 28),Z2738,Z2738⟩,Z4959⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z6120,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1768,(R (R Z7135 u28 28) u52 52),Z1768,Z1768⟩,(R (R Z3121 u108 108) u122 122),(R (R Z5160 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5403 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z6512 u24 24),Z1047,Z1047⟩,⟨Z2061,(R Z7463 u40 40),Z2061,Z2061⟩,Z3641⟩,⟨⟨(R u71 Z329 71),(R Z5568 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z6773,Z1372,Z1372⟩,⟨(R u57 Z2512 57),(R (R Z7639 u24 24) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4490⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5819 u109 109) u117 117),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1640,Z6895,Z1640,Z1640⟩,⟨(R u63 Z2836 63),(R Z7771 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4997⟩,⟨⟨(R Z783 u12 12),Z6200,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u107 107),Z7221,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z3303 126),(R Z5201 u90 90)⟩⟩,⟨⟨⟨Z157,Z5436,Z157,Z157⟩,⟨Z1110,Z6577,Z1110,Z1110⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z7518 u24 24) u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3752⟩,⟨⟨(R u71 Z370 71),(R Z5625 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u76 Z1430 76),(R (R Z6829 u24 24) u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2608 u122 122),(R (R Z7696 u24 24) u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z631,Z5972,Z631,Z631⟩,⟨(R u1 Z1672 1),(R (R Z6982 u24 24) u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2957 121),(R Z7811 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z5060 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6276 u40 40),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1865 u108 108),Z7259,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3357,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5323 u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6368,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,(R Z7344 u24 24),Z1951,Z1951⟩,Z3428⟩,⟨⟨Z267,(R Z5483 u109 109),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z6712 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u61 61) u173 173),(R Z7581 u24 24),(R (R Z2320 u61 61) u173 173),(R (R Z2320 u61 61) u173 173)⟩,Z4232⟩,⟨⟨(R u76 Z467 76),(R Z5685 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1547 u90 90),(R Z6852 u108 108),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2663,(R (R (R Z7728 u24 24) u52 52) u108 108),Z2663,Z2663⟩,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R Z700 u110 110),(R Z6060 u24 24),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1746 106),Z7089,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z3046 121),(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z6460,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z7405,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3505⟩,⟨⟨(R u7 Z305 7),Z5525,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),Z6748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2454,(R Z7603 u52 52),Z2454,Z2454⟩,Z4342⟩,⟨⟨(R u76 Z573 76),(R (R Z5794 u107 107) u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z6879 u52 52) u108 108),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7754 u28 28) u40 40),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4971 u109 109)⟩,⟨⟨(R u71 Z733 71),Z6140,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1776,(R Z7147 u40 40),Z1776,Z1776⟩,(R u126 Z3195 126),(R (R Z5167 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5420,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z6528 u24 24) u52 52),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z2077 u120 120),(R (R Z7481 u40 40) u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3647⟩,⟨⟨(R u7 Z335 7),(R Z5590 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z6786,Z1379,Z1379⟩,⟨(R u121 Z2542 121),Z7654,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4524 u109 109)⟩,⟨⟨Z599,(R Z5830 u109 109),Z599,Z599⟩,⟨Z1649,Z6900,Z1649,Z1649⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7778 u108 108),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u76 Z791 76),(R Z6216 u40 40),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1827,(R Z7241 u24 24),Z1827,Z1827⟩,Z3319,Z5210⟩⟩,⟨⟨⟨Z164,Z5441,Z164,Z164⟩,⟨Z1115,(R Z6596 u52 52),Z1115,Z1115⟩,⟨(R u47 Z2194 47),(R Z7524 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3854⟩,⟨⟨(R u1 Z392 1),(R Z5630 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R Z6833 u24 24),Z1461,Z1461⟩,⟨Z2629,(R (R Z7703 u24 24) u52 52),Z2629,Z2629⟩,Z4666⟩,⟨⟨(R Z649 u109 109),(R Z5988 u24 24),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z6988 u24 24) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2961 121),(R (R Z7828 u52 52) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6296,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u108 108),(R Z7268 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3375,(R (R Z5277 u107 107) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5290 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z6316,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R (R Z7288 u52 52) u108 108),Z1893,Z1893⟩,Z3385⟩,⟨⟨(R Z190 u84 84),(R Z5456 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R Z6636 u40 40),Z1123,Z1123⟩,⟨Z2248,Z7533,Z2248,Z2248⟩,(R Z4086 u107 107)⟩,⟨⟨(R u65 Z418 65),(R Z5659 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,(R Z6840 u28 28),Z1495,Z1495⟩,⟨Z2644,(R Z7712 u24 24),Z2644,Z2644⟩,(R Z4910 u84 84)⟩,⟨⟨Z654,Z6008,Z654,Z654⟩,⟨(R u65 Z1701 65),Z7010,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5344 u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z6404,Z919,Z919⟩,⟨Z1966,Z7364,Z1966,Z1966⟩,Z3446⟩,⟨⟨Z288,Z5509,Z288,Z288⟩,⟨(R (R Z1232 u87 87) u120 120),Z6725,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u62 Z2364 62),(R Z7588 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5719 u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u63 Z1560 63),Z6863,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2700,(R (R Z7736 u28 28) u40 40),Z2700,Z2700⟩,(R Z4950 u90 90)⟩,⟨⟨Z705,Z6080,Z705,Z705⟩,⟨(R u106 Z1755 106),(R Z7122 u24 24),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R (R (R Z3097 u28 28) u52 52) u64 64) u188 188),(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5388 u90 90) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),(R Z6488 u52 52),(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148)⟩,⟨(R u71 Z2013 71),Z7428,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3524⟩,⟨⟨(R u71 Z318 71),(R Z5552 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u154 154),Z6756,(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩,⟨Z2500,(R Z7618 u40 40),Z2500,Z2500⟩,(R Z4392 u109 109)⟩,⟨⟨(R u76 Z580 76),(R (R Z5803 u107 107) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),Z6888,(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2825,(R (R (R Z7761 u28 28) u40 40) u52 52),Z2825,Z2825⟩,(R Z4983 u109 109)⟩,⟨⟨(R u71 Z748 71),Z6172,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R (R Z7165 u40 40) u52 52),Z1791,Z1791⟩,(R u126 Z3208 126),(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5426,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R Z6548 u28 28),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R Z2082 u120 120),Z7506,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3665⟩,⟨⟨(R u71 Z363 71),Z5601,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R Z6801 u40 40),Z1389,Z1389⟩,⟨(R (R (R Z2582 u52 52) u54 54) u178 178),(R (R Z7688 u24 24) u28 28),(R (R (R Z2582 u52 52) u54 54) u178 178),(R (R (R Z2582 u52 52) u54 54) u178 178)⟩,(R Z4603 u107 107)⟩,⟨⟨Z611,(R Z5910 u24 24),Z611,Z611⟩,⟨Z1655,(R Z6927 u40 40),Z1655,Z1655⟩,⟨(R u57 Z2935 57),(R (R Z7792 u52 52) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z799,Z6248,Z799,Z799⟩,⟨Z1850,(R Z7250 u28 28),Z1850,Z1850⟩,Z3324,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5313 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z6332 u40 40),Z875,Z875⟩,⟨(R Z1919 u109 109),(R Z7302 u40 40),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3413⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5473 u107 107) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z6656 u40 40),Z1127,Z1127⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z7547 u40 40),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,(R Z4134 u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5675 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,(R (R Z6844 u28 28) u108 108),Z1499,Z1499⟩,⟨Z2649,(R Z7717 u24 24),Z2649,Z2649⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z670,Z6032,Z670,Z670⟩,⟨Z1712,(R Z7048 u40 40),Z1712,Z1712⟩,(R u57 Z3020 57),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5352 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z6420,Z940,Z940⟩,⟨(R Z1974 u110 110),Z7377,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3471⟩,⟨⟨Z294,Z5514,Z294,Z294⟩,⟨(R u57 Z1239 57),(R Z6737 u24 24),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2403 47),(R (R Z7592 u28 28) u40 40),(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R Z4306 u90 90)⟩,⟨⟨(R Z515 u12 12),(R Z5730 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1566 63),(R Z6869 u40 40),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7743 u28 28) u40 40),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4955⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z6108,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1761,(R Z7130 u28 28),Z1761,Z1761⟩,(R (R Z3118 u108 108) u122 122),(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5397 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R Z6504 u24 24),Z1038,Z1038⟩,⟨(R Z2024 u111 111),(R (R Z7451 u28 28) u52 52),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3613⟩,⟨⟨(R u71 Z324 71),(R Z5561 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z6760 u108 108),Z1358,Z1358⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z7633 u24 24) u28 28),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,(R Z4438 u109 109)⟩,⟨⟨(R u76 Z589 76),(R (R Z5812 u107 107) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1635,Z6892,Z1635,Z1635⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7768 u28 28) u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4991⟩,⟨⟨(R Z779 u12 12),Z6188,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1814,Z7209,Z1814,Z1814⟩,(R u63 (R u47 Z3231 47) 63),(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z6568 u28 28),Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7515 u24 24),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3729⟩,⟨⟨(R u71 Z367 71),(R Z5619 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,(R Z6818 u24 24),Z1393,Z1393⟩,⟨Z2598,(R (R (R Z7692 u24 24) u28 28) u40 40),Z2598,Z2598⟩,(R Z4632 u109 109)⟩,⟨⟨Z623,Z5956,Z623,Z623⟩,⟨Z1659,(R Z6961 u28 28),Z1659,Z1659⟩,⟨(R u121 Z2954 121),(R Z7803 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z5047 u117 117)⟩,⟨⟨Z808,Z6264,Z808,Z808⟩,⟨Z1857,(R (R Z7255 u28 28) u52 52),Z1857,Z1857⟩,Z3352,(R Z5239 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5319 u90 90) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,Z6356,Z887,Z887⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7327 u40 40),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5479 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z6681 u40 40) u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u47 Z2297 47),Z7572,(R u47 Z2297 47),(R u47 Z2297 47)⟩,(R Z4170 u84 84)⟩,⟨⟨Z440,(R Z5681 u109 109),Z440,Z440⟩,⟨(R u126 Z1541 126),Z6849,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2660,(R Z7722 u24 24),Z2660,Z2660⟩,Z4931⟩,⟨⟨Z683,Z6048,Z683,Z683⟩,⟨Z1739,(R Z7072 u28 28),Z1739,Z1739⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5094 u84 84) u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5357 u90 90),Z35,Z35⟩,⟨Z958,Z6448,Z958,Z958⟩,⟨(R u7 Z1990 7),Z7387,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3500⟩,⟨⟨Z298,Z5519,Z298,Z298⟩,⟨(R u121 Z1274 121),Z6742,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z7599,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z4328⟩,⟨⟨(R u76 Z525 76),(R (R Z5790 u107 107) u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1585,(R (R Z6874 u40 40) u108 108),Z1585,Z1585⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7749 u28 28) u40 40),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4961⟩,⟨⟨(R u7 Z722 7),Z6124,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,Z7138,Z1770,Z1770⟩,(R (R Z3123 u108 108) u122 122),(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5406 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z6513 u24 24) u40 40),Z1049,Z1049⟩,⟨Z2067,Z7468,Z2067,Z2067⟩,Z3642⟩,⟨⟨(R u71 Z331 71),(R Z5577 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z6774 u40 40),Z1373,Z1373⟩,⟨(R u57 Z2518 57),(R Z7643 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4494⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5821 u109 109),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1642,(R Z6896 u40 40),Z1642,Z1642⟩,⟨Z2837,(R Z7772 u108 108),Z2837,Z2837⟩,(R Z5004 u109 109)⟩,⟨⟨(R u76 Z785 76),Z6204,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1818,(R Z7222 u40 40),Z1818,Z1818⟩,(R u126 Z3306 126),(R Z5206 u90 90)⟩⟩,⟨⟨⟨Z160,Z5437,Z160,Z160⟩,⟨Z1112,Z6580,Z1112,Z1112⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R Z7520 u24 24) u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3756⟩,⟨⟨Z386,(R Z5626 u109 109),Z386,Z386⟩,⟨(R u76 Z1439 76),(R Z6830 u24 24),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2611 u122 122),(R Z7698 u24 24),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4644 u109 109)⟩,⟨⟨Z637,Z5976,Z637,Z637⟩,⟨(R u1 Z1677 1),(R Z6985 u24 24),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2958 121),(R (R Z7813 u52 52) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z5061 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6280 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u108 108),(R Z7261 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3359,(R Z5249 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5327 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z6372,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z7346 u24 24),Z1954,Z1954⟩,Z3430⟩,⟨⟨Z268,(R (R Z5484 u109 109) u117 117),Z268,Z268⟩,⟨Z1222,Z6713,Z1222,Z1222⟩,⟨(R u62 Z2351 62),(R Z7582 u24 24),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5689 u117 117),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1553,(R Z6854 u52 52),Z1553,Z1553⟩,⟨Z2664,(R (R Z7729 u24 24) u108 108),Z2664,Z2664⟩,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R Z701 u110 110),(R Z6064 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1749 106),(R Z7097 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u121 Z3048 121),(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5383 u90 90) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z6464,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),(R Z7406 u40 40),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3517⟩,⟨⟨(R u7 Z306 7),Z5527,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),Z6752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2455 47),Z7606,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z4346⟩,⟨⟨(R u76 Z574 76),(R Z5796 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6884,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u126 Z2815 126),(R (R Z7755 u28 28) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4972⟩,⟨⟨(R u71 Z736 71),Z6144,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1777,(R Z7148 u108 108),Z1777,Z1777⟩,(R u126 Z3197 126),(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5422 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R Z6529 u24 24),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2078,(R Z7485 u108 108),Z2078,Z2078⟩,Z3649⟩,⟨⟨(R u7 Z336 7),Z5591,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z6787,Z1381,Z1381⟩,⟨(R u121 Z2547 121),Z7661,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4528⟩,⟨⟨Z602,(R (R Z5833 u109 109) u117 117),Z602,Z602⟩,⟨Z1650,Z6911,Z1650,Z1650⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7780 u52 52),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z5022 u107 107)⟩,⟨⟨Z794,Z6232,Z794,Z794⟩,⟨Z1833,(R Z7242 u24 24),Z1833,Z1833⟩,Z3320,(R Z5214 u109 109)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5443,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1116,Z6600,Z1116,Z1116⟩,⟨(R u47 Z2196 47),(R Z7525 u28 28),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3866⟩,⟨⟨(R u1 Z398 1),(R Z5634 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R (R Z6834 u24 24) u40 40),Z1464,Z1464⟩,⟨Z2632,(R Z7704 u24 24),Z2632,Z2632⟩,Z4674⟩,⟨⟨(R Z650 u109 109),(R Z5992 u28 28),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1694 65),(R Z6992 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2962 121),(R Z7832 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z5071 u84 84)⟩,⟨⟨(R u65 Z847 65),Z6300,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z7276 u52 52),Z1871,Z1871⟩,Z3376,(R Z5278 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28002 ok28002)
