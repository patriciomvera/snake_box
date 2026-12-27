import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s15775 : Store4 := (node (node (node (node (node (lf 155653) (lf 864796144299327646) (lf 3326221) (lf 1130496975964553252)) (node (lf 14027202705) (lf 1695823) (lf 3211601) (lf 1130534363252768862)) (node (lf 4228112407) (lf 15101305045) (lf 8043618185729653817398) (lf 101166210138134)) (node (lf 103365502861452) (lf 7449747505) (lf 1835104) (lf 103365502861452))) (node (node (lf 2483101701) (lf 5033730115) (lf 3277083) (lf 137999850078246)) (node (lf 10537312389) (lf 14966972619) (lf 3514795) (lf 1071957875511640072)) (node (lf 11208532131) (lf 1843297) (lf 8265006138411358617658) (lf 101166210383910)) (node (lf 12886352016) (lf 8121147495) (lf 1130517864806744072) (lf 12886352016))) (node (node (lf 1206980094371930116) (lf 15503843527) (lf 3309867) (lf 1130512369932877872)) (node (lf 50031738707987) (lf 1728707) (lf 8264961085922410414108) (lf 7453151215494289850380)) (node (lf 6912598055) (lf 1859779) (lf 109964048269376) (lf 114361557975108)) (node (lf 105015777091751) (lf 140754200477880) (lf 1130534357749841932) (lf 105015777091751))) (node (node (lf 1187857) (lf 128107132035209) (lf 3350935) (lf 138001460691006)) (node (lf 1946329101) (lf 53332287332425) (lf 109961632350236) (lf 792710506137124876)) (node (lf 163831125229611) (lf 131407143297191) (lf 123158724870216) (lf 163831125229611)) (node (lf 9224227824150620029098) (lf 3195139) (lf 138003608223766) (lf 9224227824150620029098)))) (node (node (node (lf 548883) (lf 105015844192414) (lf 3260687) (lf 1130512369127571492)) (node (lf 1812127763) (lf 7449747535) (lf 3490133) (lf 1044912088490803208)) (node (lf 14966579355) (lf 1810589) (lf 105565330604086) (lf 828753601236353050)) (node (lf 4228259887) (lf 1666396739890462770) (lf 1130480481410842632) (lf 4228259887))) (node (node (lf 4630618117) (lf 15235342531) (lf 3211553) (lf 1130500274902138922)) (node (lf 152835740327954) (lf 16040845519) (lf 3391859) (lf 909801897425715208)) (node (lf 11476983971) (lf 6510288977) (lf 109963645616186) (lf 101166210547750)) (node (lf 12550856883) (lf 2040055) (lf 1130534357481406472) (lf 12550856883))) (node (node (lf 1187981) (lf 48933166964805) (lf 3473717) (lf 138004279984176)) (node (lf 10404369013426501148690) (lf 1531272257522515988) (lf 7084387479601361141788) (lf 1044916486805815308)) (node (lf 12215181474) (lf 15638225061) (lf 116561118134336) (lf 12215181474)) (node (lf 12953526455) (lf 2105595) (lf 1130514567077117972) (lf 12953526455))) (node (node (lf 5435957261) (lf 1486237360290619458) (lf 3547567) (lf 138003608223812)) (node (lf 990895282651873428) (lf 1549304248956297288) (lf 8265123215508996046876) (lf 127552744620044)) (node (lf 11879669925) (lf 9076870067985174806694) (lf 119860995244116) (lf 11879669925)) (node (lf 12685107357) (lf 3318163) (lf 1130494776270176282) (lf 12685107357)))) (node (node (node (lf 1335429) (lf 106115691389105) (lf 3211543) (lf 1130496976098770982)) (node (lf 12013756563) (lf 6375989319) (lf 3359067) (lf 828753600028393480)) (node (lf 6510092317) (lf 1576312652513787934) (lf 8486484158687564480566) (lf 855768597501820954)) (node (lf 7449468971) (lf 2056419) (lf 1130493675550572552) (lf 7449468971))) (node (node (lf 11074084997) (lf 1468216364308684866) (lf 3227943) (lf 1130512369530224682)) (node (lf 12349243528) (lf 15101206735) (lf 3449251) (lf 6051198665889813790732)) (node (lf 15235113123) (lf 1153045214564942032) (lf 119859250413626) (lf 1044939578295173158)) (node (lf 12550824083) (lf 2023607) (lf 1130493675819008012) (lf 12550824083))) (node (node (lf 647185) (lf 48933166964745) (lf 3408183) (lf 138002266783818)) (node (lf 837756402579759250) (lf 14765695124) (lf 102265050841116) (lf 855760899175268364)) (node (lf 3288653861) (lf 1900708) (lf 119859653066816) (lf 3288653861)) (node (lf 1531963) (lf 2105533) (lf 138000118136854) (lf 1531963))) (node (node (lf 401425) (lf 14698504387) (lf 3211591) (lf 1130525565549002822)) (node (lf 1302559) (lf 1558295504352788506) (lf 8486511165991677591580) (lf 738671708655091732)) (node (lf 11476967565) (lf 136355080093896) (lf 1736788) (lf 11476967565)) (node (lf 1564735) (lf 3211529) (lf 1130507970409906202) (lf 1564735)))) (node (node (node (lf 1597603) (lf 1153027620231151792) (lf 3326231) (lf 137999849914406)) (node (lf 5704425491) (lf 14027448519) (lf 3277151) (lf 1044931879700398088)) (node (lf 1335331) (lf 15101321375) (lf 126456051843126) (lf 127555698196516)) (node (lf 1450033) (lf 1859763) (lf 1130507969201946632) (lf 1450033))) (node (node (lf 1188989885118226436) (lf 13490512067) (lf 3162411) (lf 138004279935018)) (node (lf 1269787) (lf 1008921229322158224) (lf 3416479) (lf 828743704692031500)) (node (lf 1351813) (lf 1859683) (lf 126456320278586) (lf 127555698294832)) (node (lf 1499191) (lf 25233924184) (lf 1130507969470382092) (lf 1499191))) (node (node (lf 1302673) (lf 48933703852041) (lf 3440955) (lf 138001460527166)) (node (lf 981886983952621714) (lf 16510599378) (lf 9150449837458353291292) (lf 828753600296828940)) (node (lf 162730942447652) (lf 131407277777095) (lf 136352327729216) (lf 162730942447652)) (node (lf 1414162721943142426) (lf 17249018049) (lf 16844881942) (lf 1414162721943142426))) (node (node (lf 11879456909) (lf 13960298636) (lf 3162443) (lf 1130525565817438282)) (node (lf 778271) (lf 9224371956933029675162) (lf 136349911810076) (lf 81369766592532)) (node (lf 12685025421) (lf 1958094) (lf 126458467762266) (lf 12685025421)) (node (lf 11732417495893667069982) (lf 3178765) (lf 1130525562596212762) (lf 11732417495893667069982))))) (node (node (node (node (lf 286725) (lf 105565935583414) (lf 3162383) (lf 1130500274499485732)) (node (lf 936845489248239752) (lf 5436465227) (lf 3260753) (lf 138004683096174)) (node (lf 6375596055) (lf 1843421) (lf 8486340043499488362550) (lf 96762929217558)) (node (lf 103365905514636) (lf 974931) (lf 136354475212896) (lf 103365905514636))) (node (node (lf 4630585349) (lf 5033746499) (lf 3326235) (lf 1130525563401519142)) (node (lf 954848892909928580) (lf 16040714443) (lf 3285391) (lf 1044939576281907208)) (node (lf 11476967587) (lf 53332690018385) (lf 105565599039546) (lf 891813892429758502)) (node (lf 450611) (lf 8121147447) (lf 137997836812296) (lf 450611))) (node (node (lf 1206980094371930116) (lf 1035941177416278210) (lf 3375413) (lf 1130514568956166192)) (node (lf 10404224882845128286226) (lf 1728659) (lf 8486322014807327686684) (lf 7674512144379207122956)) (node (lf 6912663591) (lf 1859747) (lf 8265096213702441074752) (lf 936857586492899398)) (node (lf 1107989974287311026) (lf 136905708339384) (lf 1130488178797658132) (lf 1107989974287311026))) (node (node (lf 1140957193) (lf 127556839325832) (lf 3375425) (lf 1130525565012131902)) (node (lf 1279038238836817932) (lf 66526963769429) (lf 8265096193911231774748) (lf 1044931879968833548)) (node (lf 1342104577880973346) (lf 9076870068535266394310) (lf 1638472) (lf 1342104577880973346)) (node (lf 9224227824150620029082) (lf 3227907) (lf 16846225430) (lf 9224227824150620029082)))) (node (node (node (lf 548899) (lf 1581121) (lf 3293455) (lf 1130514568150859812)) (node (lf 10403094675) (lf 5302214727) (lf 3539285) (lf 74772696449032)) (node (lf 14966841503) (lf 1826911) (lf 8265096208204882935862) (lf 747682206444732442)) (node (lf 7449485359) (lf 2056439) (lf 1130484879457419272) (lf 7449485359))) (node (node (lf 4630814725) (lf 15235375299) (lf 3244321) (lf 138001058709546)) (node (lf 152835740385303) (lf 1712209) (lf 3252619) (lf 1071984263790706696)) (node (lf 12013854883) (lf 1585320401457315920) (lf 116560715481146) (lf 999900283486847014)) (node (lf 12282388643) (lf 16712130743) (lf 1130484879725854732) (lf 12282388643))) (node (node (lf 10537246853) (lf 40136939708425) (lf 3506485) (lf 1130534360165761072)) (node (lf 102815008792731) (lf 1531270608053633044) (lf 7822257242551085383708) (lf 8781316788803793485836)) (node (lf 15436406946) (lf 1900770) (lf 8265123235300205346880) (lf 15436406946)) (node (lf 16711622839) (lf 2056413) (lf 137999044263958) (lf 16711622839))) (node (node (lf 139273) (lf 181424653688898) (lf 3178821) (lf 138004682096708)) (node (lf 990895282651873420) (lf 1794139) (lf 8486484144393913319452) (lf 1071984264059142156)) (node (lf 12685025451) (lf 16712016103) (lf 8486511196778003169364) (lf 12685025451)) (node (lf 1581245) (lf 3350935) (lf 1130496975293464602) (lf 1581245)))) (node (node (node (lf 1597573) (lf 106115557171377) (lf 3227927) (lf 1130500274633703462)) (node (lf 14161240211) (lf 7449731143) (lf 3440987) (lf 765686709349597192)) (node (lf 1297071879068286992) (lf 15101321435) (lf 119858981978166) (lf 909811793030365210)) (node (lf 4228243495) (lf 2056403) (lf 1130494775062216712) (lf 4228243495))) (node (node (lf 11074183301) (lf 12027736546106405347394) (lf 3260711) (lf 1130514568553513002)) (node (lf 1212552) (lf 15101206729) (lf 3539321) (lf 6124985642184786214924)) (node (lf 8338730055520019054755) (lf 140752589668572) (lf 119859250413626) (lf 101166881472560)) (node (lf 20669939748) (lf 2039929) (lf 1130494775330652172) (lf 20669939748))) (node (node (lf 647199) (lf 48933703852101) (lf 3424567) (lf 138002669437008)) (node (lf 981871590655615122) (lf 14967005383) (lf 7379562406379015110684) (lf 76971719704588)) (node (lf 2617548809) (lf 1892455) (lf 123158187999296) (lf 2617548809)) (node (lf 34638576050203) (lf 1810621) (lf 138000520839190) (lf 34638576050203))) (node (node (lf 663569) (lf 119860593516738) (lf 3227975) (lf 138004280164422)) (node (lf 253979) (lf 122610245001371) (lf 123155772080156) (lf 828753600833699860)) (node (lf 12684976269) (lf 1957999) (lf 136353669906516) (lf 12684976269)) (node (lf 35738356244535) (lf 3227913) (lf 137999044608026) (lf 35738356244535)))) (node (node (node (lf 106663500726404) (lf 1153027620096901296) (lf 3162395) (lf 1130512369261789222)) (node (lf 5704491029) (lf 14966989007) (lf 3318163) (lf 891813890416492552)) (node (lf 2617548835) (lf 14967070927) (lf 1490998) (lf 828755801064947750)) (node (lf 4362477615) (lf 1728691) (lf 137997836648456) (lf 4362477615))) (node (node (lf 13490069641) (lf 13893181639) (lf 3195179) (lf 1130534359763107882)) (node (lf 50029725442067) (lf 6107603027) (lf 3383707) (lf 7010429357724455305228)) (node (lf 1368103) (lf 6913024067) (lf 126456320278586) (lf 1071957878195994672)) (node (lf 34638307581975) (lf 141303956300009) (lf 1130512367516958732) (lf 34638307581975))) (node (node (lf 1695889) (lf 128107132035271) (lf 3244351) (lf 1130512370872401982)) (node (lf 1286173) (lf 16510501062) (lf 105563585773596) (lf 747674509863337996)) (node (lf 1400875) (lf 131407277777063) (lf 116561655005256) (lf 1400875)) (node (lf 105015911276699) (lf 17248821441) (lf 138001997414422) (lf 105015911276699))) (node (node (lf 14026940557) (lf 120960239353996) (lf 3195211) (lf 1130534361910591562)) (node (lf 2080595991) (lf 9224362949183415074970) (lf 1277980) (lf 909808494495481876)) (node (lf 12684927117) (lf 16040902862) (lf 1785946) (lf 12684927117)) (node (lf 11732412989545260630046) (lf 3195149) (lf 138004279803930) (lf 11732412989545260630046))))) (node (node (node (node (lf 548869) (lf 105565935583390) (lf 3211535) (lf 138001058660388)) (node (lf 1204243) (lf 5436465223) (lf 3342673) (lf 5460866824533992112136)) (node (lf 6375858207) (lf 15101304989) (lf 102266795671606) (lf 12348751894)) (node (lf 3288719403) (lf 974899) (lf 1884262) (lf 3288719403))) (node (node (lf 1409392645) (lf 13624729795) (lf 3490077) (lf 138004279902246)) (node (lf 1252030385236402194) (lf 14966972615) (lf 3482023) (lf 74772696825864)) (node (lf 12013838499) (lf 6510338137) (lf 9150449853951027707962) (lf 909828290939273254)) (node (lf 483379) (lf 7986798647) (lf 1130525561388253192) (lf 483379))) (node (node (lf 147335631970308) (lf 1646665) (lf 3391797) (lf 1130517867491098672)) (node (lf 10404368998033204142098) (lf 14698569923) (lf 100066027552796) (lf 666609716570521612)) (node (lf 10847144912193109418018) (lf 15504007363) (lf 116561118134336) (lf 114361558040656)) (node (lf 1107986675685277862) (lf 2056411) (lf 1130500273425743892) (lf 1107986675685277862))) (node (node (lf 139277) (lf 127557309112456) (lf 3408193) (lf 138004280098878)) (node (lf 86322065875085) (lf 66526426865737) (lf 8486457122796149047324) (lf 101164465717260)) (node (lf 12550758563) (lf 9076870068535266394278) (lf 136352864600136) (lf 12550758563)) (node (lf 12953559227) (lf 3252619) (lf 138004682096662) (lf 12953559227)))) (node (node (node (lf 1161964990027153412) (lf 4362592305) (lf 3326223) (lf 1130525563267301412)) (node (lf 12013707411) (lf 6375989323) (lf 3277145) (lf 693629115311538184)) (node (lf 122058542669978) (lf 12913153249393756454942) (lf 116560447045686) (lf 792718202718519322)) (node (lf 3154468903) (lf 2023651) (lf 137997836271624) (lf 3154468903))) (node (node (lf 9463472261) (lf 1459205866317692932) (lf 3277089) (lf 1130507971483648042)) (node (lf 1252030385236402194) (lf 6510223433) (lf 3375481) (lf 666609712141336588)) (node (lf 15235080355) (lf 123710025212113) (lf 116560715481146) (lf 127555698212902)) (node (lf 12282388627) (lf 2023655) (lf 137998104707084) (lf 12282388627))) (node (node (lf 1155205) (lf 48933703852103) (lf 3522869) (lf 138001461477438)) (node (lf 120409073885339) (lf 14765695186) (lf 8043618171436002656284) (lf 693631310174011404)) (node (lf 126456052375714) (lf 15571108004) (lf 119859653066816) (lf 126456052375714)) (node (lf 16711688377) (lf 2056381) (lf 137999715434518) (lf 16711688377))) (node (node (lf 3288473609) (lf 1486237360290619458) (lf 3195205) (lf 1130514570432561222)) (node (lf 8117414155484147122316) (lf 52232909840411) (lf 119857237147676) (lf 81369766215700)) (node (lf 11879669901) (lf 15638257865) (lf 123159530176596) (lf 11879669901)) (node (lf 12953559197) (lf 3383707) (lf 1130500273828397082) (lf 12953559197)))) (node (node (node (lf 1335443) (lf 141300197695665) (lf 3277079) (lf 138001058676774)) (node (lf 945853788618653843) (lf 7449862223) (lf 3162463) (lf 828759097586614280)) (node (lf 1297089471254331408) (lf 123710025195727) (lf 119858981978166) (lf 1071941381092212762)) (node (lf 7449468967) (lf 2056371) (lf 1130496974085505032) (lf 7449468967))) (node (node (lf 1122313) (lf 1468229558850879559) (lf 3309863) (lf 1130517867088445482)) (node (lf 1507476) (lf 14027399313) (lf 3187075) (lf 6272559594774731063308)) (node (lf 1351717) (lf 1153045214564942032) (lf 123157785346106) (lf 891813893100847152)) (node (lf 20669939732) (lf 206716307161176) (lf 1130496974353940492) (lf 20669939732))) (node (node (lf 647215) (lf 44535120437257) (lf 3359035) (lf 138003608961118)) (node (lf 981886983952629915) (lf 16577716423) (lf 8265006121918684200988) (lf 693631314334793740)) (node (lf 3288653833) (lf 61029808136231) (lf 126456722931776) (lf 3288653833)) (node (lf 1414164371814629418) (lf 140754267373756) (lf 16845832214) (lf 1414164371814629418))) (node (node (lf 5436219409) (lf 14027415693) (lf 3260743) (lf 1130534361642156102)) (node (lf 253975) (lf 120410684874907) (lf 126454307012636) (lf 765693306419363860)) (node (lf 12685025445) (lf 1958118) (lf 8486511200076538052698) (lf 12685025445)) (node (lf 96111964126363120197550110) (lf 3260681) (lf 1130517866014703642) (lf 96111964126363120197550110)))) (node (node (node (lf 1089541) (lf 1597507) (lf 3195163) (lf 1130514568285077542)) (node (lf 5704425477) (lf 16040730831) (lf 3342687) (lf 101164197281800)) (node (lf 2885984291) (lf 14967070879) (lf 7379562422871689527354) (lf 828759099599880230)) (node (lf 532529) (lf 1126035161941164210) (lf 1130512367248523272) (lf 532529))) (node (node (lf 109960827576452) (lf 15503794375) (lf 3244331) (lf 138001058758704)) (node (lf 50031738724379) (lf 1745107) (lf 7822239228152575868956) (lf 666609715228344332)) (node (lf 3691307043) (lf 6913024035) (lf 1523770) (lf 855780692129726512)) (node (lf 65425170161687) (lf 141303956185273) (lf 1130514566540247052) (lf 65425170161687))) (node (node (lf 1695903) (lf 114912455614601) (lf 3277119) (lf 1130514569895690302)) (node (lf 1946378261) (lf 16510599366) (lf 7822320292945868685340) (lf 1044926382410612748)) (node (lf 1342104577880973346) (lf 135805324288199) (lf 8265123239698251857992) (lf 1342104577880973346)) (node (lf 105015911211163) (lf 141303889002688) (lf 138002265882646) (lf 105015911211163))) (node (node (lf 11879456905) (lf 14765605004) (lf 3342667) (lf 1130525566220091472)) (node (lf 4228112411) (lf 15101305051) (lf 136349911810076) (lf 127553281654804)) (node (lf 103365905563812) (lf 16040902862) (lf 136354072559706) (lf 103365905563812)) (node (lf 106115691405495) (lf 3244301) (lf 1130534358689366042) (lf 106115691405495))))) (node (node (node (node (lf 286739) (lf 105565935550622) (lf 3244303) (lf 1130507971080994852)) (node (lf 1543675923) (lf 6376005711) (lf 3391829) (lf 630578720528236552)) (node (lf 12819095707) (lf 1810645) (lf 102266795671606) (lf 738675007189975066)) (node (lf 3288719399) (lf 679987) (lf 2031736) (lf 3288719399))) (node (node (lf 2483134469) (lf 14161600707) (lf 3178785) (lf 1130534359494672422)) (node (lf 152834129715218) (lf 16040714439) (lf 3359091) (lf 1071931485487398920)) (node (lf 15235063971) (lf 6510338129) (lf 105565599039546) (lf 936849888703545382)) (node (lf 3959873587) (lf 16712130791) (lf 138004279656456) (lf 3959873587))) (node (node (lf 147336437301261) (lf 44535120453701) (lf 3424565) (lf 1130525564072607792)) (node (lf 10404369013426501156891) (lf 1744981) (lf 100066027552796) (lf 8191020978444014092300)) (node (lf 127005875298467) (lf 15504007331) (lf 9150539929242110165056) (lf 936853182003937342)) (node (lf 1107989974220161190) (lf 2056379) (lf 1130507970007253012) (lf 1107989974220161190))) (node (node (lf 3288473613) (lf 1663051) (lf 3440961) (lf 1130534361105285182)) (node (lf 103914386137229) (lf 66526963769417) (lf 116558702215196) (lf 855760900920426508)) (node (lf 12483649698) (lf 9076843046387410583718) (lf 8265123246295321624660) (lf 12483649698)) (node (lf 1548475) (lf 3260675) (lf 1130493676758532122) (lf 1548475)))) (node (node (node (lf 1204357) (lf 175926223028272) (lf 3162391) (lf 1130534359360454692)) (node (lf 14161191059) (lf 7449731147) (lf 3342681) (lf 738665111585325064)) (node (lf 4362330141) (lf 12913153249393756454942) (lf 8265123229802647207990) (lf 101165405241370)) (node (lf 4228243499) (lf 2023635) (lf 1130488177992351752) (lf 4228243499))) (node (node (lf 10000343173) (lf 1630279) (lf 3326241) (lf 138000118349866)) (node (lf 12416360585) (lf 12396644407632502259728) (lf 3408249) (lf 5682263784414951669772)) (node (lf 12013887651) (lf 141302345490641) (lf 8265123232001670463546) (lf 1071957877524906022)) (node (lf 12550824099) (lf 16577781943) (lf 1130488178260787212) (lf 12550824099))) (node (node (lf 1286285) (lf 44535120453641) (lf 3359031) (lf 138001998348358)) (node (lf 102815008776339) (lf 120960574963860) (lf 102265050841116) (lf 765688905285681164)) (node (lf 15436529831) (lf 1851556) (lf 9150566950839874437184) (lf 15436529831)) (node (lf 136352328261814) (lf 2105565) (lf 137999849668630) (lf 136352328261814))) (node (node (lf 5435957257) (lf 14698537163) (lf 3162439) (lf 1130517868967493702)) (node (lf 990895282651824268) (lf 1558297154224275482) (lf 119857237147676) (lf 693635712381304852)) (node (lf 12684976293) (lf 16712016073) (lf 126458065109076) (lf 12684976293)) (node (lf 1548445) (lf 3178761) (lf 138001058578458) (lf 1548445)))) (node (node (node (lf 1597587) (lf 1153027620231151800) (lf 3293463) (lf 1130507971215212582)) (node (lf 1220629) (lf 14027448523) (lf 3211615) (lf 792708307113869320)) (node (lf 1297089473536049168) (lf 15101321423) (lf 123157516910646) (lf 828753601907441700)) (node (lf 7449600047) (lf 1859795) (lf 1130500272620437512) (lf 7449600047))) (node (node (lf 4899086345) (lf 1468229558850871362) (lf 3457321) (lf 1130525563669954602)) (node (lf 1507464) (lf 15101206673) (lf 3219847) (lf 6493920523659648335884)) (node (lf 1351843) (lf 140752589652176) (lf 123157785346106) (lf 101166881636400)) (node (lf 20669825044) (lf 25233924214) (lf 138001058463756) (lf 20669825044))) (node (node (lf 1216014783430770704) (lf 48933166948361) (lf 3391803) (lf 138004682702958)) (node (lf 981886983818403986) (lf 14899888326) (lf 105563585773596) (lf 738667310608580620)) (node (lf 3288637449) (lf 128108608643271) (lf 1572928) (lf 3288637449)) (node (lf 1414164371814629402) (lf 17249018081) (lf 138001460477974) (lf 1414164371814629402))) (node (node (lf 9731940489) (lf 14765654218) (lf 3342663) (lf 1130517869235929162)) (node (lf 516127) (lf 9224371956933029675210) (lf 126454307012636) (lf 792714904183635988)) (node (lf 11879620749) (lf 16040902862) (lf 123159932829786) (lf 11879620749)) (node (lf 11732417495893935505438) (lf 3326217) (lf 137999044771866) (lf 11732417495893935505438)))) (node (node (node (lf 872488965) (lf 4765294659) (lf 3244315) (lf 1130517866820010022)) (node (lf 10537312403) (lf 13893198023) (lf 3490145) (lf 127555697967112)) (node (lf 2886000675) (lf 1008928926708908190) (lf 7822284280641524072506) (lf 855785095410728998)) (node (lf 12953460881) (lf 2023543) (lf 1130514566271811592) (lf 12953460881))) (node (node (lf 1155085) (lf 15503777987) (lf 3260715) (lf 1130507971886301232)) (node (lf 50031738740763) (lf 1794259) (lf 8043600157037493141532) (lf 7305577262904345001996)) (node (lf 3691372583) (lf 1892579) (lf 136351925076026) (lf 1044939578966261808)) (node (lf 11437512784544503578662) (lf 140754200477928) (lf 1130525561656688652) (lf 11437512784544503578662))) (node (node (lf 13825720464) (lf 128106595147913) (lf 3309887) (lf 1130517868430622782)) (node (lf 1946378253) (lf 135254830104774) (lf 8265042150715703230492) (lf 765688908372852748)) (node (lf 163830319898658) (lf 128108608413863) (lf 119860189937736) (lf 163830319898658)) (node (lf 102816351084699) (lf 3187075) (lf 16845045782) (lf 102816351084699))) (node (node (lf 14026940553) (lf 14765654156) (lf 3178833) (lf 1130534362313244752)) (node (lf 6375596059) (lf 1810651) (lf 7084387493895012302902) (lf 84668301131798)) (node (lf 103365905563788) (lf 909361) (lf 126458870415456) (lf 103365905563788)) (node (lf 105015911309471) (lf 3260685) (lf 1130494776941264932) (lf 105015911309471))))))
set_option maxRecDepth 524288 in
private def p15775 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17d60c080790341179e22181b5012e02ca2e1c1a50ee6075c0ab87768a8b041c3fc40b1872a0e2c05887fd0385115e25c845689af01ac07a8113014a1eec21544a580b20682167c1bd059e170c26b85ed0372172c3fa80ab081e12d41f785450b1e17dc25280230be5151605785ee89af135c40a84d7037a0e541c5882089af06842fb83cb079202042fa833706521602252c06d0072095c2f942cf8fea0b3c2f683cd0796025c07481bd09f616bc0bb85e70372135c2f885450b96195c3f885eb082a063c08e84a3094915160de85ef0392205a26bc2cf0bda0f341e5809701d217bc0de84fb0b5e05dc2f381b9038217a42e5811b0fe205b420a85eb09460634252c43f02bd0b3e1e683cb012e03a40de85ef03920f1c16784d7099e08343b985f102a207042f442cf8796025c0de85ef03920e4c167819d013615120dec3cd079606f425280e909f6170c1c9809b059e15c2252c1bd10560f341e583c5078e0354224c04f01dd10de0898799085505660d981590892129421b4831813615c2417c38b07260b7a416c00f005a03bc06b41bd837a022c3be882b82120fb61c5839305b106f61f688131032172c04b85ef039a146c3ad83ed034e06f42c388298ef606d2413c3cd079202bc10b482586f217921f6c3ed0eb520361e3821104050fb61f6851a88c71e6421e43ed834e118c2c383a307d9118e2318557078e0734326880d0bdd118e0d281d708aa12ec2318823833a083a410c1c90385102e2058056903f072410b44878972121a40ec1a50369206e0b3862c9027082c409875a90330f1c4098522902f17a42f8839507160f1c2e581c70376204c2824815842217ba409c51b03e6155a3bbc20f0eee1152408c1a50365203e32e828f0ccd2036083820890170f141e3808b01ca035a404c29d06f11d563aa858e900f0b7c402c2a906f1200e14e805e90031fec10447e385220a343f147ff82ae17fa3fec08b0f2916be3fe85ab01ba16ba3fec0e101be170a3fcc3c70ff11fee02e83788ff308240e482048fef03d42ee4773834a1dca3fac0f501e6172a3f9c0f50ba11fc60528089010e170a3d2c15f00ae1e9421d4439896a10e23bfc02d0efd1fbe1e286330ee218c23f6c7db0fd7007c02147e9895610c21f9c4ab07e51f9e1e2859f0ee216721f2c63d00e2173c07a863d0b9e10d43f2818b00ae101c1f284130fba029a3f2c3c5051e0a4c3f1c61d0ee2186a3eec08501121f7203ac07500ad1dce0d9877303ad1f8625d84548fbf0d5433947dd8f2a17a23edc3c50ee216ec13a866e8ef71dec1db47d98c3a0d5433643fb896e0fea3ebc4b708751f5607980df00ae010c3e9c403096a0fe23e8c3c70a7503b61e683cb005a00bc07647cf851e0a4c33643eb88ee015c1f5840c8f9b101c02b47cb870218d23e4c4ab08e51f1e1aa87c28f8b0f341e483c7072a0e2c0e2821b04051f0e11182368f830f1414782930c861dc432047b180621d7a3c1c29700bd18f63d881210f7210d41e683c9078e1e0c078810b020e086c10181b90c791efe3df80568f7712ac209463d8c7a062c2ea85ef011201c405287bb0f7f104c25584068f070f341e483c70f0502b602b840707ca104c05647bd896a103a3ddc655052a015a3dcc1c102911ec61e6865702f9108625184208caf0f1c3dc4435879a0f1c3d884350cae05f43dcc12902cd195e21a87870cad19ae08e82750cd619ec015822100191e1e1e382110382080a21ac7b10c1e10d43c383930716189c0a985a90d0600b401e825f05b51ede1e3839507160824102821103891ec621a817102ee18ec32581850f6203c408581070d0217942fe878b00e21e7a3dac20b0372080a3d9c0fb01490f7e1ef840f014d1ec621a8177079a0f241e38209040a072410d44358b820f341e58435020e17f407580df09f510d63d683c7086a08123d7c4b708391eb61e683c70f591e1e1e683c700b208140cf87870f5b05fc0c187978246059a3c3c3c700b208140cf864b0f0e0f341e4807704361e5c2d4446f896a11ba3d5c0570f53101c3d3c3e508e608c23d2c4b708091e8e1ef842702291e6e044879a8f1b044c02b878d084d1e861e383c501a91e7e044879d80ae1e6e203879987ca104c0534797838205543134795820e1df23c9c415094610ca3c8c40f096a0fba21ac2110cad0fa61f484348f1f1dc416f478d896a100a3c5c3c505220a343c4c6750ee219ea3c3c3c700b208223c2c12102911e0e10d82048f030e44018834e8eff01dc01e477d878e0f1406c44ad87260e2c16d4307860e0b321f6c1d708aa0fb425683b68ee71dcc22a412b825604b41ce477b895e111625c84448ef3049400d477787da118a3bac463089f12ec22747738976110a248c4bb0921111e25884468ee30a7c11282728edf0ea41e1476d875a090a3b5c47506bb128c20a412784860d5c1ae839c824b0494093839c85af0eb416b829f04851da615082728ecf0ea41df47658552017a3b1c38d072e0b6224ac4b509291d86181827e8a4b079c292475f84c200f23aec29b05711d6e1e3853c8eb301f401e4757896a11fa16ec2dd071e0b5a197c3c907960cda196c32f065a0f523aac59f05da16923a8c2990ea11d4e14c825d04851d4612e82b88e9f0c240f783d48e9b0c241ea474b86060f523a4c2e7077107560d381f303a9) (q (ReplayFast.packedGroup 6 0x12dc21d841d08d6074c0648601800e0572235c46b027a195c2f780f10ff617f402b8403096a0fbc2548635049e037c2da81770c02186601080388b9704f432b87fb0bfa17bc0788057080a12dc21d80bd0952101c2558409094611742e580bb082604f432b80f1014e17362e885cd0c0b04740ae4603864e14da2e5c13d0cae17f407880590242180a235c13d0cae17bc07887fb0bfa015c20384ab0826100c25a84270b96186431986050446100c25a846b095204f432b81770c020084317824b045918663fd80b1027a195c2f780f10bfa015c20284b70876074c0ae87fb0162074c09e86570bde03c42fe80570812128c22e84a900b2046432b85fd0c0705240dc883503e917ae40b813d0cae17ac07886028c0b04f432b88170bd603c42da80df0c0717440ac852903e6044a2fec18f1075172e2f787fb027a195c078805d078a09cc13a85cb0c7618bc0cb85f300ad172e00c85ca8bf30c2c2fbc22f105d17ce20384ab08e6087400c824b106e08ca2e5c18f0bde205c2f985d90b5a172c01187d48be7205c09e85ef01e2063c02b84070956104c20184b507de17dc2f98023049600e22fbc1590be306e40a445ef8ff608bc09e8657102e03c41498285086617f431d84350cfe09d433385c103a6179406f85288bdb1e1c32a45c38f0e1752254c13d0952170c31f863d106619222e1c4a900ba170c3e083790c9517a60c781d30016058a2e1c13d0cae12a4314818f01e2015c20384ab0826205c25485ed027a195c07883cd0ba6022405281b90f0a05f22dbc7710cf1144e09e86570c5a12e608e815e8953067409e805d06f218f41e483cd0432155a219c7cf0cea0a2c33d43e58806015a1efc841031218b20cdc19b032a065c30b419b8c4e064c333413d827a0f1c2e7819b0ba2059c09181530b99066e09e805d104a04f42e7818d0336178440a88170b960f141ef85dd05da15ea1efc0f100ba0f143b882730bb608741aa85d9049608cc23984ab080e20e20cdc13d102e0e541c583c70216071c2eb85cb0b9e05540a985d30b9a05a42e881d30336050c283419b827a173c0aa85d30ff6205c2e5810b0bae054c2e681690ba2074c0cd819300d603c42f283c507220e2c1e381630a7210ec1b484b70ee210142ee828f00ad066e1e38119023e059c2e8417183a6141a09fc4b909520e2209ec19b02e204f409f83df0372203430a43df827e066c0b8813d0216188c3f187dd102e17a403580f100ba056426b841501be128c2d9840902da015c30881910f7104fe0b8819b027a0174309837907c904f6085806b102e03c402e83c507be10cc289842b085a12ac25183e3082610242db8155027e04f42f686470112015c006828d043a1fd22dbc0f10002029a289c43307be01ac07881170a2610542518409021601ac0788155027e191c19380570c8a1f04404864a8a2703c403581170216205c28985f9064a17da289c0f108b70224053443387be06e4085880d0caa10cc0a986048867205c2f7806b01e205a42e1862b02261e6c0c6842d00ae128c143828d05220ffc3f6865087bf205c0aa83df0bda17bc108884887bf03c40aa806b0112056426b841501be128c42484090866054c30182110b6e05dc3024171833601ac40b80f107be05c40aa845b0be218fc044815909ae103c06f84b50c4216e41f7803902ee0084303445b82e20f7c1ca838b038e066c05880f103260f14044815909ae104c255845b03ea02f4289417187be205c0cd80f10bd2185c0ac8619082616cc255845b02e218440c781d303e90f7e40b819b01e20f7c2f48617011218642d981710c22063c0e987d302ee17fc231c11d08c605723e9c8170bd2185c30881d3079a0f241e382190a4d05c60b681710ffe184a30cc8170bd2066c03580f101be044c21684a307fe1faa294c0890c3110de06d843683370f1c105819b0372080c29483df8376188440b85f1011201ac07887d300720f7c1f747d3804619623ccc3c70232047c40d46218cc2095c32c452984160f1c0cd81b90406205c07885e90c2e02240f9852901b61866061841f8f32107a294c3cb07920f1c26881110a6e188419b82b30c32095c294419b841601ac40b80f1109217a40ac840f082a12d425183f908121f4c02b819b0bfe00840ab86130c2a1fc442385b28337205c2f4806b0336184c0bb85b3003e211a424c81700b2055442481a10bd92126078815500d6056420a84a3081210cc25281530c05211e06f80408c0703c402e8603023e063402b81450f820d4c1be864a908b008c01c484387fe0102420c18f030a18fa41fc05d05160a3c3388681107b0d841be47e3878a1f8a41dc1970c7520e603580568ce70d844198672906f0d4c0a5483584160682419c05d10430d6c1be4817817202c23c5c2950f1520561e2828d052217743b885da8ffb18fc0dd85d28f2f1eec20f444189361102301c3c70c061e5c31447f584e6190a23bc46108ed1fc603c816d0c22063c30b821103411f4e14087e50f730de431347578fa6015a2f3c057055e1d5c20145c381be05dc2db454582421ee222ac1d3018507661f983fc82b30224052413b83a60572058c1bd059e00d405883c70a7a07242ab85c3072a0e2c2a281c7027606941068159037a0b3c01a80b1078e14f40e481a5079a04d42f384bb08aa07640ad877782fa) (ReplayFast.packedGroup 6 0x2240dd80ac818f14a406386050b82043433181610bd9043608680fd03a60562086c06300de04320acc68103220f143b886710526015c20184b507f2056432383810cfa09d42df4159878a1dc431086810ce20a4c0c88057080e12ac23986230812128c22e80c30bee19f40ac85cb06a6053c0dc81fa82b30f1410e827300b60562311c6810ce20a4c31183550469170606385c10c6d18861e287710ce2092c334460580d61812307c6230d020e441c583c70ce20da4306c3550a71181629480c70cf21814331860d0bdb188c2f6863c8c1b031c0b0c60d01860f1c0b082048c0b031c30286570b7a18da302c529018e1a0414780fd032e015c20284b70876188c302863703a6047c0b14605818e188c2948681051e03f40cb80570c0a18360aa86468c130d5411b4605880612d41fc80c702da16fe09e85be817702ec00646038cb60814108864e8c03030c1e384358c2e10d410245f9837208222fbc29708d7020402f40c7878a031c3b8882e886b084430a41f7886a199a0acc6570bfa20d40fb413d803e0112063c159018604f4063805f010211aa063c2ed02b20a64063866c8be719ec1c8838b078e17ca09ec2ed027917ce1b487d90a750566176867700de14a433d878b01fe030c1e3813d0c66064402b84070956104c2f4865d041206e40ac45e983a617a22f5c3810c8517a633b83cb07920f1c19a8602827b0f1c09e45d58506088c2e5c24f04650586108865482b305640b045c1878e195c0b386230246054c306452986f212a61c58393054e0b7a235c3cd00f605fa136c3cd078e059c02f812304d9118e1278234883f0024118441d85460de2136c07b030504f632b81670c3a048c0a9860a821b16fc13a867c818f17e433c40c380d602c4061846b027a03c402e83c5021a042c2d687fb04da107c3b88463018e107425b84050a52015a063c0c5018e02240e985d688c7017409e846b021616b432b80f10b9a118c02b426d8ff6043408580c308d60f141e385cb04da12a43b885c1101d12a633a84330512037c3ed426d8b96017409e846b021a042c2d680c3095203c41e280570806101425a84b707de107421d847b0baa1dc42f480890192074c32e862104da001401c45e98bae17742f4826c8bab196c0e985f68b971fec02e813d08d6043408585ad0cae17342f9410d827a195c08687fb00ba11ac2d68435032212a42dbc7870c55043609e84a908d616dc40b810d0f0e03c402b8405096e11ec06183c50baa1dc42e58009011209b42ee45d588d6193a2e1c3c5078e17060e98532881b103402b45bd83a61d6a0b0c5e105da1772061c46b027a03c402e83c50baa042c0b085ad018616f420f8771107a14a640781d30a5211562f2828f0bb9107e085846b027a195c07885db08aa022420f45bd8cae18c441e85cc8b5b16b40c781910cb620f433345ad8cae18b4318883d0bf9030e0b085d501e2015c20284b7083a10ec23180c30baa058423184070956104c08580f10182074c3244463880e12ac2098403096a109c085813d0cae17ac31644558bb618c432d808908a905862d687fb027a195c23585cd00aa02ec05e84a901e2037c0b08289051e1f6c2ee85bd02ee118c305416181be015405d80bd0b86170414181770cfe0584307866b087a17be25583e28b9b1fbc147863a8b5b1754085813d0cae17bc2d685fd0f6916b60788057080a101c25b84ab0876104c05d80bd095204f432b80f101be029c2d681770b9917de06f85bb02ee181430445f3827a195c0788057080e12ac209846b0c6217440ac81b9029e0d7c31c45ef88d604f402e867306f917562358817027a195c07883c70a2616dc08685d5086a064402b8403080e12d42558427082617bc2fb85f30bc117de09e865708d6144c40b810d0baa10d40c885b701e20f1417685f70ee21e7c2ee45f788d603c43cf85da8bdf02f440b813d0cae11ac2db80f10a2604342ea84350322015c20285d9896e10ec0b045d5895204f440b810d0f0e11ac02e883d0c9d16de02e83c506f21e2c338883f0b6d170e1e287888a630f1432d86630ee20bb432e45138fde0bb431b446b81620f141e385c30a62170c23580f10a26175408585290bad17562f787fb102e04f432b80f1021a10d42ea805703221e6c04485d08bab1764289c5ef0ff602ec289810b0f3617522e1c60108d617bc3fd813d0cae03c432585c300ae1ee42fb45c388d612a409e80f1080a12dc20e80c50112170c2eb464b8c0211ac2f787fb027a195c07880c10c96015c3cd87b982161ed631681910ccd1e6e09e8657102e03c402e83c5021a10d40c885d10c6e0bb40538633082a09cc251821d08ea18be118824b0c5d192e23580f1080e12ac20985d90216192605385d68bb3101c2558413080612d4213881701e20f1c08685d90be7044c3da81588bb317bc09e805d078a178417685dd04e617cc2ec46018a26042c2fb45d58a2612a409e87870bde172e0788057080e12ac20980a70ba9144e23585ef0ff612a409e865701e218b4333819101be015c2dc840502ee12dc303843b0a2511ae058813d0cae17bc07887fb0bfa015c20384ab0826100c25a842708d6172c2f5430f864e0c3a2e5c46b027a195c2f780f10ff617f402b8405096e10ec20e81d301871804061446b8b9604f432b85ef01e21fec2fe8057080a))) (q (ReplayFast.packedGroup 6 0xf2c13d40c181620f1c06381670182163c20785130bf503061e380c702ce02c40768599018210ce28986648183031c0ad80ed018205a430380270c2e10d440781f70cba0f1c0b381190cb6088c1aa85d7011200341f084b708e21f0a076c435018e05b40b480fd081e13b421980ec8a2701f4008825f007903b605880ed0b3d13b604084d78532017a219c0c7078e059c207801100fa017c11d803c81db02c42d4828f01d9103e063882f066a0ff61e5816d04f50cd6040829b00bd04362f783fc81db02c42c985a10b2216240c9802700d21d5c02240c781620f341e583c50792031c167810d095a16f42cc807d081e03b418f833704ba00f4018802d030103b60588599045e0f14298833504ba00f4017802d01da16bc276440f854a103a218c3c70376176c30685e4865f02c41e3859308661632086c0c7059e0e541c581c709ae02c42ca862d0c6618442e8863b00fa06ec1478373045e10c4086832f04ba01942da8501805a00f2197c3c5054a0cba218c3c50a2614521b9c391071618c41b485010a31031e167880907960f141e485bf06e60a9c06384310b8301f402f4431872a0e2c0e380b1078a0f1c2c9858d0b321d5421845bf8162165403e83730b770a9c02f437387160e4c40343358cc60f2c1e283c9066a0dcc32f440f8b7608bc14c840f0cba17a433c440f87920f2c19a840f0b7a198a207c3c505da0dcc20745bb8b7619740e985f28b7716ec33181d30c1d16ee17685c302b116de1308781007916ce039865e8b6302c403985a089af135c0c7818d0c2d135e26b862c8b5b0bb418743df85020a2c41e865a817721041ef8628816302ec058450583760292239c4730bb9140631d83550c2111ce0dd8518880f015c20384ab08e6118a21ac43506f1135e0c98610895311bc1f741598c2e07dc1e2839107160da40ac865a88bb1ebc2384435855212a2218c1d303761402207c40f0b86197c14c865a881f18d414c863086e70c9c2bb4161881e12d4282415986aa15e2063c337063d02ee05d83c50af5030e308816d0b6503062dc816d0c5902ee03580c702c2030c05d88050c7902ee06181610cae030405d8159078a196c31f8771107a0f7c40784308187058401a80c30f0e02da061c0bb018205841bc80c3078a031c18f845d02b2203c26b416182c20dcc21a87c48a0b109c08b443581861fe21b9c16101861eda0b0c16106e603040ac83c50cb610d43b8880e82c305640b081f689af16b4218432f865e0c7a21ac19b086305642eb826d811203ec3ce416380720014118416181760de2060c22f095902fe1e282728177056406382a5055207dc05d85b1017e0e0432040bf81860f1c0ac80c7054a180c05dc159018e0aa414d80bb0cbe02fc322863d02aa187a05fc0c3078e0564063829b0176197c10282110ca502ee0ac80c7055207dc06080bb0c7a0e0431f40bb818e0aa4060815903ee02ec0c882a105020f1c282826d00ae02fc29e40c182b2031c1508161018219743c38650818303040b08159018e0aa40fb80bb0322093c14082230862052c08c81630f4e10f2218c3530baa176423840c1818e0a840ac80c3078e02f406084310cba082410281b90416135c2ee44318502056406382a903ee02ec0c880bf00ae09b620384ab08e6093c0fdc223046105860b080c705520e2c152839106d205640fb80c3078e14e41aa843482c3056406382a903ee02ec0c882a10502030c1e380bf00ae101c25584730862180408f83550baa05142fc865c8177031c15481590176058432b863d0c59058606382a9053602ec0ac81f705420a94140839107160da40b081fb017e1f441aa83810c2507ee13681fb0bd509b60c581950c2505863e586288177056405d86570b6e18b205dc159018e0aa40fb82a1054a0a6c140839107160da413681610b7602ec0b68611032a1f1c3f983ea817703cc05d45bb879600fc13d426d82b20a0406183c7017e02f42dd826d017605b43168205042218aa05dc159018e0aa40fb82a1050216d405d85b28b77056406382a903ee0a8414086330c3a02ee0ca80ba84db007c111804307fa12ac239826c82b301ac0ac45b185360a94337452984aa0aba22ec5f700be01e43b044338376141a209c20d0a45043607e810c82b316f40ac41618fb21f420acc0fd018e0f141e38159054209cc00c816102ce099c3f78293083a18ea0b0c3c5054209cc00c83c702ce0f141508273043a099c3f7862f08e612ac2038057083a17f20acc0c7018620140b08159052610cc14785cd0cae1f940aa845d0c8505660b0819701fa015c20384ab0826056432b845b0ba109b6127823082b305840cb80fd02b202ec29480c701fa065c02b84070956104c136845b0b9d09b606183cb078a0f242d882a5063e09b419b45b182aa1902294c19701fa07ec282c61d02aa190a0fdc1fb0c260f1c0b381230ffd07ee1118057080e12ac23986088177015c06380c3078e05a40b68167023202ec0fd845d87960f141e482a5063e017c040833683f7100c25a83f9027a16ea05dc057080a12dc1f08403096a0fe40fd802102a618742d98223017507ee20284b707c2100c25a83f90c1616c4111801f017702ec0204159832e03f40ac861082c3031c40281f1072a0e2c1e3863b0cae189c0e385e5102602240dd8505017a135a0acc5d1021b) (q (ReplayFast.packedGroup 6 0x8a615f82fd06260bda113c229044e0e72247c2110909123614c824289130af416644858102068223fc28707c911f610983d488f700e40ec804288f31dd4107447382160cd2236c10b0ec90c1e15e830688d30ca41574461843e08c222fc3fb0851116e154837a88ab01fc3af445387de1ef421a444d8652045221dc17b07a910de1ac837a84030744100443581f6116a219c47f055d0b5e16b82d8886301bc294442d851a1f0a074c0f501d1109607a80a688370a142e544158962114a1c5c4ab07150f9625a83e4882712d423c440f88d21132204c4a1093d1016250848888071284212438989760e221fec46109390fb6230848e87cf118424243e3894612621f0c4a309190f7e251842c86e712dc1b94395896e11b21c4c4a7071100361f3800c87170f8c006437387c2003207ec1d301fa063c0fa436981121eca1b2c07f0ea1078e1e381e285f30f1417c42fb878a0bea17bc3c505ed07861e381e080eb099c03a40b181621f9a187c07f0f610b3e05885a884d702c42d141c38162167a0dec0b10b35066e058859682db02c42ca415b8162164a0acc0b10b1904661ed81eb0e95043607e81588187126c22f40c181820b3a03ac00b078e01d4104810b07d901d61ca838b00ea0712060c3c50af61d6c05e84fa8177118423e407580160f1c10884a50409015e25a841a80170304005815b079609f2005c00b018202c408686570176030c2eb85990cba18fc07a80af00e2171c043866100ae04240de879c80af03042eb800b0c7e01c432e80b10b32066c07a865701760f341e587a101b603bc03a80770cbe00f412e824502da196432d805704421ea2061c00b018202c41c583930186167c32180af00e2083408c85dd0b92021c3fb830e8187002c08686570176030413580af1056030a0dec28d107d030e060800b079a195c05d826b07961e840778077018605b6140805e818703043d080db0016195c05d826b02da04040618071041a1e32061c0c103360f341e587a101de01dc01e800b0cae02ec05c838b072617140de81b901d2105416d84a304ba1024061416d8016195c05d80c103860a2c22a816d0bb509ae058859700e21634080820d04d6162c043836502121694146879c86cb02c42c6830f886e1e82135c3cd101605fa03ac07100ea0ca43d184028187030c02b80710c89070e2e980f700e2083402b8403096a109c08b81130bbe0c9406d85e102121e82074c0870149002e060800b0c9a02e4058859900fa09ac0de400b821a195c1e6839507160f24005821703861e142fa400b821a03041c583930016052400a81190ef9002e005807d04d5002e08680b10b3e03a42d4800b010209ae0e481a0801702c432b8595051e063c07b85b100ae101425b843b08f6057c005826a83ef082c0fc40e981d207da10cc07d0341066e01783cd07960f141e3882c821b03041ca838b038e04320adc80b0169046608482d8821b02e40de40c181820b3a074c35b06e90306060865701620f340ad80e90b32043403f8119007a00c40be4119816216641308664821b03a432e80c102b6066c40483df01e618fc03886570176015c20484a30932197c1bc82a90b5a198a074c3c9079a056c10c80c101d2043403f8119079600b413e40e98cae02c4074859682b70c3c06080b102b61662187c0c1061e056e03e8657079a0e2c1e483930342085c0ad8181005a00f40e4814f065f08f416d430f8cae02c42de859483ef02c42d3416d854e20f20adc1c90f090306167815b018219740b68665016216640cd807f079a09843d8803d005a060a0cdc1f70c7e0e0432f416d8c2e20140b64171806200f20b6c80901e618fc03881870cc60a3402b840909461264176830f0cbd056e1e483cd018208641ca838b038e056c1ca838b038e184c3fe88130a11056e106881882b302242824119823212b2074c0b1078e03a42ca411984ba00f2074c1d30825031e204805680eb0a0c03a40c3850601cc02b40c1859e02c41e380c301d21664060862d0866059a060c0e9018e203c0cd80c10c2e1e640588599018603c402c811904ba14042dc80650f49046606080e90c2e031c407819b0f3203c42d987a481d3031c06183cd07960e541c8838b078e071c0ac816d02ce03ac00c815b01d202c42c9858d023216220adc3fd02b303041ca838b038e030c02c832f021a097428083950716071c19783cd07960f1c075815903a6204c2678523104e16ba0acc6110b6a174408cc1bb01be131a086c3cb04ed03a628983650ea5031e3fd80c081870304061838b0c2e01741bc81f70cb60d54058859907220da41e683cb078e056429c80bd09ea193405780e881870e2c060805d06f20e441b48395081e031c060805d06f20e2c1c8836900b20f341e58395078e071c218817102b605a40b6816701d604641b984350c36173c06185ff0446022406f802700ca00340868040886b02c40dd858d0b6e178a1b9c0b106e6164c2db862486e710d41b985b70fbd10d61e283c70a06144405e84c286e702c42ce858906aa037c261417187160e441b4832f02e216dc1b98624886302c42d485b70d05103e30e867b0fb2071c23940c7818201741bc838b07220da41ca81c7018e00fc0b6817106e616f40614373837610c40e985d082e30f1c0b88372865f02c42ca81d3065d03b603980ac818f) (ReplayFast.packedGroup 6 0x19a612386bc8ccf084435c466585121b2a331c3810d8516862d0803c8cc318c432fc1c10d7119760a881550d921ac43428381061e1b0a32dc0f50d59196604180f708da1aea32bc1570d61195610686ba8ca70e0436546518d961264236464f84961af229dc355043e0a4c11b45198aaa14ec0f985188c9b0b4c16a812a8c9701ac08944d98a8e026c26c463f81ea02aa09ec063027918f60988513030118ce3ce83eb083d172e38c872d02a61a7a296c6e30c7a1a22048c09101a1127e286852d03e6152222ec5cb0c7d10b63e481fa862b037c08a42f7885a117403442c5802e0b1424f863305ed09be137831505ed0d0e1a18137069d192611d82da8c8f01ac01c406f80de126a322c3190665190e06181f88c07180c00d41bf874a050c0df4641802600f231fc6c501be1bba31ec1550db9094612886fc8c7704a41ad814a8c7306ec0554637803e00e231ac1a703ad18ce08480d082c303d40b080a4889b01cc226463182520522234c24d08d1125e1eb8766861b0c3406287af092d18be16182da80571da43c7400d844200ac006462d81ca034a315c12b02991676148859c8c530a142ce41fb851607ea23dc25708f518960f986248c4f026c2c64625834a075a311c69106aa1a6a0dfc1a703e606fa2ecc361029507361ec81cc8ab7013c2ad406782161762013c067004d185e17e86168c1b0f1c30641f581ee07d224dc2551089058e0b1824f06ba10940048001093518860cf805e8c3f026c40e460585b6173c16c46038c06181230ec3b105b5186e0858204869b0d0c09b834c85cf0ec4173461786260be22f5c3ad0bd518461e286108c270d041a546118c06165615f8594808700a4021460f86820d3a306c019002a0f1406c879500ba02fe05f800a8c171a7439b81550e5115b60a5856c8c13083438645cf854a090a1d7c28f0b9d0e761d786030739181e07a879c8c0b0ec42f54603835606b400d46018e7e1a8c0aa87308bab1a7c39c81550e5915961d882c3035a0e720d8c1b10ac915b61d881c484f7013c13d45658aca15cc17085828ac30234047839c8ab70c2413e450580b2081a15bc2a300bd0ac615b82b100bd0d161d6839d068a1752077c4910a09012e02580ee85cf0b041ce427386e20d2a0f1c3090026012c13941b1836215b4173855a83630b8c1728560835f078c0d781b1003517fe1a1813284e709cc13e45fd84fa01ec15c4383878e06bc1a1839c85e30e0c17845fb86d60f0a2cbc3c70352165a0f4c3c703d10e260d183a507110bee1d882fa8b9f021c2e741b3834606ca2fcc2e30bef026c164453985c60b2629c82c8894f0f1c25343b580b60ed2139c273052e09fa25dc1eb097516ce2d983508beb01741da448780fe00f21dac167003209ca164c3b5095e111424382c88be704d41a745ef83ca09ca0e6c1cd042d17b600d81b10bd70b0c1ce45e985860252288c139069d111e223858c870f022c05142c985920e1c0da445f80ca117a0b1c06f02c508ae143851081d3040c0744027804e0112034c0ff0455010e03480428277063c09d4269850609a22d8c1090b61179608482f28b8700942e145ad861216b206bc3c5078e035c00b80d500ba09cc083800a8bc70f5c2984529839a14a22f0c7910071177e15485dd82160c7a2edc0330145176603b87648baf1e4c05544b7821212da2eac347003509a611082688b370d642cd45b1854216c21b1c3ad06c5174e095814a8ba31e5c06440ef861203ba179c2f301a5173e07a85c88b9b1dac11b45cb81c2037436a45c980e21e722e3c103014d171608180a48b8703842e14373823e0dca2e1c065008516fe1d682de88fb0cfc1a54215842a11f2109c21309090b3605182bd857a0b322dec0f5022d16e63bd858c870b0e140da45b7867e0d322dac397071a0b6a2d9c371067e0d3a2d8c2f3063d16be0dd819303f916b6027827e8b530fac11b45a7804600e4116839507e1092e10f824a889307bc22445a5891620721b3c33f06cd168e0aa87348b4300440a4416387ea11d412781628b3f1d4c1d882268b3b087c12482308b370a9c121459986be144a1bec05b06f907a60f4874c84570bb406441e5858208ac1ce41e183ca07822cbc2bd0b2b0ec41ce453987060e1429c4591867e16420bfc1ef009e05fa2c9c3d90ecd16461b6834a8b1f0acc19b427b861209ea2c6c1a30369162e20784b30b130e8c1db432f875a0cba180c30105a115ee15d82c88a730b240da848b881e122a17dc33f0739076615f82fa827b007c01c81d9027914c61d483c08a530ea41ec83c0826304a40a5412f825e04c41ce45138242052a288c3230621141615d82ee8937126c11843ed85d20fb41fb44218842210a281c08701121aba280c09101b112e60c284b88963016c0a5801100790a7e14f84b083fb03d43df80aa83c307f40d481e088930c242244473843611cc19b44c3860a0cca25dc3d907a90b3618082cc896f022c06844b586de1d9a256c4ad059912c61128242895b0e5c1a544ab87620b62254c3430682006a17cc2bf05f1129e0f383d48947026c07144a185760bc224fc2ff05f503a6216876b014901060128065008203a43de83f88083038402041f58312083420580c303e9127618280ee8497008c1258233093712a401c4377853a0dda24cc05b06f1117e020845f0229)))) (q (q (ReplayFast.packedGroup 6 0x16ac32686c70d8a1b2c09486b503220a2403980190022044c121825f0d7a1a14356810302a1044e02d823b022600f4342411384b2158a07bc28905261b0c052c4ed0d7d001608080050b7a0176039805d007100160808073000a000401080a50d6210643dd851308ee0d4c20d86bf06c21b2c14481970f9903461f8848f04b61aec35f86bd0326087c0b486b5023e0dcc04281690d6a123c35d83f507be0fbc21c8009090a082c0ae813b01ee074435780d10225093e19380f90d7e0a142ce86c48497002415085c10542093c36586bf0d7a0024342824b06a60d54359851300be1ac409886b50a0a1ab2125c28500e6092a127c6bf0d7a002415085c10d0a0a14039845b06a6092a041c4770d7a020c31486be81070914194807301061b1c14382ae81071b24329832900e60aac0cc825f0d0a020c35e849b07ea0f7c32c846d0caa045a10cc2a7001217020b8c2610102002440186cb04321acc10986c701f205c210cc08104c208642d081c90d71031e2f3824f00e60a4c0c880c7081a0d7423b835706c60d54359814f03721ab420f85c486c706441498073080d0d5e039840d08ee118a0afc19102bd08ae1a9822b0d6606840f5863c84570d4c1aa845b0d95084e03f829b03b7002402f417182e21ab2003c00700261b2422a810d844a09e2003c5cf000e042e359835f0d9103c6004818b0219001e15286ad05a6173c1a980090b56042c36180f100e61b241ab8359024e1b2c0ca826d000e1abc35d848d03b60e74104410d8b821ada078c10b0d860a24078410b8bae03c6365859b0d91017612a86bc80131b1400486b300ba1b0c07882870d8e042c35d86ad03760424281807306520d8c0b040f180ba1b0c078810d0d76041c08586ad0a061b1c36280a708320ff4115410d80ba1b0c039810d04261ab21b1c059041608340d086b684270024359805d0d8601cc0c98006839b1f341f9814189361af2086c353021a1afc0a08685039a07de12f86c8839b043435f805d053e09e20a0c1cd0012050435941cd8d7a017436180f102a3126c1f283ee825b091c230410d8d5a1b1402e86c3049a0a140398329021a106408dc3e7055d017602e86c8821b0024359863f025a0d8a02ec1f70d0a002435985ab00ba1adc0c3807102190176130805d00b2121408cc119057104360fb868504c2043436381510b5d043635681090d5e042c35d80090d6606ec08687930235054614886510d7d046e00486b303ee1a1418786b1023609840a2815106a61ae435b8213090a07341b845af81e2031c1ae86ad00121acc2e38503020e16bc35d45c781e2029a0fbc1f70d76041c35685030b8e0d7421245c78d9207dc35d810b0d8e1ab4083850300d6171c33686bf0ca2002435980f102a61ac42e680c68ca30a5414686cb0ca21b022e6c0090d6606340c385cc8cdb07dc35d81070d5e01ac08586c70d5a0024359829102aa09b4330c6b7031a1ad40a985e182d21ac22e3c2450d7a008c2f085c683ef07dc3564651844a166a0fbc0090d6606ec07880ab00121acc0dd819301e2105c06181550d6e07dc24245cd8d6a05a435b412f825e059a1b1c1bb0d7504b60788107025a1ab211ac65f0d7508ce1af814a825b140c05340098d5a04b41198008825b052400c8009025a12c4364412d8ff61afc0a4801100b2002401e86310d6a04b40a780f10d960a4c0c88363048a098436180730c6508ce11a83530d920d6c1af86cb0d7e0a4c35e81b904661b0c13085cc84670a4c10f8073048e19b411986bb08ea041c085835d0a061714363423580b2052c0a78011003206e401e82350d91193e14986ca846b12c413086c50d7a1afc361863f0ed618a2004c009029e1ab435c81c10cc1002600486ac806f01ac32740098d920d6c365835f0d7e0a4c34280090d0a01640a481210d62055c35b81a10d0a1ae40ab86b704221982004c6bf0d960d4c07881b90156106423b8235046e00dc00480ad032e064432886ba8b3b167418883e308e91986364868500d619bc0dc814f06a60d7c1ad86610d7d19be364868500d61aec2d588330d96065c33686bf06be052c32686c7052a07f2336c197052607f2330c6cb0526193a32dc6850f0a195a328c6610d6919060c481970d6e1b2c040880288c70d4c23145cd80fe03d401e86bd0022087c0a583530b9a02aa31cc25d0c821d4a003c10103761f3405687e9000e051230cc35b0d91141603e868501021b0c0a986b30a0a18e40a545bd8f2202aa282c07d0d0a054c35985bd0d7e14140a545bd80fa1a1404086c300c2058a282c06100fa1a1404086c3003203d402d8243048a1b1430c832907de0fd41f987bd07be063c05585bd0d7606e410585048c7316ac14282870d7e193436345e782061ab22ebc6ad01ea05c413086c882e31af403f803d02e2123435886bf02a214ec35c86b708ea123c1ae86390d75123601886b102a21adc35686b901ea1b2408d86bd0026166c36581950bce1b0c247848d0d760d4c0dd85d70289179e35680f50d8a01cc12983290512179a258c25f06be12c4121446b83a2034606d80d0831f063c3e64469830e11ac35b442d8cd201cc14184690d6e18ec21687cd01ee03e435d86c707021942234c65b00fa1b140398283065211a424183df106a045a31dc185030e062c35a86b30c761b2a335c3810d6d) (q (ReplayFast.packedGroup 6 0x14602886c6800f01a435980110d0a05540034069800e01c400886850012020c36187830d82024c35f828b0446055c03486b10d721b2c289854503160d4c35d86ad020216a2049c0830d86002426b40838d92001c041835b0ca5020e04186bf000e0664004866b0296034402f408386be02ec00485ba800f004434286b70d92001c04186c301261acc1af80ac8127076c04986b5023e063404186c300e61adc0038281054a0a9c36386cb0bce102c220815e8127004434281530125020e35b81a10d92001c14c825b0106029201bc47707ee191a003c1db0d7e001c1408011006e1a12052c5ab042a1ae2003c1a1014a001c35f80090476017a003c0070d660d4c06140a5800e1acc1a980a50d7e030e1aa83750d9502961a980070d6602943618009053e017c15280c3054e1b2a061c6c70d820a0c039820b032a199c35d81050816030c0a181f8814b002403486cb06aa0292003c3530a2604c400386c3090a07ac0c0400786a604c435a800906ea1b2c02f80070d7e004434280c704561b1a003c0110d0a02b4003401180221b22074c07f0c71024e2f086b68023004407486cb01261afc12f810d0b35024e04986b70c761ab400886c300e61b1414280f5049a18ca074c0930d6e0044331409381d2024c36540e980221b0c004821901d21afc21686c081271af403e80f1007a004c04986bf096203b2049c0110d861b14129828900e61ab407a822f085a087c3d5809305b903c635e80110d86097c35f824f085a1b1c12586c081271b0415080f0802300440b886b68023004403486cb04c201fc01e80130962024a008c63b00e201a436586ad04261b1c14a80f50d7e115400883eb0d7a14ec10f86b3046e0d4c0ae81fc81db123435940e985461702068c6cb05461b0415486c70cd2088c039828102521ad40c285e70f5502b605682a70d9202ee0898232815b076c0a780810d86001635c81b903821ab400286ba8127175c3594069815a01fc34280930d6e1b2414e882100d102b614e81da81271b2414e85ab01020ddc04980830d720854242409386b61acc0b88685048a1af401186b900d6191c06881530d61020e18182b880a3002419a805080d3055435940518d0a1adc02880530502055435980690d76083432d81b901060c840b0811706f60004215836106b60fcc35f82510c8d020e0dc820d00a60a0400485ab063e020c1d882eb057e140c35780ab0256104420b87af0186032407e81d102ce1ad2041c5ab012501a634281550d6616ac0418069012716c4360828b0d7e0d84326814a80d3002428186af00d2074432f820881070024158406980a6177c17585d10849000e00480030d7e042c357806905220a2c14286c70d821b0c15885b080d3020c36380930d5a01a4042860681270024030807300be0a6c3614083815a1acc00a8093010620dc0744083810a1ab404981030105024e05686b30372000c185810b0d5e024c00a85bf029902b635680ad037603b435d40ad80061afc05d86cb06aa1ab40818069010a02b2076c1450d6e00240dc80ed0d7102ee356810300d2021405d879c828b1ab40818069010a1722085c1510d6e01c40a2810b06f21b2a0a8c10b0d961ab400186bf00d2002405d814500be0204361828504d9051608586cb0d5a03ec00186bf00d20a04151829d081a1b043618477044619a4118410b80061afc0a286b306aa1ab4042800902a2042c030807300e203a402f86c30d6e06ec14d82970d761ae436386c10422080417b410b828a1acc085865d0d6d042e35681450d66042c35c81bb0d76054400480ec8217000c08586be82a3000c35f8293028a1acc1aa86ad01f601a404281b9015b02b4074c0030d7e1ab4042800900c201cc02f86c305360a5c36380e90d81051605c8145002a05440a641458d92051403980710d861adc0b8806b0d090516364835b02d2000c35f86cb02170a4c35680fb010a020e03480ac800f0a6436140038d5a000c04186b30d7206ec35d81b90012001c35b80ed8422081a003c00702aa1a12041c1690005001e041823d002e003c003803d00b61db416182d8815305243594083802e020c12180a903261b0a054c6ad01ea02a434280730d5a0214053835d07ea0502054c017010607dc12140838d5a01a40428281054a0a6436386c3020601cc3ce40038d5a01a4042800305020a9414c86c70d86040c0764003801e020c00186c30152121c34240a981521adc00b80830486055408540a980061b0c00484ec8007005c041824306a601a403981ad0d8e1b140038685032e02a412c86b7082e0d740c883e907ea1acc01c80030289065e054835d07ea065a0d6c0730d5a01a40428103050e02b20cbc0710281064e12d86c88323005400481910325020e041868501520d741fa819700a2064a041c0a908320f9c12e86c30d8a020c35b8193043219920cbc6c904b6050436140a98d5a021405441938d5a01a4042800900be018407a80ac832303dc2ec86ca82d300542f8415d837205320a8c1ad0bd102ee004806100e6017c14e86c280d301a400a814900d202ec3658197046902ee03480150c32052a034c6b3032a1b2c1bc86b3031a1ad400a8167032a1b2c15186c105521b1c0a886c3031a1ad40c986bb010a07440ee86af05da01a421180bb04d21af20a8c1950d96002414e84688227) (ReplayFast.packedGroup 6 0x159405640b983de0b6c2da82c3015b176c1a740a3802e004c05140ab82a206da043c0b5016e00bc051407b8b9e16d2020c2bd0082019e1e983d10665010600181eb07a2010403380bb0a92156417282b30a81019e02b81e7061607bc0f5806680d702e421540678a12136c29385510a92031c15d80bd05de111c249404187a60f4419b402d8c4e13fa012c0c30a9e1364064400387a60f440018336803b131c04d850c801b15442a480c70191000e02a800301020f4c1e88333062e017a001c1e700ae07bc02a80d50006003437f81b90e1a0c84387802d003a01043468025020202ac3218416804b00943874041815e1bbc038808702c100b60c481870e220704385401d83ce015c0f7805501aa000c00686ff03720f4c1e8801d0d1a02bc19986090dde010438886d504ea019c0a0401d83ce015c0f7805501aa000c006870d003a009638881c102aa1c2a00ec1e700ae07bc02a80d500061822006c1e700ae07bc02a80d500061c3419081eb04061c4438781eb07a202b4006868d08aa02bc37f801d005a040436a845d08bd00360ab81550e0e1e14385400387a60f44199802500061b9400183d1001a02da001c3210632009400181e703d603cc035807b0da610d420887bb0fae10ac08b80dd0dc205ac0ba86df0dae047408640dd82ae083436b86e70a8a055436d407b86320c5c03d805e81731eec21a4003804a0c8400180fb01720d7421a80dc81f7009421587bb086a0f44345800d0da502e61908025000602e406ec0f301ba045403886d302f21c0a05cc43f012e009418c832107a203ec0598105001a02e40f381eb08ba045403886e102d61b7c086c13b040a1b9a082c0fb012e02e4190810508ba045403886e102d605d436f811d0dad041604b80b307a20036086877e8007054c21a87bb06ba10ac0068003015e1a1c0b9817b0d2604743474003800605cc0bd86f5023a1bc2006c10502a603ec044800d015e05340388114801b1a1c13a817b0d521a3c00686a4829b02e422e827502f61bec378800d0df1041608280af000605e437b41058d0e05e434b40258642053406f80f3020a117c2158025003e1eec21a81538dda02bc34540a5814a136a0a6c705028b10d43dd842b0209050637f87130e1a0ebc38a40c98b4a15ea062c3a1076d01160328044814b07cc2634091857e0c4c16c408589a60b8426a4069837e13da02bc3d3014a05140a0805700d209fc024831d0636017a034c3b1057e096c16d405783ce07bc0a0814506260c74052859107a60afc17583cd029a02440ec827506a20d2c09a8175027205bc1cc8375048a0ec40dc80c505b612a41b2808500ae07c40e0815300d204f429640698a5a03cc06480690d4d054e3b9853c80af054c02b813d01930dfc34c40578d1201ac06483ef0f7a015c31f86cc819300e401186e880af03cc3de80570c7e032436881d30d9d054e355813d0dd502461d884b7012202cc2cf82da829b0f4c1e683d106a210ec13f411389f616042fc8570814b05140f381ef02820ec415f83d305b6044c0ec8225029a0e64052414d853e0afc1e682fa82270c741d883cd0122044c113833f0b9d031617d80c4828b050415f84aa828307bc0f381eb028a148c1e883d3028205320a2c1eb0aae07bc1e9814503e6054c189814c82a70be405c87730ec617ca0a2c1eb03ce07bc0a285090222131a0a2c3d307a2145c0a0c14104520c4c19882b302890546267809b0a5505362c0811109f5051615f82d6820b03cc082414184e20b12099c3db098504b6142812c82570bf4137412980c618da089c3c50b290436181858e821700cc3bc410580ca0c52081c30304ed03f618182b304ed03de0f6881e81e3051c099401187b60c140f68473002103b62be80bd09f9034617f827104f9031e2a4809b09b503162e981c48187151c05dc1cb0a6102b63b381ce815303d408a40a58a221842049c08b01a501a6014806501be1084062405d858208fc16d405587a20f4c32240518aee014402a82bd0ad101561d0857905ca16442af4051874215e41d18515077212bc222833f00a215a41c28097013613bc05981ef093a16443bf40518602165c04b881d0a650086159876080230f6c0f682168013027c2244007811618b2002c07308fd000e00180110d0a001435981870cc10016001805500221a1400480070d76062432086b70d8600140104007800601540344003800e1adc008868502aa1acc00386b700060044342805d0cad001e00180510d7e001c02d800901ee1b2c21b86c880a31ab4008828505260a4436180510d950176090814b0d9216641ad864f0d7d000e001805d0d6601a632f86ad000e01840088685029e1e1435881570d6e1b24040835f0d86058c35f405d8d5a001c03080110d0a055435b80810d8603d41f283ef00d2001a001c6ad000e018400886850d76040400180928043004434287850d62008400386ad01021b0c08080610c621ad40c783f300b9000e00180110d0a055c0aa80a50d62048435940a580221a140aa80a880071aec05286b303721ab4080800700c20f943e684270f7602b43568101000e018400886850006002436180810d6e0da410681f50d5e11ac32540ad8022001434240a58d5a1aec080800700c20044342815501271adc04081cd0d85020e193831080d3018400881410d09))) (q (ReplayFast.packedGroup 6 0x2b40458117001216b42ad8297009e0c24006836f0976002c3d6400d809e00f422481ef015a022c08b80d1027204dc004855b0692003407185b1044a0b72006c55b03de02b4224808b0b5a0a5c1b8800b02fe003408c83b503be02e2006c3c70bea1df2005c19f0c42003408c810707b603dc005403d83de1124056808b00960066254834e80270e5c1cc809480170f1c00581250ac6004c01e801900ea02c200cc013007a04940ad82cf032a158c1e38019033604cc0e18167051e05b4038811f01d61e92099c267016302c40de824904d5049600c8148801720043fd8499056e002a01ec77f007a01fc0764121874e17ea08ec2b10b5904361cd838f0219045e09c8137003500fe2c9803e81f30b54169812481e30a0c21840d7875603e2067c48502fd03260b280d68013184c004808680db01b42d34087869a006c09c83508023004415e8086817b12142d6404b83da012a05dc0bb0191013602680208143186c199404b8142012a052c4130865021e04380bd01de033c1e980a48187005c06140d7868e03c2060c0d7018101061b68040821f0b942fb410d828e071a043c1c9010d03be05a80ef016d03c60d580f0820b02e400d839b047e0b7a080c1310eed03fe24282f504f503ee29b855303e6145a07cc3d7078103be017875881db0f2c13f40eb81ea056205cc5eb0172006a048c3b10121028e051851a81c70acc2d640a381460e8c0d18307105220c427d40a387460edc25784450145018e03180e280770cfc01d4083850e020a071c02908f5037607f830c800b03e4002408381f2020a06ac3d102f9033e1ed83368193079c00b800f035e033c02f40c78ade0b8c2bf404180820d9a062c01b09520b9a061c2c30762181201dc341007501060208262817b02d405b802f090d02ee0ff805e81730b041a240ad809e0c2407540a587b6086a008c0110265028e2c68097089102760f7804f030502661b783bf079e12b2042c3c7070617b2040c02f007901062898081008211f2040c1210062052403dc3b105b616d41c9805787360156173860280a316d41a5404586de1dba020c4b106be00640a5403f814a134201dc07b0ec500b601d805e803b1dac21a400d81020ae2001c01d00aa000c020801d0146003200ec00d003a04441e880bb001a07bc1e981e700a2122401f802d08ca131c0ce820f03e61342016c02d05760f4405d81ef03ce01442678445034a204409a834f067204fc26283a509e900fe27284cb007e12f2016c00d00ae07bc1e881e700a200b426684eb017612fc01fc1f3037e10542338822805b0074088800c803b015c00181ef07a20f4c0f380510912003400e85750a5e13a42b3861f0886113c0df80bb0a1d00761e984890a6e0f4400e84e309e20aec01680bb09822074221844f037d00b60d2809d013202ec26083a503e606fc2288415088a115c09f84670366075419e833b071610f425c820e803b0f4405e801d0ad602ec285862508b210540df401d817a0aec04d861f021e110c22584910806101425082ef09460b2c1468029008a0c4424a83f8801b000c02b81ef03ce07ac1e9800d0a42152c26a80bd0912150c30f84430896124420184a10946099c01f827c801b003402b81eb0aa1003600681eb07a612242a4400d800607ac0f781e707a20034170801d005a009425a8084805b12d428e4025817a187c19280ef0885007602081eb0ab100360f581ef00ae079c02082c707a60f4400680bb004a1492006c01d058e003200ec4c9003a00b4245857a80d307cc23c81be80a307ac02080510ab2000c020805100d2028e088858280d3014402ac1ef008213e2028c3d106d61d9a020c051008201540018581103a103c259874880a30f4c244806900a2044402a805103de14e4020881d081e12cc26e8591018a1392043c0b5010e0054161808d065e15b2034c1eb00a201541e984890a721522028c0030082015402b881d081e12cc0288069017a15742c880c50ae901a602a8041103a103c259800303de137c2c880c509e1014600181ef00a201a4279405180aa01040d2805700a220a2034c05500822074225840301c600fc02a8041103a110c0d2849107a609f413382f1105101060f380030a6a028c0f781e700d2015405682e3008102b60f781e705920102051c06903ce01540f585390a3d01a61e9848880cf0db42db4055812e000c0f783d305a2044a020c1110995007604b84c901360b4428f400380ae07bc001804100d2007402a80ad07a20f4c04b83010172028c2c78066814707cc05184af0b1102e604b83010ae6026c27e40ad803a010402a81f3034e01a402b81ef015a06d422187e101da18d2056c01d00aa069c2c581b480ab00740f3806900aa14fc1d185b880ab079c0f780970602054200ec05503ce07ac0f780570a0e0f441e9801c80d3015402b81ef03ce07ac1e983d100d2141c00ec01d015a0cca00ec09706020072056c30b034a131c28a80bd103a110c24887e105de075c15d82bd093d01a6020805703de02b40f9849701720674107846706d6105403440b983e6028c23288228147069c2228457036a18d404b80bd0602028a056c1e70a79028e04d856880cf139c17284e080ab015403383d307a20cdc18b80a3016601fc02f40a380ce0c5c1e983d1076207bc1e682bd0b1e028c05c8243067e) (q (ReplayFast.packedGroup 6 0x4007800d06aa168a022c131029e144c01980d50051010e14c829f0bf9007e00d8580802b007c00a401182420042020c0d7002100fe0228010807b007c28c4039803e121201bc1cb002100d61de801080670eac0084031803e080a017c36b002100b61b7801080570f0c008402987820042013c01f0aad009600f8554800b001400840238022011400881210022008c14f8531079e09da011c7430e8a00643a040218bc6004200fc5290021007634a873304ae158a00dc2ad0ac500661248562802f0b842b140118022161a00ac19d0a11004618380110012044a008c0a3002212bc2228307001213ec2b8801501220c1c00480a30762007400884af088a0ecc00c8135002e0d3c1b880c30035007618380090b22158c27d810f0ae1005600a802303520f1c087809b0ac606dc02680fd004204d41d8801f018a183c024801d025602ea00ec01d069d008e0f381a9026e05942ff81e10201007e1cb8056803b0e5c015401b8682021a00cc8110155005600a833f03520f1c2888054802b04dc0644011860e004400a4017869e0e5c1c8839901fa19242f74015876e0e842c2401180220edc1cf801500ba00641208017067e14441ce808507920f2c05080be802f0e4c1cb82c305a614441a1801680330edc1cf805d0022005431782dd0c3a16d418c851100f6045c08680c9040900561dc83b3002a06c2008c01107720edc1d083b30362031c00ac3b1047a005200bc3ad020900560208066800b0dbc00240138606129a008c1c90021003e35081550e75003631186a0800f000c0c1400580a200143b1834a800b08f411c823b0ede1d9c1e883c9075202641ec849706160b4c1a8813501f2072c3158007063e177408484a5000a025c0578033021606bc2b0809f0672099415586010a3203ec24f803f022206dc221844b08120cac2a682bb004a0e2427f4005816600c4002834a800f08ec18e802d063a08ec13282b500bd001608480130035000605a8701000e1c8c30a8005002e0234047808b0e120034000800f0e4e00542298034802b0a6412d8126801f0004348800501161c24390845300dd0006002800f000e1c8c000808b0c2e1dc4081400f800a023400b800f002a001c39186150ea60cfc05c400d811e023400b80070e461c843948615048a094c00e4005800a000400c8691005e0b32003c701003e1b6411787210002185416e83130632000c003832d0e120034393401f845e001400083210e020b74189831901260514384401d8e4e1cb414c8126800b1c8400e8727000a1b64072870901e6000419080db00e6045421783e70e52040c12982af05121074397401d800a1b64072870901ce036c000870101120c8430a82750e4a0cb439582ed051a0372002c72100ca1c0401480db1086036c000832107be02a2000c001003a09d400e8005003e1a44130872c803f0014122813d0db100063928721003a0014122800104b609843918691004600dc0fd40018e52000401780330b9500063808725003e0014122801d04ba1c8c0fd847506ba03d40538001000a09140fd8471072a1c84110822c803f1c040028245060e1a44013803507de1ef421a801e806b1a4409485d50b9605dc36c40278e42008c002824501b6018c36c80e50e12114c323401d8e421ca43938005048a007439582870646020c03983e309060aba00ec7010e4e1ca41948073000a091400e80270e12022c08485e5008e034a013c727000a0064348800d0e46097c396401d81ea1c9c39480db089a10a41fd80430db203940358708803300d405b400d803a04b2002c005001a1c84394869104ae16cc09e86d9003205dc08b871d043a01b200cc005003200ec1394005804e0ecc3948721000a1d743938253001a1a4403783f507c20ca417440278766001401380810d21009e39587290e42008c12b832507da191a00fc3870e1100660468615067e17aa006c081000b1c8400286d900f21c740278026800b1c8400c86910e52007c01e864707ee0f9c1f883fb001a1c9c194800500b2010c07885c3009500663948005007a0034393806100b201dc36c83290e4200e406d80e101be1bcc38480190126011e39282eb05060294134403980ee1b6400687270e421ca4194803d00c2010c1ff840107be0f9c15780530899009e03b86910e4600f4030802300720fbc006872708de04b2002c00d0e4e1cac193872b00921b640068727050e00f40308027000a10ca013c00d0e4e0a1c038869100fa1c740c481850e3e1c6c02d848107f6018401387170246059c0ee8075008d01c60068727050e00f4030807102360fda03ac0df0e1101c601e812880b700f4006872700c20aba027c00d0e4e0e04397872d06b20df2025c6f300321c9201ec72d007a016c21b872f0e42003439382550d2201f41c0871c807b00343938723048e1c8200cc0db01be1c2404582f2801b01fc05b400b818200260f7804f001202b400581e90e9e18340768167019d002e004800b001a0f2422481ef015a022c0278019022e03442ad81e503be17d42804019889207bc056808b007a078c00c403d813a07bc056800d0792002406680ff025d00361c6834f001a11240f780ad0116013c08b80d10ab600f42fa80d8807b11240f780ad0116045c30983bb0012032c08e83dc801b0024005c0bd02fd002601e844903de) (ReplayFast.packedGroup 3 0x5000e0c0c00580030001001e003800d005e00240128581022213dc008800d005e00242c0801b001e005c012819d007a00c439e80390e8d000600083d4802300040f4400f860e15ba004c027001213ec0008007033a044428d80690b02004c29e400180020036002803b0695000601a8000800f00dc000c03f01de00440008025007e067439b80070e6a0a7c00e877f01d209e2003c0190e65000602280010286001c0158033002a1ce2003c00d005a1dfc003830f0046008400f400d86ea182c2ea80010286003c0068029005a0072014c0150066010401483cf0702008c12d8042801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15775 : (runProg 6 (evenMask 217) (s15775,get4 s15775 0) p15775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h46 h52 h54 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u3 := (R (R (R (R Z4717 u53 53) u63 63) u117 117) u127 127)
  have u67 := (R (R (R (R Z4718 u53 53) u63 63) u117 117) u127 127)
  have u5 := (R (R (R (R Z4719 u53 53) u63 63) u117 117) u127 127)
  have u69 := (R (R (R (R Z4720 u53 53) u63 63) u117 117) u127 127)
  have u86 := (R (R (R (R (R Z5309 u22 22) u53 53) u63 63) u117 117) u127 127)
  have u26 := (R (R (R (R (R Z5414 u53 53) u63 63) u90 90) u117 117) u127 127)
  have u102 := (R (R (R (R (R Z5749 u38 38) u53 53) u63 63) u117 117) u127 127)
  have u114 := (R (R (R (R (R Z5859 u50 50) u53 53) u63 63) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s15775 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1600 u87 87),Z3380,Z6356⟩,⟨(R u71 Z370 71),Z1977,Z3690,Z6708⟩,⟨(R u7 Z722 7),(R u126 Z2386 126),Z5423,(R (R Z7217 u28 28) u75 75)⟩,⟨(R (R u86 Z1127 86) u118 118),(R u56 Z2888 56),(R (R (R (R Z5849 u53 53) u63 63) u117 117) u127 127),(R (R u86 Z1127 86) u118 118)⟩⟩,⟨⟨(R u1 Z38 1),(R u1 Z1666 1),Z3446,(R Z6436 u108 108)⟩,⟨(R u76 Z477 76),(R u71 Z2018 71),Z3763,(R Z6847 u28 28)⟩,⟨(R u65 Z840 65),Z2454,Z5514,(R (R Z7589 u28 28) u98 98)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R u57 Z3020 57),Z6012,(R (R (R Z1233 u84 84) u87 87) u120 120)⟩⟩,⟨⟨(R (R Z268 u5 5) u22 22),(R u107 Z1808 107),Z3524,Z6508⟩,⟨Z618,(R u121 (R u107 Z2123 107) 121),Z4959,Z6895⟩,⟨(R u20 Z924 20),(R u121 (R u114 Z2541 114) 121),(R (R Z5597 u63 63) u127 127),(R (R Z7743 u28 28) u98 98)⟩,⟨Z1372,(R (R Z3120 u108 108) u122 122),Z6100,Z1372⟩⟩,⟨⟨Z334,Z1863,Z3613,(R Z6588 u108 108)⟩,⟨(R u16 Z663 16),Z2253,(R (R Z5001 u63 63) u127 127),(R Z6988 u108 108)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u53 53),Z2658,(R (R Z5692 u63 63) u127 127),(R (R (R Z1047 u5 5) u22 22) u53 53)⟩,⟨Z1495,Z3319,(R Z6224 u75 75),Z1495⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1605 u87 87) u127 127),Z3386,Z6376⟩,⟨(R u1 Z398 1),(R u7 Z1987 7),Z3713,(R Z6729 u52 52)⟩,⟨(R u71 Z746 71),(R u126 (R u102 Z2394 102) 126),(R (R Z5442 u63 63) u127 127),(R Z7322 u28 28)⟩,⟨(R u7 Z1137 7),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5956,(R u7 Z1137 7)⟩⟩,⟨⟨(R u1 Z42 1),(R u65 Z1701 65),Z3470,Z6452⟩,⟨(R (R (R Z517 u3 3) u12 12) u43 43),(R u71 Z2023 71),Z3835,(R Z6870 u108 108)⟩,⟨(R u65 Z849 65),(R u16 Z2472 16),(R (R Z5531 u63 63) u127 127),(R (R Z7593 u28 28) u108 108)⟩,⟨(R u121 Z1274 121),(R u121 (R u107 Z3047 107) 121),Z6028,(R u121 Z1274 121)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z1820,Z3568,(R Z6528 u52 52)⟩,⟨(R Z625 u5 5),(R (R Z2159 u46 46) u58 58),Z4966,(R Z6899 u52 52)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u114 Z2590 114),(R (R Z5616 u63 63) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u76 Z1426 76),(R u126 Z3195 126),Z6148,(R u76 Z1426 76)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1893 u5 5) u38 38),Z3620,(R Z6620 u98 98)⟩,⟨(R Z701 u80 80),(R (R Z2267 u12 12) u43 43),Z5029,(R (R Z7014 u52 52) u98 98)⟩,⟨(R u86 Z1103 86),Z2665,(R (R Z5767 u63 63) u127 127),(R u86 Z1103 86)⟩,⟨(R u126 Z1536 126),Z3326,Z6244,(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1637,Z3424,Z6404⟩,⟨(R u65 Z430 65),(R u7 Z1995 7),Z3733,(R Z6808 u28 28)⟩,⟨(R u16 Z774 16),(R (R Z2426 u43 43) u63 63),Z5483,(R Z7366 u108 108)⟩,⟨(R u7 Z1145 7),(R u121 Z2958 121),Z5976,(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1787 u3 3) u43 43),Z3501,Z6468⟩,⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R u102 Z2058 102),Z3861,Z6887⟩,⟨(R u65 Z856 65),(R Z2501 u108 108),(R (R Z5562 u53 53) u117 117),(R Z7603 u52 52)⟩,⟨(R u121 Z1280 121),(R u121 (R u107 Z3060 107) 121),Z6048,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z306 7),Z1827,Z3574,(R Z6548 u28 28)⟩,⟨(R Z646 u69 69),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R Z4978 u63 63) u127 127),(R Z6908 u75 75)⟩,⟨(R u20 Z971 20),(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),(R (R Z5631 u63 63) u127 127),(R u20 Z971 20)⟩,⟨Z1447,(R u126 Z3203 126),(R Z6188 u75 75),Z1447⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R u102 Z1902 102),Z3644,Z6644⟩,⟨Z705,(R (R Z2320 u46 46) u61 61),Z5037,(R Z7091 u108 108)⟩,⟨(R u86 Z1108 86),(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5785 u53 53) u63 63) u117 117) u127 127),(R u86 Z1108 86)⟩,⟨Z1553,Z3352,Z6260,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1656 u80 80),Z3430,(R Z6420 u98 98)⟩,⟨(R u26 Z450 26),(R u71 Z2010 71),Z3754,(R Z6837 u52 52)⟩,⟨Z811,(R u107 Z2434 107),(R (R Z5502 u63 63) u127 127),(R (R Z7529 u28 28) u52 52)⟩,⟨Z1182,(R u121 Z2962 121),Z5996,Z1182⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u107 Z1793 107),Z3517,(R Z6488 u52 52)⟩,⟨Z599,(R Z2081 u120 120),Z3875,(R Z6891 u28 28)⟩,⟨(R u114 (R u86 Z909 86) 114),Z2507,(R (R Z5577 u53 53) u117 117),(R (R Z7695 u28 28) u52 52)⟩,⟨Z1341,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6068,Z1341⟩⟩,⟨⟨(R u71 Z320 71),Z1836,Z3593,(R Z6572 u98 98)⟩,⟨(R Z651 u69 69),(R (R u107 (R Z2238 u75 75) 107) u108 108),Z4989,(R Z6961 u28 28)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z2645,(R (R Z5652 u63 63) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u126 Z3303 126),(R (R Z6204 u75 75) u98 98),(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R u102 (R Z1973 u98 98) 102) u118 118),Z3661,Z6664⟩,⟨(R u16 (R u7 Z714 7) 16),Z2344,(R (R Z5052 u53 53) u117 117),(R (R Z7148 u98 98) u108 108)⟩,⟨(R u86 Z1116 86),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z5831 u63 63) u127 127),(R u86 Z1116 86)⟩,⟨(R Z1578 u63 63),Z3372,Z6284,(R Z1578 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1601 u87 87) u127 127),Z3382,Z6360⟩,⟨(R Z386 u80 80),(R u7 Z1981 7),Z3692,(R Z6712 u52 52)⟩,⟨(R u7 Z723 7),(R u126 (R u102 Z2388 102) 126),Z5426,(R (R Z7244 u75 75) u108 108)⟩,⟨(R (R u86 Z1128 86) u118 118),(R u57 Z2940 57),(R (R Z5852 u63 63) u127 127),(R (R u86 Z1128 86) u118 118)⟩⟩,⟨⟨(R u1 Z39 1),(R u1 Z1672 1),Z3449,Z6440⟩,⟨(R Z491 u90 90),(R u71 Z2019 71),Z3823,(R Z6854 u52 52)⟩,⟨(R u65 Z843 65),Z2459,(R (R Z5517 u53 53) u117 117),(R Z7590 u28 28)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z3022 57),(R Z6016 u108 108),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R Z1814 u67 67),Z3563,Z6512⟩,⟨(R Z620 u5 5),(R u121 (R u107 Z2125 107) 121),Z4961,Z6896⟩,⟨(R u20 Z926 20),(R u121 (R u114 Z2542 114) 121),Z5610,(R Z7749 u28 28)⟩,⟨(R Z1390 u75 75),(R (R Z3121 u108 108) u122 122),Z6108,(R Z1390 u75 75)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1868 u98 98) u108 108),Z3614,Z6592⟩,⟨(R (R Z677 u30 30) u46 46),Z2254,Z5014,(R Z6990 u52 52)⟩,⟨(R (R Z1049 u5 5) u53 53),Z2660,(R (R (R (R Z5704 u53 53) u63 63) u117 117) u127 127),(R (R Z1049 u5 5) u53 53)⟩,⟨Z1496,Z3321,(R (R Z6228 u52 52) u75 75),Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1606,Z3388,Z6380⟩,⟨(R u65 Z418 65),(R u7 Z1990 7),Z3715,(R (R Z6760 u75 75) u108 108)⟩,⟨(R u71 Z751 71),Z2401,Z5466,(R Z7328 u108 108)⟩,⟨(R u7 Z1139 7),(R u121 Z2954 121),Z5960,(R u7 Z1139 7)⟩⟩,⟨⟨(R u1 Z45 1),(R u65 Z1704 65),Z3471,(R Z6456 u28 28)⟩,⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z2030,Z3854,(R Z6883 u52 52)⟩,⟨(R u65 Z851 65),(R (R Z2475 u46 46) u64 64),(R (R Z5547 u53 53) u117 117),(R Z7594 u28 28)⟩,⟨(R u121 Z1276 121),(R u121 Z3048 121),Z6032,(R u121 Z1276 121)⟩⟩,⟨⟨(R u102 Z291 102),Z1822,Z3569,Z6532⟩,⟨Z628,(R (R Z2161 u46 46) u58 58),Z4969,Z6900⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),Z5625,(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u76 Z1430 76),(R u126 Z3198 126),(R Z6172 u75 75),(R u76 Z1430 76)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z1894 u5 5) u38 38) u53 53),Z3632,(R Z6628 u98 98)⟩,⟨(R Z702 u80 80),Z2295,Z5031,(R Z7036 u52 52)⟩,⟨(R u86 Z1104 86),(R u114 Z2694 114),Z5769,(R u86 Z1104 86)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z3328,Z6248,(R u126 (R u86 Z1541 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1643,Z3425,Z6408⟩,⟨(R u65 Z431 65),(R u7 Z1996 7),Z3737,(R Z6825 u108 108)⟩,⟨(R u16 (R Z779 u12 12) 16),(R u107 Z2428 107),(R (R Z5484 u53 53) u117 117),(R Z7384 u108 108)⟩,⟨(R u7 Z1146 7),(R u121 Z2959 121),Z5980,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1788 u3 3),Z3503,Z6472⟩,⟨(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R u102 Z2067 102),Z3864,Z6888⟩,⟨Z859,(R (R Z2503 u80 80) u108 108),(R (R Z5565 u63 63) u127 127),(R (R Z7689 u28 28) u98 98)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3071,Z6052,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z1829,Z3575,(R Z6552 u28 28)⟩,⟨(R Z647 u69 69),(R u107 Z2226 107),Z4979,(R (R Z6913 u75 75) u108 108)⟩,⟨(R u20 Z973 20),Z2613,(R (R Z5637 u63 63) u127 127),(R u20 Z973 20)⟩,⟨Z1461,(R u126 Z3209 126),(R Z6192 u75 75),Z1461⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z1923 u69 69) u117 117),Z3645,(R Z6648 u52 52)⟩,⟨(R u16 (R u7 Z707 7) 16),Z2336,(R (R Z5041 u63 63) u127 127),(R Z7097 u28 28)⟩,⟨(R u86 Z1110 86),Z2825,(R (R Z5788 u63 63) u127 127),(R u86 Z1110 86)⟩,⟨Z1554,Z3353,(R Z6264 u98 98),Z1554⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1658 u80 80),Z3441,Z6424⟩,⟨(R u26 Z459 26),(R u71 Z2012 71),Z3756,(R Z6841 u28 28)⟩,⟨(R u1 Z814 1),(R u107 Z2438 107),(R (R (R (R Z5505 u53 53) u63 63) u117 117) u127 127),(R Z7568 u28 28)⟩,⟨(R u20 Z1187 20),(R u121 Z2963 121),(R Z6000 u98 98),(R u20 Z1187 20)⟩⟩,⟨⟨(R u76 Z185 76),(R u107 Z1796 107),Z3519,Z6492⟩,⟨Z606,(R u57 Z2089 57),Z3881,Z6892⟩,⟨Z917,(R u57 Z2521 57),(R (R Z5580 u63 63) u127 127),(R Z7696 u28 28)⟩,⟨Z1358,Z3102,Z6076,Z1358⟩⟩,⟨⟨(R u71 Z322 71),Z1850,Z3609,Z6576⟩,⟨Z652,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R Z4990 u63 63) u127 127),(R Z6967 u108 108)⟩,⟨Z1023,Z2646,(R (R Z5671 u63 63) u127 127),Z1023⟩,⟨Z1485,(R u126 Z3306 126),(R Z6208 u75 75),Z1485⟩⟩,⟨⟨(R u71 Z364 71),(R (R u102 Z1974 102) u118 118),Z3663,Z6672⟩,⟨(R u7 Z716 7),Z2346,(R (R (R (R Z5053 u53 53) u63 63) u117 117) u127 127),(R Z7159 u108 108)⟩,⟨(R u86 Z1119 86),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R (R Z5834 u53 53) u63 63) u117 117) u127 127),(R u86 Z1119 86)⟩,⟨(R Z1579 u63 63),Z3373,(R Z6288 u52 52),(R Z1579 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1603 u87 87) u127 127),Z3384,(R Z6364 u28 28)⟩,⟨Z387,(R u7 Z1984 7),Z3696,Z6713⟩,⟨(R u7 Z725 7),(R u126 Z2390 126),(R (R Z5427 u53 53) u117 117),(R (R (R Z7253 u28 28) u75 75) u108 108)⟩,⟨(R u7 Z1132 7),(R u57 Z2941 57),(R (R (R (R Z5865 u53 53) u63 63) u117 117) u127 127),(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z40 1),(R u65 Z1698 65),Z3456,(R Z6444 u52 52)⟩,⟨(R (R Z514 u3 3) u12 12),(R u71 Z2021 71),Z3830,(R (R Z6859 u98 98) u108 108)⟩,⟨(R u65 Z845 65),(R u16 Z2461 16),Z5519,(R Z7591 u28 28)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z3033 57),Z6020,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z1818,Z3564,Z6516⟩,⟨(R Z621 u5 5),(R u121 Z2126 121),(R (R Z4962 u53 53) u117 117),(R Z6897 u108 108)⟩,⟨(R Z943 u3 3),(R u121 Z2547 121),(R (R Z5613 u53 53) u117 117),(R (R Z7759 u28 28) u108 108)⟩,⟨(R Z1391 u75 75),(R u126 (R u121 Z3156 121) 126),Z6128,(R Z1391 u75 75)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z1870 u98 98) u108 108),Z3615,(R Z6596 u52 52)⟩,⟨Z683,Z2256,Z5016,(R (R Z6997 u28 28) u108 108)⟩,⟨(R u86 Z1054 86),Z2661,(R (R Z5707 u63 63) u127 127),(R u86 Z1054 86)⟩,⟨(R u126 Z1530 126),Z3322,(R Z6232 u75 75),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u16 Z1614 16),Z3390,Z6392⟩,⟨(R u65 Z421 65),(R u7 Z1992 7),Z3729,(R Z6775 u108 108)⟩,⟨(R (R Z754 u75 75) u80 80),(R Z2423 u43 43),(R (R Z5472 u63 63) u127 127),(R Z7349 u108 108)⟩,⟨(R u7 Z1141 7),(R u121 Z2955 121),(R Z5964 u75 75),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1735 u38 38) u50 50),Z3472,Z6460⟩,⟨(R (R Z519 u3 3) u43 43),(R u56 Z2047 56),Z3858,(R Z6884 u75 75)⟩,⟨(R u65 Z853 65),Z2482,(R (R Z5550 u63 63) u127 127),(R (R Z7595 u28 28) u52 52)⟩,⟨(R u121 Z1277 121),(R u121 (R u107 Z3058 107) 121),(R Z6036 u75 75),(R u121 Z1277 121)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z1823,Z3570,(R Z6536 u28 28)⟩,⟨Z635,(R (R (R Z2183 u98 98) u108 108) u122 122),Z4971,(R Z6901 u75 75)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R Z5628 u53 53) u117 117),(R (R Z967 u67 67) u84 84)⟩,⟨(R u76 Z1439 76),(R u126 Z3199 126),(R Z6180 u75 75),(R u76 Z1439 76)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1897 u5 5) u53 53),Z3633,Z6632⟩,⟨Z703,Z2310,(R (R Z5032 u53 53) u117 117),(R (R Z7049 u75 75) u108 108)⟩,⟨(R u86 Z1105 86),(R u114 Z2695 114),(R (R Z5773 u63 63) u127 127),(R u86 Z1105 86)⟩,⟨(R u126 Z1542 126),Z3341,Z6252,(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1650,Z3427,(R Z6412 u28 28)⟩,⟨(R Z436 u75 75),(R u7 Z1997 7),Z3750,(R Z6829 u28 28)⟩,⟨(R u16 (R Z780 u12 12) 16),Z2429,(R (R Z5487 u63 63) u127 127),(R Z7394 u108 108)⟩,⟨(R u7 Z1148 7),(R u121 Z2960 121),Z5984,(R u7 Z1148 7)⟩⟩,⟨⟨Z141,(R (R Z1790 u3 3) u43 43),Z3505,Z6476⟩,⟨(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),(R u102 Z2069 102),Z3866,Z6889⟩,⟨Z864,(R Z2504 u80 80),(R (R Z5568 u53 53) u117 117),(R Z7690 u28 28)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z3092 u52 52) u58 58) u64 64),Z6056,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z1831,Z3589,(R Z6560 u28 28)⟩,⟨(R Z649 u69 69),(R u107 Z2232 107),Z4984,(R Z6928 u108 108)⟩,⟨(R u20 Z976 20),Z2632,(R (R Z5646 u63 63) u127 127),(R u20 Z976 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R (R Z6196 u28 28) u75 75),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R u102 Z1954 102),Z3647,Z6652⟩,⟨(R u16 (R u7 Z710 7) 16),Z2339,(R (R Z5047 u53 53) u117 117),(R Z7114 u108 108)⟩,⟨(R u86 Z1113 86),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z5818,(R u86 Z1113 86)⟩,⟨Z1574,Z3355,Z6276,Z1574⟩⟩⟩,⟨⟨⟨Z35,Z1659,Z3443,Z6428⟩,⟨(R u26 Z460 26),(R u71 Z2013 71),Z3757,(R (R Z6844 u28 28) u108 108)⟩,⟨(R u1 Z817 1),(R u107 Z2440 107),Z5509,(R Z7578 u28 28)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R u121 Z2964 121) u122 122),Z6004,(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u107 Z1799 107),Z3521,(R Z6496 u28 28)⟩,⟨Z609,(R u121 (R u107 Z2112 107) 121),Z4956,(R Z6893 u98 98)⟩,⟨(R u20 Z919 20),(R u57 Z2522 57),(R (R (R (R Z5583 u53 53) u63 63) u117 117) u127 127),(R Z7701 u108 108)⟩,⟨Z1360,Z3115,Z6080,Z1360⟩⟩,⟨⟨(R u71 Z331 71),Z1851,Z3610,Z6580⟩,⟨(R u16 Z653 16),(R (R u107 (R Z2240 u75 75) 107) u108 108),Z4992,(R Z6969 u52 52)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2647,Z5680,(R (R Z1044 u5 5) u22 22)⟩,⟨Z1487,(R (R Z3315 u120 120) u127 127),(R Z6212 u75 75),Z1487⟩⟩,⟨⟨(R u71 Z366 71),(R (R u102 (R Z1975 u98 98) 102) u118 118),Z3670,Z6680⟩,⟨(R u7 Z719 7),(R u126 Z2377 126),(R (R Z5056 u63 63) u127 127),(R (R Z7168 u52 52) u108 108)⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5837 u63 63) u127 127),(R (R u86 Z1124 86) u118 118)⟩,⟨Z1580,Z3375,Z6292,Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1604 u87 87) u127 127),Z3385,Z6368⟩,⟨(R u1 Z389 1),(R u7 Z1986 7),Z3708,(R Z6727 u108 108)⟩,⟨(R u71 Z745 71),(R u126 (R u102 Z2391 102) 126),(R (R Z5430 u63 63) u127 127),(R Z7316 u108 108)⟩,⟨(R u7 Z1135 7),(R u57 Z2947 57),(R (R (R (R Z5871 u53 53) u63 63) u117 117) u127 127),(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z41 1),(R u65 Z1700 65),Z3469,Z6448⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R u71 Z2022 71),Z3833,(R Z6862 u98 98)⟩,⟨(R u65 Z847 65),(R u16 Z2463 16),(R (R Z5520 u63 63) u127 127),(R Z7592 u28 28)⟩,⟨(R u57 Z1248 57),(R u121 Z3046 121),(R Z6024 u52 52),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u22 22) u38 38),Z1819,Z3566,Z6524⟩,⟨(R Z623 u5 5),Z2136,(R (R Z4965 u63 63) u127 127),Z6898⟩,⟨Z958,(R u121 Z2548 121),Z5615,(R Z7787 u108 108)⟩,⟨(R Z1393 u75 75),(R u126 (R u121 Z3157 121) 126),Z6136,(R Z1393 u75 75)⟩⟩,⟨⟨(R u7 Z337 7),Z1871,Z3616,Z6600⟩,⟨Z695,Z2259,(R (R Z5020 u63 63) u127 127),(R Z7005 u108 108)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z2663,Z5761,(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z3323,Z6240,(R u126 (R u86 Z1535 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3422,Z6400⟩,⟨(R u65 Z422 65),(R u7 Z1993 7),Z3732,(R Z6802 u108 108)⟩,⟨(R u16 Z761 16),(R Z2425 u63 63),Z5481,(R (R Z7358 u28 28) u108 108)⟩,⟨(R u7 Z1143 7),(R u121 Z2956 121),Z5968,(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z63 65),Z1765,Z3475,(R Z6464 u98 98)⟩,⟨(R u76 Z586 76),(R Z2052 u38 38),Z3859,Z6885⟩,⟨(R u65 Z854 65),Z2488,Z5559,(R Z7596 u28 28)⟩,⟨(R u121 Z1279 121),(R u121 Z3059 121),Z6040,(R u121 Z1279 121)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z1825,Z3572,(R Z6544 u28 28)⟩,⟨Z637,(R (R Z2185 u108 108) u122 122),(R (R Z4975 u53 53) u117 117),(R Z6905 u75 75)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),Z5630,(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u126 Z3202 126),(R Z6184 u75 75),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u7 Z341 7),(R u102 Z1899 102),Z3642,Z6636⟩,⟨(R Z704 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z5035 u63 63) u127 127),(R Z7064 u108 108)⟩,⟨(R u86 Z1107 86),(R u114 Z2706 114),(R (R Z5782 u63 63) u127 127),(R u86 Z1107 86)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z3351,(R Z6256 u28 28),(R u126 (R u86 Z1546 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1655 u80 80),Z3428,Z6416⟩,⟨Z440,(R u71 Z2007 71),Z3752,(R Z6835 u108 108)⟩,⟨(R u16 (R Z783 u12 12) 16),(R u107 Z2432 107),(R (R Z5493 u63 63) u127 127),(R Z7491 u28 28)⟩,⟨(R u7 Z1149 7),(R u121 Z2961 121),Z5988,(R u7 Z1149 7)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z1791 u3 3) u43 43),Z3512,Z6484⟩,⟨(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R u102 Z2071 102),Z3868,Z6890⟩,⟨(R u114 (R u86 Z897 86) 114),(R (R Z2506 u80 80) u108 108),(R (R Z5571 u63 63) u127 127),(R (R Z7693 u28 28) u108 108)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6064 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1833,Z3591,(R Z6568 u28 28)⟩,⟨(R Z650 u69 69),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R Z4987 u53 53) u117 117),(R Z6955 u108 108)⟩,⟨(R u20 Z982 20),Z2642,(R (R (R (R Z5649 u53 53) u63 63) u117 117) u127 127),(R u20 Z982 20)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u126 Z3302 126),(R Z6200 u75 75),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R u102 (R Z1971 u98 98) 102) u118 118),Z3651,Z6656⟩,⟨(R u16 (R u7 Z713 7) 16),Z2342,(R (R Z5050 u63 63) u127 127),(R Z7124 u108 108)⟩,⟨(R u86 Z1114 86),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z5822 u63 63) u127 127),(R u86 Z1114 86)⟩,⟨(R Z1577 u63 63),Z3359,(R Z6280 u108 108),(R Z1577 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u1 Z1663 1),Z3445,Z6432⟩,⟨(R u76 Z467 76),(R u71 Z2016 71),Z3762,(R (R Z6846 u28 28) u52 52)⟩,⟨(R u1 Z823 1),(R Z2451 u127 127),Z5511,(R Z7588 u28 28)⟩,⟨(R u86 Z1222 86),Z3018,Z6008,(R u86 Z1222 86)⟩⟩,⟨⟨Z247,(R u107 Z1805 107),Z3522,Z6500⟩,⟨Z615,(R u121 (R u107 Z2121 107) 121),Z4958,Z6894⟩,⟨(R u20 Z922 20),(R u121 (R u114 Z2535 114) 121),(R (R Z5586 u63 63) u127 127),(R Z7703 u52 52)⟩,⟨(R Z1363 u28 28),(R (R Z3118 u108 108) u122 122),Z6092,(R Z1363 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z1854,Z3611,Z6584⟩,⟨(R u16 Z654 16),(R u107 (R Z2241 u75 75) 107),Z4995,(R Z6978 u108 108)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z2649,(R (R Z5686 u63 63) u127 127),(R (R (R Z1046 u5 5) u22 22) u53 53)⟩,⟨Z1490,Z3318,(R (R Z6220 u75 75) u108 108),Z1490⟩⟩,⟨⟨(R u71 Z367 71),(R (R u102 (R Z1976 u98 98) 102) u118 118),Z3689,Z6688⟩,⟨(R u7 Z720 7),(R u126 (R u102 Z2382 102) 126),Z5418,(R (R Z7184 u75 75) u108 108)⟩,⟨(R (R u86 Z1126 86) u118 118),(R u56 (R u54 Z2882 54) 56),(R (R Z5846 u63 63) u127 127),(R (R u86 Z1126 86) u118 118)⟩,⟨Z1591,Z3376,Z6352,Z1591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15775 ok15775)
