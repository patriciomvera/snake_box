import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s15023 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 972878685722574886) (lf 90117) (lf 90117)) (lf 6862972516324592599178) (lf 12913153249393756454942) (lf 14228652096)) (node (lf 42333143932933) (lf 34638576050203) (lf 1974385) (lf 7453115184498247565320)) (node (lf 116558232961156) (lf 8486430125394151096454) (lf 3178801) (lf 7969876220142187741192)) (node (lf 14966579351) (lf 15101190349) (lf 10470121500) (lf 101165002719252))) (node (node (node (lf 1204363) (lf 130854232637544) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 15101272225) (lf 14631469146)) (node (lf 1302673) (lf 12953575599) (lf 16712130791) (lf 7010438362724686807048)) (node (lf 5972959241) (lf 119310502125765) (lf 3522881) (lf 6124985642184786214924)) (node (lf 1008911880453079196) (lf 1080977173958426768) (lf 2031755) (lf 6493992586751244533782))) (node (node (lf 10000343173) (lf 12819226795) (lf 135805726941351) (lf 16107995248)) (node (lf 3288473613) (lf 1597507) (lf 3326211) (lf 7305631303900850290696)) (node (lf 8043492070650799079562) (lf 120410282221763) (lf 3490139) (lf 6493929530858903093260)) (node (lf 1315075282931302404) (lf 6376071239) (lf 126450951569419) (lf 8781541974282720559126))) (node (node (lf 1368199) (lf 132504104607919) (lf 1974445) (lf 96766418878476)) (node (lf 1812127763) (lf 125908377182403) (lf 3522841) (lf 6494019600652427411464)) (node (lf 4228128799) (lf 6375989323) (lf 3457387) (lf 6493929535256949604372)) (node (lf 11879620745) (lf 136354006204616) (lf 16644407340) (lf 891800694129475616)))) (node (node (node (node (lf 548875) (lf 882796793409601574) (lf 548875) (lf 548875)) (lf 837765199679471754) (lf 15101321423) (lf 16644571200)) (node (lf 81000834017453136398098442) (lf 105015911276699) (lf 202317723664432) (lf 5903624711100845686792)) (node (lf 86871553228934) (lf 1646665) (lf 3359031) (lf 7969885227341442498568)) (node (lf 6509830173) (lf 16175079631) (lf 94567328989228) (lf 972858890352525332))) (node (node (node (lf 1597587) (lf 999906876395864132) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 15369789603) (lf 1736810)) (node (lf 1433739) (lf 864796144299262110) (lf 136905708208312) (lf 675614717875765256)) (node (lf 50031738740763) (lf 14564270277) (lf 3162439) (lf 7010429357724455305228)) (node (lf 2617548835) (lf 14698586323) (lf 136351925231674) (lf 7305703369191469744150))) (node (node (lf 11074117765) (lf 16040583343) (lf 1071983720075411622) (lf 16644964464)) (node (lf 9731940489) (lf 13356277955) (lf 3178761) (lf 8781370829800298774536)) (node (lf 18143888236557) (lf 1679437) (lf 3408225) (lf 720652913172807692)) (node (lf 1026915284114751620) (lf 188022797303878) (lf 8264916049926136627228) (lf 738678306798600224))) (node (node (lf 13490069641) (lf 16174817457) (lf 131956697825452) (lf 111062486171696)) (node (lf 14161191059) (lf 117111747289221) (lf 3178785) (lf 765686710423339016)) (node (lf 6375596059) (lf 7449862223) (lf 3342703) (lf 5903651739295679725588)) (node (lf 96768164659336) (lf 52232909840411) (lf 1736758) (lf 828753601907441700)))) (node (node (node (node (lf 1138821) (lf 7305793455477668479024) (lf 1138821) (lf 1138821)) (lf 24741897609229) (lf 1008928926708908190) (lf 15302459464)) (node (lf 7526974222789667537028) (lf 104466155389082) (lf 2023651) (lf 7969660047360073564168)) (node (lf 1543675913) (lf 57730333745223) (lf 3391803) (lf 8191327221019652587528)) (node (lf 123705863954589) (lf 16175079629) (lf 12886040640) (lf 6493974572352735019030))) (node (node (node (lf 872488965) (lf 999907975907491910) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 125909249589412) (lf 126458467762266)) (node (lf 1695879) (lf 175926223028256) (lf 16510730462) (lf 7010456377123196321800)) (node (lf 87421711769747) (lf 972888033719779464) (lf 3195211) (lf 7969660049559096819724)) (node (lf 11476967587) (lf 14698569875) (lf 136352327884864) (lf 1071957876451164182))) (node (node (lf 13221798021) (lf 62126769446957) (lf 197919610052710) (lf 136355548889142)) (node (lf 10805715081) (lf 13624729795) (lf 3195149) (lf 6272640657369000624136)) (node (lf 88521223348365) (lf 1679563) (lf 3514795) (lf 7305676342096147333132)) (node (lf 88859811120685952352403462) (lf 794713) (lf 123155772080156) (lf 7305703374689027883040))) (node (node (lf 221195) (lf 12550824099) (lf 13503521126143398363182) (lf 5682227753418909384712)) (node (lf 12013756563) (lf 8412634141899923931268) (lf 3211559) (lf 792708308187611144)) (node (lf 10805829787) (lf 1958095) (lf 3539313) (lf 7969714097152671875092)) (node (lf 58827831877675) (lf 122610245001371) (lf 2031670) (lf 792723701350400036)))) (node (node (node (node (lf 1138823) (lf 108864000032838) (lf 1138823) (lf 1138823)) (lf 97318390243469) (lf 193520556769312) (lf 14228750412)) (node (lf 647215) (lf 96111964126363120197550110) (lf 1859763) (lf 6124994647185017716744)) (node (lf 5972877321) (lf 48933166948361) (lf 3350935) (lf 5534689831825006821388)) (node (lf 123708011454621) (lf 16174882961) (lf 14630838362) (lf 7969714098252183502870))) (node (node (lf 4630618117) (lf 11879702695) (lf 57731273252903) (lf 126458870415456)) (node (lf 7600842271574581133446) (lf 106115624272048) (lf 3187075) (lf 6272613635771236352008)) (node (lf 120409073885339) (lf 99739700883462732043010058) (lf 3424599) (lf 5903633720499123699724)) (node (lf 12013854883) (lf 118761551708356) (lf 1035940071326973963) (lf 882787997316579350))) (node (node (lf 319495) (lf 11216124835161333678096) (lf 199018987479082) (lf 136354475966560)) (node (lf 1319057) (lf 15235375299) (lf 3244303) (lf 7305658325498614562824)) (node (lf 86321998758028) (lf 13758931085) (lf 3309929) (lf 7305793435686459179020)) (node (lf 12416508069) (lf 136904298930389) (lf 109962706092076) (lf 8191237162221244547104))) (node (node (lf 1269899) (lf 170428463505430) (lf 16175194287) (lf 6272523563778688778248)) (node (lf 117108525670533) (lf 6912811079) (lf 3162411) (lf 101164197412872)) (node (lf 10671579287) (lf 14966972615) (lf 3219847) (lf 828753600833699860)) (node (lf 90068884478223274941366282) (lf 122060489179290) (lf 123157785346106) (lf 855785095410728998))))) (node (node (node (node (node (lf 286725) (lf 999900283486847014) (lf 286725) (lf 286725)) (lf 783720904639398026) (lf 123710025195727) (lf 119859653066816)) (node (lf 42334217805837) (lf 172627486793770) (lf 62129856913457) (lf 630578721601978376)) (node (lf 116558702747780) (lf 1035937878814244998) (lf 3211569) (lf 8191237149027105013768)) (node (lf 14966841503) (lf 16174932173) (lf 11543863340) (lf 7969885233938512265236))) (node (node (node (lf 1335435) (lf 7969885260326791331908) (lf 1335435) (lf 1335435)) (lf 3288719403) (lf 123709958062240) (lf 15034122336)) (node (lf 1433745) (lf 12953575583) (lf 2023655) (lf 7231799291609604079624)) (node (lf 1261056276323024916) (lf 14564270279) (lf 3547567) (lf 6272559594774731063308)) (node (lf 8265006124671624773776) (lf 1080987069697327248) (lf 109960223064118) (lf 828753600967917590))) (node (node (lf 11074084997) (lf 16040452267) (lf 131407143297191) (lf 2031844)) (node (lf 2214731785) (lf 4765294659) (lf 3482023) (lf 7453205256490795139080)) (node (lf 8043618172539944263818) (lf 927853687049044106) (lf 3162463) (lf 7010438364923710062604)) (node (lf 15369281699) (lf 6376071191) (lf 16644137066) (lf 972859989864153110))) (node (node (lf 1630343) (lf 12953460909) (lf 1876173) (lf 87970996813846)) (node (lf 10134659219) (lf 117111747322053) (lf 3195163) (lf 7010528434717234380808)) (node (lf 6375612447) (lf 7449731147) (lf 3506539) (lf 828744804740546580)) (node (lf 12416491657) (lf 136354476007624) (lf 8265006130714777223212) (lf 8781541979780278698016)))) (node (node (node (node (lf 548899) (lf 7010555475006696325162) (lf 548899) (lf 548899)) (lf 1417261) (lf 15101321375) (lf 112163608428616)) (node (lf 95118293082253) (lf 105015911211163) (lf 1974511) (lf 6493920521460625080328)) (node (lf 10134634630) (lf 48933166964805) (lf 3408183) (lf 8191246156226359771144)) (node (lf 53330676293661) (lf 15101173961) (lf 136350985707564) (lf 999880488116797460))) (node (node (node (lf 1597603) (lf 1071964470836527172) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 15504007363) (lf 16107864176)) (node (lf 1695883) (lf 1581121) (lf 16577847487) (lf 6125012661583527231496)) (node (lf 85231410240267290920763402) (lf 13490495625) (lf 3227975) (lf 7231790286609372577804)) (node (lf 2885984291) (lf 14295916739) (lf 900825487650652224) (lf 792716004769005590))) (node (node (lf 13221601413) (lf 8781505959783715651750) (lf 1108012517094375590) (lf 136353132675126)) (node (lf 10805715085) (lf 13624713411) (lf 3211529) (lf 6272631650169745866760)) (node (lf 88521223397525) (lf 42336231399437) (lf 3440993) (lf 7305649320498383061004)) (node (lf 10846928735012479320070) (lf 188022797303830) (lf 109961632350236) (lf 828753601639006240))) (node (node (lf 900799099506311300) (lf 16174686353) (lf 1957999) (lf 13557497930)) (node (lf 10403111059) (lf 125908377182341) (lf 3293473) (lf 7010555456314998652936)) (node (lf 4228112407) (lf 1695947) (lf 3408241) (lf 6493974571253223391252)) (node (lf 101166211170440) (lf 190221820584010) (lf 14630469686) (lf 7305676355290286866468)))) (node (node (node (node (lf 1204357) (lf 891809490222497840) (lf 1204357) (lf 1204357)) (lf 26941055082509) (lf 1843297) (lf 126457259802696)) (node (lf 7527046280383705464964) (lf 102816283967642) (lf 2023635) (lf 8191020976244990836744)) (node (lf 5972877333) (lf 48933166964745) (lf 3473723) (lf 972852293282758664)) (node (lf 123708011454623) (lf 15101173905) (lf 13422878792) (lf 828750302432985110))) (node (node (lf 1409359877) (lf 7449468967) (lf 1892455) (lf 131956025983066)) (node (lf 1433759) (lf 175926222913568) (lf 16510730430) (lf 7305604282303086018568)) (node (lf 102815008792731) (lf 1663051) (lf 3342667) (lf 8191020978444014092300)) (node (lf 12013838499) (lf 981901281160872082) (lf 981894679258415176) (lf 7305766419586253045782))) (node (node (lf 1105927) (lf 62125695672337) (lf 1621357445551800392) (lf 1117004870659440704)) (node (lf 11879456905) (lf 14161600707) (lf 3293453) (lf 6494001586253917896712)) (node (lf 720662262378037388) (lf 13758980237) (lf 3539297) (lf 765688909446594572)) (node (lf 15503515811) (lf 729161) (lf 16644276252) (lf 792721502327144480))) (node (node (lf 352267) (lf 12550824083) (lf 16175194343) (lf 5903588682303826657288)) (node (lf 14161240211) (lf 8412670170696942895236) (lf 3227943) (lf 882806691161735176)) (node (lf 10805829783) (lf 13893198023) (lf 3252619) (lf 720657311219318804)) (node (lf 58827831894059) (lf 120410684874907) (lf 109963645616186) (lf 7305793448880598712356)))) (node (node (node (node (lf 1204359) (lf 1071965575314260038) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 15101321433) (lf 123158993305676)) (node (lf 81605370723245044590002182) (lf 11732417495893667069982) (lf 1728691) (lf 6272568599774962565128)) (node (lf 2214764553) (lf 57729259970569) (lf 3375425) (lf 5682263784414951669772)) (node (lf 123708011454609) (lf 16175079569) (lf 15033491552) (lf 8191075027137100775446))) (node (node (lf 2483200005) (lf 12819243183) (lf 61029808136231) (lf 131956428636256)) (node (lf 1187857) (lf 106115624272032) (lf 3195139) (lf 6493974564656153624584)) (node (lf 120409073901723) (lf 99740291233317385855918090) (lf 3490135) (lf 6051207673089068548108)) (node (lf 15235080355) (lf 118761551708308) (lf 1035951068658057312) (lf 7969885235038023893014))) (node (node (lf 581639) (lf 106114751783085) (lf 199018785882154) (lf 136355549708400)) (node (lf 1450129) (lf 1459205866317692932) (lf 3260687) (lf 7453232278088559411208)) (node (lf 87971467526284) (lf 1679501) (lf 3342697) (lf 882782499758440460)) (node (lf 12416589991) (lf 136903762026697) (lf 14228488236) (lf 882793494874718240))) (node (node (lf 1400971) (lf 16711688377) (lf 16040911055) (lf 6493884492663606050824)) (node (lf 85771907383428) (lf 98531217785703672605851654) (lf 3195179) (lf 7305766411889671651336)) (node (lf 12819095707) (lf 16040714439) (lf 3416479) (lf 6494019607249497178132)) (node (lf 90068884532267569981440010) (lf 120410617757850) (lf 15302344762) (lf 882806693175001126))))) (node (node (node (node (node (lf 548869) (lf 101166210678822) (lf 548869) (lf 548869)) (lf 837765199746654346) (lf 15101321435) (lf 123158187999296)) (node (lf 81000833945388945089052676) (lf 172627486793754) (lf 202317723713640) (lf 5534689829625983565832)) (node (lf 450583) (lf 1035941177416278150) (lf 3244337) (lf 882780300735184904)) (node (lf 1318945) (lf 15101190345) (lf 918828891312324652) (lf 8191246162823429537812))) (node (node (node (lf 1597579) (lf 891820485338775620) (lf 1597579) (lf 1597579)) (lf 3288719399) (lf 15504023779) (lf 1867988)) (node (lf 1695889) (lf 12819325103) (lf 16712122584) (lf 7305586267904576503816)) (node (lf 1269787) (lf 13490512009) (lf 3195205) (lf 6493920523659648335884)) (node (lf 1008911880453079184) (lf 1080987069697294480) (lf 126452897726518) (lf 7305658333195195957270))) (node (node (lf 13221568645) (lf 12819226791) (lf 1108016365720846534) (lf 16644882534)) (node (lf 3288473609) (lf 5033730115) (lf 3514795) (lf 7969714090555602108424)) (node (lf 8043618172539877081226) (lf 981897982156300426) (lf 3318163) (lf 7305586270103599759372)) (node (lf 15369347237) (lf 5973270551) (lf 136355549110384) (lf 828753601236353050))) (node (node (lf 1122313) (lf 106114751766673) (lf 1876141) (lf 12349259798)) (node (lf 10403094675) (lf 125908377215173) (lf 3244315) (lf 7305676339897124077576)) (node (lf 2080595991) (lf 6375989319) (lf 3285391) (lf 7969669061156398088212)) (node (lf 12416589961) (lf 1117015867454554312) (lf 12885426230) (lf 909815092638990368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305703380186586021930) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 26941055131685) (lf 14967070927) (lf 119860189937736)) (node (lf 112710479126669) (lf 104466155454634) (lf 16175194289) (lf 828743704423596040)) (node (lf 10604437638) (lf 57729259987013) (lf 3506487) (lf 891787499989942280)) (node (lf 6510092321) (lf 16174915785) (lf 1138742) (lf 5903651740395191353366))) (node (node (node (lf 7158066364012550996100) (lf 8191327255104513048646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4228243499) (lf 15504007331) (lf 2031828)) (node (lf 1302663) (lf 35738356162593) (lf 16577716415) (lf 6272586614173472079880)) (node (lf 85232590831888008332066826) (lf 119310502109321) (lf 3293511) (lf 7305577262904345001996)) (node (lf 2886000675) (lf 14295916691) (lf 125357211574336) (lf 891813891356016662))) (node (node (lf 11074183301) (lf 1450033) (lf 1108016365720617126) (lf 14227947574)) (node (lf 11879456909) (lf 14161584323) (lf 3227913) (lf 6493992579054663139336)) (node (lf 88521223397517) (lf 182524098199564) (lf 3473761) (lf 738667311682322444)) (node (lf 10847144907794593103878) (lf 1777753) (lf 14228357148) (lf 7305676353091263610912))) (node (node (lf 1138699) (lf 132504104607889) (lf 62129856929895) (lf 5460866824533992112136)) (node (lf 12013723795) (lf 8412670172896167502018) (lf 3195173) (lf 7305703361494888349704)) (node (lf 6375596055) (lf 1695943) (lf 3457393) (lf 828750302298767380)) (node (lf 101166882275464) (lf 190221619118106) (lf 15033172022) (lf 765702103586127908)))) (node (node (node (node (lf 1335429) (lf 104465953521726) (lf 1335429) (lf 1335429)) (lf 97318390292645) (lf 193520556818520) (lf 131954818023496)) (node (lf 7527046286980976582794) (lf 1564735) (lf 2023603) (lf 666607518621007880)) (node (lf 2214780937) (lf 57729259986953) (lf 3506491) (lf 999873891047030792)) (node (lf 106113677893777) (lf 16174915729) (lf 1736839) (lf 7305631311597431685142))) (node (node (lf 2483101701) (lf 7449600047) (lf 61029942616135) (lf 16644784218)) (node (lf 1695903) (lf 106115691323553) (lf 16510599358) (lf 6051252706886319079432)) (node (lf 120407194837147) (lf 58829979623499) (lf 3490125) (lf 666609717644263436)) (node (lf 15235063971) (lf 119311307530437) (lf 1008916276754251848) (lf 7305793441184017317910))) (node (node (lf 73735) (lf 11215908654132681342992) (lf 61030076604459) (lf 1026943873228472384)) (node (lf 1187977) (lf 15235342531) (lf 3162383) (lf 828753600028393480)) (node (lf 87971467575444) (lf 13758980293) (lf 3424615) (lf 7305703363693911605260)) (node (lf 1035923583015338118) (lf 6510288969) (lf 1026926278626246684) (lf 101165808025632))) (node (node (lf 614411) (lf 102266595197074) (lf 132507192058031) (lf 6051162634893771505672)) (node (lf 7748434236364146507923) (lf 8412670172896167501956) (lf 3309863) (lf 891813890416492552)) (node (lf 12819112095) (lf 14966972619) (lf 3449251) (lf 6272631656766815633428)) (node (lf 58827831861283) (lf 122060489244874) (lf 14228602938) (lf 828755801064947750)))) (node (node (node (node (lf 1335431) (lf 118759604682840) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 123710025179297) (lf 15302492236)) (node (lf 1187979) (lf 106115691405471) (lf 135255098540210) (lf 6493929528659879837704)) (node (lf 5972959253) (lf 57730333745161) (lf 3473729) (lf 5903624713299868942348)) (node (lf 864779649745649808) (lf 1080987069697327304) (lf 1867915) (lf 720658410730946582))) (node (node (lf 4630814725) (lf 16040468655) (lf 1612349146718330950) (lf 16644833376)) (node (lf 1140957193) (lf 106115624206496) (lf 3252619) (lf 828750301493461000)) (node (lf 120409073868947) (lf 99740291233317385788735498) (lf 3391835) (lf 6124994649384040972300)) (node (lf 12013887651) (lf 117112082825364) (lf 136354475335776) (lf 8191246163922941165590))) (node (node (lf 1122439) (lf 12953460911) (lf 1974501) (lf 136354878750822)) (node (lf 1204243) (lf 117111478853827) (lf 3293455) (lf 747672311913824264)) (node (lf 1302559) (lf 1695823) (lf 3391851) (lf 5682272796012252938260)) (node (lf 12416508041) (lf 136904298930377) (lf 123156845821996) (lf 7453376406470775062560))) (node (node (lf 1663115) (lf 16644571321) (lf 16040911023) (lf 7010393326728413020168)) (node (lf 954848892909928580) (lf 127007083520195) (lf 3260715) (lf 7453340364479616499720)) (node (lf 14966579355) (lf 16040845519) (lf 3383707) (lf 882806691967041556)) (node (lf 102816082665643) (lf 1826911) (lf 16644522042) (lf 891813892429758502))))) (node (node (node (node (node (lf 286731) (lf 1071957877524906022) (lf 286731) (lf 286731)) (lf 837764100167843978) (lf 123710025195679) (lf 15302393920)) (node (lf 81000834017446539126980612) (lf 172627285327898) (lf 202317723713584) (lf 5682263782215928414216)) (node (lf 86871553228934) (lf 1035941177349128326) (lf 3309873) (lf 7453376393276635529224)) (node (lf 4362346525) (lf 16174932169) (lf 1035922481624170540) (lf 891794097059708948))) (node (node (node (lf 1335443) (lf 972885278631592004) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 15369789635) (lf 15436775526)) (node (lf 1302667) (lf 12819325087) (lf 16712122552) (lf 7969669054559328321544)) (node (lf 50031738724379) (lf 119310502125705) (lf 3342661) (lf 828743704692031500)) (node (lf 1008911880453062800) (lf 1080987069563076752) (lf 16644137014) (lf 6494019608349008805910))) (node (node (lf 10000375941) (lf 16040452263) (lf 1108016365720846502) (lf 2031722)) (node (lf 3288604689) (lf 5033746499) (lf 3383707) (lf 720650714149552136)) (node (lf 1286173) (lf 981897982089117834) (lf 3375457) (lf 675616916899020812)) (node (lf 15369281669) (lf 6375923735) (lf 7084324429206577840156) (lf 7305649331493499338784))) (node (node (lf 9740205138888510980100) (lf 12953460881) (lf 1679533) (lf 96767761055776)) (node (lf 12013707411) (lf 125908377247941) (lf 3277083) (lf 7453250292487068925960)) (node (lf 4228112411) (lf 7449731143) (lf 3309935) (lf 675621314945531924)) (node (lf 101166882275492) (lf 1794139) (lf 13422362678) (lf 972865487422292000)))) (node (node (node (node (lf 1106053) (lf 792726999885283370) (lf 1106053) (lf 1106053)) (lf 26941055131661) (lf 14967070879) (lf 123158724870216)) (node (lf 6346382602072256233604) (lf 104466155454618) (lf 1974449) (lf 7305577260705321746440)) (node (lf 2214780949) (lf 40136939708425) (lf 3359035) (lf 8781541966586139164680)) (node (lf 87046201075363972919820304) (lf 13758963857) (lf 12886007872) (lf 6125039690877872898070))) (node (node (node (lf 1089541) (lf 972886378143219782) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 1035953273856082082) (lf 15302606938)) (node (lf 1433735) (lf 175926223028272) (lf 16040845503) (lf 6493947543058389352456)) (node (lf 85232590957989897410068490) (lf 14564270217) (lf 3162443) (lf 7453151215494289850380)) (node (lf 11208532131) (lf 14698569923) (lf 1035933476472012864) (lf 101165136936982))) (node (node (lf 13221666949) (lf 35737416622125) (lf 62129454243913) (lf 16643866678)) (node (lf 1187981) (lf 15235326147) (lf 3178765) (lf 7305649318299359805448)) (node (lf 86322065875085) (lf 13758980293) (lf 3490145) (lf 828753600296828940)) (node (lf 10847144912193109417990) (lf 6510288969) (lf 119857237147676) (lf 765699904562872352))) (node (node (lf 106507) (lf 8855301943827497320592) (lf 110620845065368920025317422) (lf 5534653800828964536328)) (node (lf 14161207443) (lf 7822338331541218279556) (lf 3162407) (lf 7453277314084833198088)) (node (lf 6375858207) (lf 1827023) (lf 3482023) (lf 7305631310497920057364)) (node (lf 101166882259080) (lf 122610245066907) (lf 1867830) (lf 7305703376888051138596)))) (node (node (node (node (lf 1597573) (lf 972886383511928902) (lf 1597573) (lf 1597573)) (lf 97318390292621) (lf 1585320401457315872) (lf 16644636744)) (node (lf 647199) (lf 35738356244535) (lf 1859795) (lf 5903633718300100444168)) (node (lf 5972959255) (lf 57730333745221) (lf 3309887) (lf 1071931485487693832)) (node (lf 123705863938193) (lf 15101141137) (lf 1736843) (lf 7453205264187376533526))) (node (node (lf 4630585349) (lf 11879702699) (lf 61029942616103) (lf 15302656096)) (node (lf 1695919) (lf 106115288670369) (lf 15973728446) (lf 6125039683181291503624)) (node (lf 120407060603027) (lf 58829979639883) (lf 3359063) (lf 8781316788803793485836)) (node (lf 11476983971) (lf 119311307415701) (lf 1035937874518523976) (lf 8191237156723686408214))) (node (node (lf 188423) (lf 11216124826914795126800) (lf 199018987479114) (lf 136354744303688)) (node (lf 11879587985) (lf 14161633475) (lf 3211535) (lf 7231871349203642138632)) (node (lf 87971467575436) (lf 1679557) (lf 3228009) (lf 792710507210866700)) (node (lf 11879637157) (lf 123709622493385) (lf 1026943870812553244) (lf 7305793446681575456800))) (node (node (lf 1155211) (lf 34638307581975) (lf 16175194319) (lf 6124949611188743929864)) (node (lf 1220629) (lf 1630279) (lf 3326247) (lf 972878683709308936)) (node (lf 14966595743) (lf 16040714443) (lf 3187075) (lf 6493992585651732906004)) (node (lf 90067113590792198824411146) (lf 122060489244826) (lf 119859250413626) (lf 828759099599880230)))) (node (node (node (node (lf 1597575) (lf 1071978769453793374) (lf 1597575) (lf 1597575)) (lf 792728653582860428) (lf 15101321377) (lf 16644669516)) (node (lf 1187975) (lf 12953575611) (lf 2040055) (lf 828744803935240200)) (node (lf 5972860937) (lf 13490512069) (lf 3506497) (lf 6051198665889813790732)) (node (lf 1008894837821505680) (lf 1008919579920498832) (lf 2031751) (lf 6272631657866327261206))) (node (node (lf 9463472261) (lf 11745452199) (lf 131407143526567) (lf 1867882)) (node (lf 2214731789) (lf 106115221553312) (lf 3318163) (lf 7231844327605877866504)) (node (lf 6862900449933387776138) (lf 120410416455883) (lf 3473755) (lf 6272568601973985820684)) (node (lf 15235113123) (lf 118761551593620) (lf 126459138850827) (lf 891795196571336726))) (node (node (lf 1237127) (lf 16174686383) (lf 1974477) (lf 136355549839472)) (node (lf 1812111379) (lf 117111747289283) (lf 3326223) (lf 8781397851398063046664)) (node (lf 2214846487) (lf 5302214727) (lf 3441003) (lf 5903633724897170210836)) (node (lf 12416589989) (lf 123159866671304) (lf 15302230060) (lf 7969885240535582031904))) (node (node (lf 1155085) (lf 1531963) (lf 1080995317645164718) (lf 7305541231908302716936)) (node (lf 116558702747794) (lf 927851487757353094) (lf 3309867) (lf 7305793433487435923464)) (node (lf 12819095703) (lf 13893214409) (lf 16644136967) (lf 891813891221798932)) (node (lf 102816082649251) (lf 6510338139) (lf 109964048269376) (lf 909828290939273254))))))
set_option maxRecDepth 524288 in
private def p15023 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd361a685b8895b12b414748e9873602e2445c0590a5a222c43b84d9000e0732473c2c906420bfa472c04b0121238e163831511570bec455806691c305dc06c88b28f531eac18a87a891bf00dc062831b00cd237611382ad09ba145c14c48db807e024246cc23d091a235e1b8847e91ab0fbc41d4143827e050c07983f483f308340d581f891a702dc1d048d187ce10422b2c21b0ac9233e11d826e85ab0b54169849c90f321e40e648cd88ee12c2465c1750551136e02f84da919302dc1cf48c783060aa20b3c28102ce04aa462c23b030622d245bc379060d22861bc8304913f0de417f489786da225a44dc0a301420aa244bc2c905fd223e01582f090b7089421b848310b6073243ac875055122260d981c890eb0924258485986f602e20fcc223111207e22bcc0cf06b2024a27cc073041a06ac27c42cf859e0b3424e457781b20e7a2bac05910b113e611184f8897301bc25c457380b221d227ac05909e915be03a88a08adb089444f400580b600122b4c227112d0cf603a833c8acf016c447456180c622da2abc22b0ad9019e02a8066825701c409541cb80b2072a043c06f010d07e603981f8825b01c4096412f80e204ba17dc05b05f5074602c81d0839f01640e7433980ea0ce219dc075067502160378084811301bc04441fb80e607ea2aac5750aa914e62ba85388aa315cc2ab452f8aee226a291c5770a5d1486291852089c3148c270454f8aa2153a29dc5510a7514d62a885348ab715bc2b045198a3215a22acc5190ab5149e28c85268a8b15142b345258a8a156225dc579097513b62bc8524898315e4276400d8982003225dc4bb001908b61408167045a0a62454c0591151230e250857c90cf01ec43343a780f60e9a431c07b10c5211606c8844812701dc049434380fa0d0a0eac06103a9082603d8208840301ec100420380f6080a102c07b0409081e03d82068603018c180406b80ba01aa048c0770121023e03b808e812b01dc04a410980be042241dc0791075050603c8140827f01e409f430380c60c0a182c0630609230625084a490a70b444294543808a150a41ac061106913e627c81f890f705cc02f887a81c7038c085c05f0215041e02f81068a07089c06382ad04a9043602f8173021913ee28184fa9097107c42548bf88420e9245ec177083a067a45dc41d03410c1e0318306917312d424f827c90e70c8c1d245178a8a145a299c5190a65216643981f110b1041e0b9810689b705cc05c432b808a0caa0e6c0590399026e26d809a916f036c1b680b8916b036c459c36f017112e625c80869163097405c48af84be02e2456c0cf02b522ae29484c889af026c29884d6867b0b1c19e44f589ea026a454c22b10e5229e06d88a48a6315e429848a580f608dc05c434580fa0d1226ac055013613542bb84c900ce000c43a434780fa0d1a451c061047202e2450c0c506be12f244fc0c506ca10e425e44df89be026a44ec09b09aa15dc2648066867b115419e44bd862a015425e489b89aa026a43ac8750399226602680fa912f0ab412c44f589ea073a43ec00d013621f425d44ff8a8a13fa448c0b70749215e02f8181021115ee0718890897312e404d453d89ae026a0fbc07303ed14462bd851089a713fc2a284d28a1f15ec29e44dd89ba026a27cc4f910ae0952263c2af098e143a44ac19905791596065856491270dc405c489180be05fc083488f835a10ec0e844f38ae613ca266c5730999223606c84210349222627d850304ad13462bc84d090df21bc12b456d80e601640d6888903f213c4295c57909f513d62b684f289df066415f44bf80b2222225cc4d50aee133a002c4ef09ea12e425f84c90a5a001226cc4d9013512f604d84d509b212e425e84c90a5600160028066911715cc2954889835a0732443c17f110b017c08648838172008408445038af2140a440c07d06d602e22b6c57309b1141e25f8506800b001417d456580ee05442b644e78aca139a42cc85904a921e643c84ee90ff15dc27744e38af2138a294c5770a5121f62bc84d6828701e40a1487b81c6041a43cc577099121de25f84f48abb15ec2ae487589ea026c25f84dc90e706b40e5487184aa21be04d85010aee13522b6c047011d130e261856c828b01e40a247c188e612ca0ddc2e3077106e60dc81bb09391e963e087a5086e1efa436c49f10d709ec253457d87b6129228dc0d90345131e263851a898b153c262851f0561142628d857d0a1109e608282788a83127c25945158a82154428a45378afa14da434c28f052209c4101426d90d21272130c26d04c202e2434c027005210ba433c1bf0486080a432c3d1020a0f2a431c24104010e9e11f8202873b0e7405283a690c3004c01482ee90bf0a7c147485d81c603ea42dc25710b313bc42bc5770a01215605080a508210bfe03182fe836b0174068806a836706cc0da849c90a7018c1b982fe90a3018c25284a1060d213e02e80d9065e01aa426c0e90765212e1b7884982ee1042423c0d102e6067a2a1c0d100ba0cb403541a78aee150a0d0c1a701420682254c49f0951211620f884386de0e92420c36d00c60c7c1648300907f01741b6832506010cae02e80d5065601aa41ec33507d90e161c28397017120ee079814090730eac1d6802c891309442444837852e0a0a41ac1b7047e0752419c3ff07d5) (q (ReplayFast.packedGroup 6 0xc242d2869f0e0216f4031805d001e00e421086c08073017401c84210d7d00e602e830d08421b1a007c69f0e02018c02e800f0de61bd2007c6d70d3e1c042dd806300ba1db437f870d00c601741848039001e19fa01cc163061202fc01c80af00c6017400e8053091e118424586b70dda080c3878707044a1b941b4843704a5014e05880af013e018c02e8053003a0e841a4846706a2080c38386e506c208ac25c820f04221bb40ef86ce801f02c404f835b001e0e823b6c5bb0e021a7c1e386a380be0174351830d0d511b5e34f870100c6018402e86d90dae0c3436e469f8eda0c6c3d285bd0612018c02f87bf0d3e1ece21085a48edb0c242d280630e021e942de805f0f6a10843b647a9822a1ee23d2c315061e16ec380805f078e1ee23c1c1f1106d1c0618487628b7b1c042de87118e020c24031876306311c06031805d0e221c241848713061a1d8c380471186121d8c3c1469386220c5c37f43198632208c18e882486330c64349468f861e0c5418988268b771c442dd868f0b791e4e0d685728f0b04543e145bd86260c5418783090ec6209a2ddc5bd0d1e1c443c2806300be107c3c985bb0f7512fe11584be8f271c4418e85bd0d1e1e1420f80630fc2017c03181150f7d1d8e058809f06ae1d8c1d0478580c620b418e88308e2316f43478711083e018c02f805d0f0a1e4c3d283110d4a045c36047a58f26018c02e870d00be01741e286a886171c3418587048f27027c18480b107420174031870906121c4c3b1830d0e01003e007846111e91e16347806300ba0d5c3c2878b8e121c0418687128f0b0d5c3c1c06300ba1e0c37f83170e191e0e02e830b06221c12388c06300ba1c4438583110e291a3e2de868f00c601743c1841b0e161c5418687850e051e0e2de8783061e0c6c031841b10611e0e34787830b791e161db87928f070c2400f800f0f060edc179846305dd1e0e02f841b08421edc08a87d88de71be418686f28b7b1e942de4693863620ba347c6930f4a0174031868f0f0a1e1c18e8783083616f62c785bc8d270c24349831506261e243c5841b0b491a4e02e869306121ea42c785b507c61a423d4c05d00be1a141e2841b0d211e96209844c8f27006c00781008f1f14c4278444d86121692224c44d092211223b7c48f03d91db608a87d68b5b018c02f85ad0f291d8e00f800f08be117417846b78162007c22f83428007002c00188aa8d3f04543f045bb822a1f7a2c7c49f0b1e12922dac3d107a616d22d7c10f0d3d16ae2d5811502361d8a2d5c76d02221e4a2d2c0b1013e0e9422f839e8b4709ec0d2459b827205522c7c5a30b1e06342cd458f893e21ac2c745a38b4602b404f849f10d60694058806300c2017435b86c70d8210e42d585a512b20e942cac3db0b2916ae24f80ad013e21ac0d285a300ba017c08286968b47168c2ca45378a6e21922d1c0ad013e127c43581a50162018c02f83db074a25642d185ab0b7616bc2d2818d020a1e7418a87948b57168c058809f073e0e94031805f0b561dbc17c87be8edf168c056809f034a045403182f90fc116ae056809f034a018c18a831b0b5604543eb83b70b5b04443b745ab86360c54031806100be1ef43ca87a50f6a123425782e70f521ecc15685ac8b4702b404f81a500c6018402f85b50b56168c2db818d020a1e3c3ce84390f292566031806108e611324abc29f0579151e20a85378a6e151a284c2250ae5001600281cc856314241584955835208cc0e64953807e0324035495186f60c022abc05702da137216cc2d90939074611581d08207053c081425380ea11540d68573039a155c27b82530a3211ba4a7c15702b603940a2455b86ee0b641a1453f8ab614fa289c1270a25220e02f8882929b127c252494b88e6252625184b0928f05d4481494582ae0554023809290f321e4033494387b212a24a0c9410b411f0625187c0928324ec49fc49f094d24f625084a6927709ec2d0493987ae0ee20e2c1c5043d24de010801101f524d603b807902b124c603b8079126124ce03e8079080a0fe2498c19902ad24be19a8456925b0cd41f5492980fa01e449441498eba1c640a4875e925701dc03c815692530ea41fd451383e20a1c22c855b0a25238e1af88e2924f130c24349258a22142a491c021014e0422490c24d090d06fe0258092837b06f40df849c923f12740df8292923b01cc11184dc9237036c1d14919846205bc26c46738182031c3394917808e085e06682170125245606b891382ea02e2488c177017108561db842107bd08061bd8304836308dc10a81b104010ad60ba823b056a0aa2487c04300d5243639881190e31242e10681f6921311540fc490787d20ce2482c04d0201240e03d8241017124060788144897712ec26544fb8446095427d81f691ff0d9c21a82fa81d705e4075810885eb0dcc17a48fd82f60a2c12082a890c70a2c431421b843623ee066809291f309ec254410381ca04fa07fc103002603fa47bc3a907710bd6168830085db0bb400b82f491eb033c04948f387520ef2478c199057523be2a4841491db04e41fb48eb84d20afa474c18d083103e607c83bc8b830ea41fa45bf89260fd22dcc3910685158e23c847711d114d623c80b88323065c0c880b888b70b941dc434d869a01d4039845b0b810d3603a806f0ac614d41a684630b7d) (ReplayFast.packedGroup 6 0x15e62bc85e08c831f9c3c28712826304c40aa817301e9189e09a83f68c3b03bc24e45798bfa07c4323404b809615e2307c36f073d177e3d583c7102516d612381d481cf039c074849c8b33064405c808b129d163e1d883f68ae30ebc1a1454d85920c0a2a3c011020224d229fc40511d9148e1c583e0899f0a9423c84b289130a9448e828c87930e4c1c080b880d314fc41e401d80d2007432142df85be0ef21bfc249048a11221a0c523099d077e11181de803b00740348636867f0f6c307420787b6253207cc27311a9027e2b8852100a5023648f88d4803b1224046820708be01a400e864101f218442ef825107aa063404f40f98bfe180c2f283d5020a0ffc2a383ca803b081c24f8139067e0ea42da892907f603e41fe83410b1e1c4400e433f92ea02361e4813302720cfc05b808c867f0f2409c837f067e081a1bfc58f07fe166219fc13300f20dfa046c2a508221a3a00ec33f11ce2354149828f002a00740138241037a0a9c05c83a901190cfe206833f07f10f264b0894d07b61534139896f111a0f222a6c96711a90e3e1ba841086ff0dfc1c744c38a7e115a214c06310b10f3e01583b2840f01a431f842900d218442f784c30c5e081c1fe83cf0a6d130e30e8335079e1e92244c95f02721972214c069129a0f6c312441787fe105a213c24304050f260aa815705ef011c080406980d2188c213806912e2117431581390852257c3008463040e0ff43b685db04a210542a5854d0a72130c1e48489090e0bdc21a846b0e16189a103c139040e0fe2213c463084d186605a839e884f117403489710cba18a421386210c02176c30c862b04a20cd4334897b9236036c05b826e8b5b10942d6497981de042a29bc537082925de25184b290cb0ffc432497587be25324b3c015004e259a4afc29f12bd25ce1ba834292e301a4316496b82aa0564065809292d301140f44429893210a446a4967820225aa4acc43b0a11248604e80ab0749239e03c802311a91ed6173896680d325a403445a388ba0e72034c06908c611742d1465d893e0a7c419854106fa104405388e6884f0d141ba83770f7901a64ac83a9125216d409c840d081e0ee41fd83e308c60d0c3da802b003e109c46a8495124209f432e82a5095e02e42188445016201a446281ec92b3118c4b889590c7925c61e8863c92b3191c31a89590c3d25be05982a710d125b6227864492d7256c147817502a925a6173845d12cf0b941ce4965851e0a4403d871092c701e403d829092c3027405381a512551c46138827300591976434829101461974388495f85220a3c03d849512411ede3db883292bb0a7c15d45a38b460e724adc15502b2032c0d24959866a1e92473c17d11cd248614f88690522247612184b290cf0a34433849c90670a7c25a42cb85960d0a3d2c3ff0f4a20ca48cc493076a129248ac44b088e23be1bd82fe91cf02cc0c1886890471094218442d805a09c421647038e06208a46dc45d0c7d0b5e16b84d308be1c241a242d789a6117c16b48d585260a3c1208202915f013c17844d388ba190a043c4d3010d22ae028882f809a0ef2416c10102b5209e01382028daf125424c84448d3f0f1c39942078d3e081c1bb86d685af127c347870909620d0c2ad82d707ee0a2424e4823853e16f2292c5250a591f7e24984b48edb0f344a645518aa21362046c08d0ed91f6613588ae8f7b127c25842d985ae0b623ddc37701711ee624983f68f6f125442f47b585a20dcc1a145bd8b7a12d23d9c1890ba903e617480f88a2b039407d42878a2a0a1a3d2c50f11dd0e3e1c780b88edb04040ac47638052005c0804711834a055a381c29f0e0512162ae856b09091c2e25084448e13127c466459382e202e2007c00f0b2506de0db823f04111c0e25b84b50946147a380c32308911a3e24f84b4834705c40d1405980b2246210ac32904290c6634783188dff08ec48a4569818e15a219ec35f0679159e11785668ce7031433946f382fa235232ec65d0de6024a103c345068600ac16b88ed040d1bce00a8017040602dc1a146d7896212dc249828b07ed1b3e21d80048d6f04e41fc46a386d60d0a34fc13907ee126c149465d81460294101802b068519661bc88e68b7b125414645bb896e0af423589208b6b04e422645ad894e1294223844506f2239c0ec84308b4b128443545a387b60ee424984a48a9f033c04a4503841a140a28fc377048611fa002c003000907460d681d089ff113c32e44b98192236a226c3a907ed10b624e82cf085a00b21d3c1b7074d02c60d781d480730f4432c400f80be00e4058800f089a0c4c18a87c2889b017c02e86a706221aa2007c44d016200e400784b9062a108402f811b0f3912e6058803906121d8c35140b1807216f418484b909fe00e418a830f0e0216f420d80b089ff16f401c830909fe12e625c83e289ff1c042de803900ba106c1e38703061a1c5225cc3c70b1d0ace20d88d084a7031c37841df83ee13fc48e40b1878e20a204fc2b30832153c28f40398e220c243d9803880a709441594039801e014c07b85ad0071014e01c811b001d00e6029805d00c6017c352800f013e00e2057c4930775027e02e806300be1a9420f84210e160f0c384405380ba018c00786f500ba018c02f86a5061202b404f85b50e120f8c08785a30d8100e608786c0801f))) (q (q (ReplayFast.packedGroup 6 0x1cb439a80bb006a0c5403384cb01b61304392820d0381163608a87188b130424076861c8b0f04541f54583878e0faa2c0c72703b21c7a2bfc1e30e3d034e02e80d3017108ae112822b0e4a229c391455181a210742cf832f08be210a2a3c4390e690cb60b68169065a1c62292c7250a13079439344fd84860ddc28f8343005611841014257841a095a229c4350e560c3447f852508a5139e429872c89ab01cc3c944c380321cd20f9c437000207ca0f1c1e30e4d001e44287188003000400388788933018c39a801908fa23821f5c1090e310fa60ec8726866f0574442432d81d61c6a177c45f12890b1e05c836f1199093e05881ee83ef046408f81210ebd07d60fa8211041a1d020fac73b041e1e820f9c23309a9077e4c4849c838b0c3c3ed41a581e204fa0a4c0d511cd0116022806a825b094426340e187ae0eea00cc0190b41009619a84c307d5006600c80ab004a0bfc00c83231299026e108820f0eed006600c85a110da026c07080a70042042404e801100f203ec0ce8065025a044408d878c825b1a1c3b4409b81360386495886d014e02740d28021093e25bc2a3409b90da029c04e819d015602a4053809d01c2165c4418929025a0f6c044807d0222046c3cd87970f2a0fa404d412d80ca047c33440e18022008407d8581014e01dc010807902120524082858c81370c542d940898156029c49483d9082101b621c870e8033167404e80a900da00644a0845d04dd01b6232859c8033167400c806d13220274008807b00f216844a6893f03c601ac1968293093210c2036c5a10b3a071400c808913220a7c04d827f0152008c0ea80a700fa01b4010807b00f225340848673025a161c0ef80e10dda1bbc37086af0da61a741af822b035a05942b940e1930a01f4036807b00f2093c107825101c21ab4373869b08a205941af855083bf01f403b806d00f601e433c86810cfe19c433d86770cde06b41af81650a1104b603b81df025a19fc21c867683bf1bb421c86d2825b261405580a900fa01b403d807901c210d421c86d10db61aac34c86df041e088c1af816508fe120443740e1930a01f403d80790e0e1b9435986d90d4a08ac0d6820f02ca03842c481f703be13f419b84e7025d026e00c829f0b2102262ce84250946112c04481dd127e1682044c59d084a128c22581c50b4224fc0ec858300ee01ec040c6cb010219d4106867a8103083c10886cc8033167403e807700da01ec03c89410b8a00642bf85a70b8616c44b189230b521bec14b86b10dc619f437e86eb0d4207cc0f881f501820d7c163816501c2022404d887d066a139c040812c803316742e28019004a0084008802300f2127c4a6893f0a82202c212844b03b2259413a82ee9017150405580a908ba11fa37dc07b00f21b9437d86b285df02a40128011004607a40ea843f1046127423183b506520bba2e2c0ab0152027400885c5129a24fc2a0806b03c60cb422e882308fd17162e185a700320094008807b00f225042d881c50b1611742e2896504a216a414b81f11015071603b807b0389264605480a712820aa24c7c09d002225344c6c32f00d5262e10687248ce7029c03b898b0cf62234339498b818202fc44686ba8d9719e436582130dc11bee14086fa931300ac014827491cb0fc442448158332108a1acc0cf06b223923d7c8050f5e09dc40a498782ee05c43db488f802a223a132c2650f79261602a805700b61a924c1c7bd118a1502064c03f019103a607280e907ed260603d824310251b3e1b386ce92ff02f4033497d88fe0df425a49758486082241bc36d0609131e41b8297098d25c63cc84b492df0f642524967804e03ea165c34f0595039e07380fa8d0b045c342488b883606041dd83ad02111d9e1f381408ecb04543b3431f863e225a3aec0a1016a0e82165c36b05950bc600982f08d17060444245958b2a1d9434546878eba045434344fb8356083427d44f98e4a1c7c27c872285e300a417842cf805600a413a82ce86e7221408580a1002601aa168c37305a20c1a005c43712aa13dc2ac84528013222c17d8009001615ca4b0c40507ed100e201836b07e9253e02881c8926b0c940f64485890a115a48fc43b086e2062476c29100f6119c43441fd83fa007219cc171027d0226163835f00b601d40b284df0a7a14cc29584d1067207dc0938088913b015444e476181aa01740c188b28b3f0cbc06a841b0c1d165608d81150ec1003e007894d0b3d003e2cf8595001d1e6e088811b0f3512b624a8493027212b4476491d88ba0722475c111021e1b1a46ec329077912ee25d80668b5b058446e457583e615d2132c4a10b59096e132825b017103f6027886101f910ae21582fe8c9f127c25882490d1d1936327849f0c9a1292473c04100d519361ec864c91b30f5c21148d5894611f4259485991b212da41ec1750492204e06c8892891312cc1218489052203c40a047ab83361e6229ac4770a691e961b884b08f330a8c15080b88f170c643c547858926125407a40c98192024a3b8c19911d51d9608d810f0d391106220849c8e1706640ad46bd82b6055c07289048b5f013c080415382ea054a2d5c5ab0d7a16bc34646c5892624522c7c1370b1d0a0e0f882828c33028430c46a782f60512348c6690ee21a4408a87648cd31974353811b0f31197608781110d89) (ReplayFast.packedGroup 6 0x1ccc0e0871900360084004836f05f504ae00d8021001202ec45940dd81a61c6c014802700e601d4391872f06ee082409e834681a703740f9873703821c6400d8021001208f406981f30e6e070438c822f0e5a0df434f40f5845e1cb40e083c70e310376117872d03821c640f9873701ba03d4390827702fe1ca206ec72501ba1ca40f9873703821c64117817f0e59037606e8259004e04bc0b3812b03021c8a097c1c10e32006c0108009060d037612c81f30e6e03d439081c10e320594117872d01de037401480b70492090c394872304ee0a040e58167025e0d7c1f383470e5d07ce07a872103821c640b2822f0e5a03bc21d836703e60a643928259045a09dc1358728853307cc05b822f0e5a03d439081c10e32059406e8009046e08ec3918729050209dc1e383c50ace1ccc39884f109c60acc09741f383e6070438c8105045b08bc396836703821c640b280ef00e203d4390843b09e907ce117872d03821c6400d8021001202ec05c836f0d3d03d601380f503e60964392823903a907ce07a81f303821c640b28071045e1cb4077822d0e6e1c9c0ee87350cda10d425e422d81ea009c2da41f3845e1cb401383670b6a1cda07ac0f50e6904ae117872d03821c64038816501ba03bc1e28731078e1ccc02b84dd0a2e14f427185ad053204ac38e82ab028e22ea0b3c22f0e5a070438c807102ca037407783c50e620f1c399805709ba145c29e84e302ce0a0411681470b5a0aac45d871c81eb049411781c10e32006c010800901ea091c0f9830786ba0bee0bc80b883e70704117812501ea091c0f9843303821c640b28071045e1cb4077872703ba12f433640f58f0a1b5c222849701e909ae11d82410e4a1c8c12c84d48017002c39042358e52240c391423183821c6400d80210012231406d8729114609dc390422f86da00a417f802f83821c64017866d06462432000c00109e900be0038327005e1c72115c2fb0e41072e27284f3035a09dc0e541f38036008400480bb112507060048884830309fc104417981b20354079c71d022a19b2077c17901de1cdc114830681df05e4110802703aa11ec0bc8221003600840138009017203bc104872304461c9407985910b0103ce135847e81df0084110801b02f200a400980270e2203bc0ea843f088103be01480210036004c38881790442009c07780f30e320754221872d051e05fe1e384af0e6505e600d872104661cdc00483710455034e06980b90cda035c18b40c7847a224a056c01700d500be08b87308013002439280ad0a1219b2004c735015a19b4003871d02f21c840ae8225018e00bc184832f064a1cc4396843900120d943998181078a1c62017c0a102f21c841128735015a19b4059806b121e005400b802f0e3e06a40bf81cd09e213040e0820b041a080c391417f886610e441f872c815b1cd40bf80c30e3a05cc38c81770e660f1c39680c50e4a02d405080ad03e61cdc191842103cb12341d2417f82fe05e4390815d03ca1cb421c8315001208c411a872883cb05e4390817f02ba0794397807506d202b439b822f0e520dec38c88ef0052042a1bdc23104ee13d4219820086d30c8c0f9417f82fe1ccc1b2872d06c21cbc0f2c45103e505fe0c0817703c905e60ae81790e3a001c0b9817102ee05d4336890d0e361ccc39480ad00e21cdc39381db03b21cd4392871f018a089c1b4417986f6057408a80ad03e6030c38c87370e4e05fc0bc818103b2076c394871b0e661cd438f8725044e01c41b4c03506d21cb418a836511390da62218323106d096606380c50e3a001c336423582fe060c34f871883e71cc4486812102e61c72056c1f3015a1cd20f9c36906c61ccc0c0890c815b02d405080ad0e4208cc21b81f30e32243408a871d02ee05d4399872904ee073c27b8519078e11c4210872d090221ca0f9c23302ba05cc38e80c3078607ca056c05500ca057411a80ad045e1c64394817902e61c6c38e8071018614bc393850104b10d8e1b383630e5a1cbc228c32310a50f0e184831506361cb444b872a846b08d40ba871d022a0dee005866c846b002c336823500e21c6c0b88317822a1c7211ac66d0e5208d40ae81150e4e1c740ed81d902ee1c9439a871f0e660314241803506d2155c44e8545062a0c6c238872d0e5610cc42043078e4a0bee0ed872684b3076c39282ad09060962117c17505f502b605a80a1015a19b411782350e461ca44a382fb82fe07962c6871c836b0dec18340438e560b0c2294007800e002e0ee8726800f0344390800b000e1cc40f2872d064e16740da890f0e46005c017871f035a010a0f2c0070e62154439985430e56002c39087350032017421c830d05860d9417d852d10ee12fc391824303ca1c640b9881283cb001c39885510d3d001e39a81e50e5a002c00c80d100ba0c5c05983c5000d079619281e4862f0dc447084db0e320f0c39941e58e42002c2ce8723035a0344487806b0e3e005c017804392a210cc25f84f109821c9c0e081e51315002e19587350e421cdc39585a700861cc418b81e30015010e39b85a70e6a1c8421b80430e3e255427b855908a1010e021884e8b4f1cd424185248017002c38f459f86120c6c18082c90e5516761bd80d100ba01ec12180b909b605dc38c873307861cc419381b5002e23ba2c8c59101aa19b22c8c1ab0886)) (q (ReplayFast.packedGroup 6 0x792097c3b7025d0596210857680ff01fc0fa873e82c3013c1db88610201057e3e587a3022a1b520a9c24503a901a619a806908ad04de251840908f612c2097c04f0ec60bca03fc07f03ea1e7c10987a682530b5417f410981ca055a065c0cb012903d625184b481e721d425a40ef86c2241a069c157008e0552063c04d0092056204bc0e5028102463a4834b0fb5023e0658047012101d632b84ff0cbd01ce203862680c71184177406183061f0202fc2e907790176014801701f5016603e8061048e1eea02bc07d06ea2442004c0090eae1d341068752808705f41c7403588c2119c1d0402f85c60efa00fc8dd0775006e067808e8017092448940098012203c10887f08013084c10787ec800f05ec0a94005847a1234137400183821c640bc801f000a1cb4031800100161c8411280070cda096402a800906da006c39a80190172090c3918073005e136426a84cd0866237c420872a805f006c002872d00c60db40048735003202e412480c70e51006e01780050e5a016401a872f0e6e0014396836d0012018c01780570086240c391845500161c840d6801f0002089400d84bf09e213dc29585310a3207ec237827f09020e841a4833b07ce04a40694057806a1cbc03a80050e5a0db400f80630002002c390822504b2002402e84d500ae08d202ec0050e5a00bc02cc433106d015e00f800100161c8411282590036002409784f480871ca40b781610e661c7445087c1108900be002802f0e5900d6002872d05a2002c00480070cda006c01a870100ad00d600284e6803f001c33681c1121a070438c835d000a1cb403180070cda00241b18737003e1ccc1b0872f0646220417a811508ea22fc38e401f86c61cdc0e08719000a1cb4003832301e6126410040058036002400280970212007a002c0070cda000412c800b0e4208942a380050e69007e000800b0e420894003866d04b21c6400f84330e6a00142b783650e5e1ccc079841f078a059439881591179007e38c800100161c841128259003e1cdc21d8367069a041427a401f8e3200040058721044a001c33680090e6a0dc421c8315069a15bc2b6872f0e6603cc20f801f0e4612fc43f84c911be24343958329069e0e7a00fc9810a3e007c2db838d12e5002e01a823f0e46091c39b800104b2001c336873509060fa438f81f900161154282872f099a0b2c46f872a806b018400488810e5e010c01a872c80870184004836d008500d60308009006a1ccc1b78043898602e201ac0610e6a0004003866d0012006405c83710e6e10d4114832d0add002e111825680031c9439a822b00020064004843708721cdc396823d0851000600080070cda017c00d8009121a161c393871d056e2232000c00b0e6e0064003866d0012017401a8721089208cc02188a501721c8c07a823b00e612fc39484f300b2070438c890d02d609dc1b1800080b3001c336831b063a1cac398865906c6016439940358032001c3368009114604dc39681d70e3e03bc01a413784720064004856080bb01741154035800e19b401a801b0012238c39783750b061cca02ec00b0e6e001c33680090466010c452872301ea12fc43f84c900ba1cb41b3800480bb001c336859f000e19b4033803703821cac48682c906420c02021c2330032001c3368009016e0d7402180050ac21cb2002c3150009010e00380f4801700640048020800f14940f18735026e1cdc00c805d01aa0024021836d01721c7c00587350906088412c80070e3a10dc0d481cd10b613cc10685050e4615a41208728826f1cd400c805d01aa0024021836d0172096412680070e3a006c123824304921c843918729055a078c38f84f909f615d4097c27707d5010e06a87350032001c38e805d00121cb409780430e6e0dc405c82470486092439087230e5212fc27985050a0615fa021c72d0e6a120c1958042825f035439a801900ba002421c84350e421cdc123889282570b4c1de40f58cda03be0e080c30e3a096439280090e4e0adc446890c81a7051438d40c782d60cdc38c405782122432010c0db018d006e014822f0e5a034c38d801b06ba0d941af81cb0e65006e097872101ea1ccc117872d03821c6400483c50e62006c12c812b0e4a02dc20d8231047a08dc20887370e4610ec0e8878f02fd006e117872d03821c641e2873101ea1ccc069871b0036008402b815f02d61c7439488e1083a028c05b8849054204dc0d140dd835a256202bc181025e1c8406e8729045e1cb42a3812f0e42034c38d81c10e32015c077802709aa15cc39181a90516218c47e871f0362082c15588710e490376117872d03821c64097872104ee059c0e7873701ba151c077812f09ea1c820e7c12f0e4208bc39680ef087613d40c0c0f50e66034c38d802900ea1cbc1ba818082cf03d439980d30e3600a405b816700ea072e397818187e20d1a0b3c12f0e42070438c805701de136427981670e6e090c454872282cf08bc39680ef0876073a097c12f047e1c8c03980ef04721c9412c81c10e32015c122872902d6137428b81670e3a0ab40b58105053505fe069871b045e1cb41f383f1067a1cba0b3c12f047e1c8c03980ef04721c9412c81c10e32015c122872902d6137c29982470e6e02dc07a873301a61c6c117872d078a1cc420e816510921cbc1f3833c82cb0dd4472412f81ea) (ReplayFast.packedGroup 6 0x47434b44f983ee1a1434444f78fae0c5435f44f5891a0c9a16cc2d90d450c1605188c8860708ec2a040ad860a0c0c05280ac82cf059c19344f3804e004c0e444c18ffa0d9440144bf89821ef2169c8a105a20c0c16983f48423084440642df8392253c417409b8002026c109877a8257017409541e580ba0b7a0ddc2b307c1013602681c8805f06ec0f2802e80af015c25f44f1926206641c9824107020ae2177c263033224c440a8895049a255c17744e7843a1af2049c4d901260512272c88f129d11261d481d10891138e06a83a089bf099c12e894101710d1e4a08347057908c6118857c883b01e420e42c985921f021ebc09d07ad0ade49882b688a31144351415b82b6039435344dd88fe25f41bb837d0b7d12be3dc84b0880724c420184ae89b7235c258438d92620aca049c093071913660cc8944871b0664084838c868f064c1a344d588421f52266c40b01710d7e0be80b8843309dc0dc420986e20d7a021c0430e05031e063896a8093012410c41bd837a0822262c2a111a9130e151813e878b02cc05a82a307891306327847e897f0ddc25844bd919e1502123c1d502a6091a25dc5950ed61aec08887908663026c3ba430b86620c2c3084187831a061c2e442f585ea22842e0443b831a08fa0dbc1b7087512be03980b88933124c1de4489861e1efa0e9c1d303d101fe03f8111010111c620d835107e9078e0f184710d2911ee11e826e86330dc448d40fd876e03f20f1c1e302361d92185c78b06321a4c18544758fb61ea4382447191d61aa215cc321057111be40081190f4510de23784370872206a237c7fd086a201a036c06d0db210d436f406d886e01b2185c3190615116e1ab839c88af0f1c40d4455910e1a2c25a44539036201c21c882088630b942184451805204fa226c94b08e6101a123c247096511260d2849c888710144a441898312178a045c08b017111063e1888501c60dcc0b987890e26046c3f34131830e1102076c10b110a03b409843c98886061c3d9865487570a7c1e441a5892a069216fc3ab05bd111e02a84ba838302cc0e0423384661b3a222c75d1109110e2ea818d0bad11060c685d0887f20a4418830f0e29069624d81a512c110ee4ba84488593252c15082c882130664084870a8433086447d42598946096216ec29f01e90036006852705b50ae642c82bc83470dbc3d2400f81f600b416e800e827b09f40d140f9827a03e2058c26903de07b405882450571074624881d0834b10140d284b4869b128c14f895f049e20cc259817d069910ce1c78135080a03ca214c04b0e15074624b840503a2095a0dac1b5116e12c21ebc25b03360af20e3c2e507ae006421481c7077110c61eb89390852071e1d583ad038d10b613184ee838f071c0e1802c885724142d78430885310c424b83b8872b186428d4383872a0e0c05c40938026024a1ccc3a909390e1e1c38399017110761cd80b8880f1124223837908550fc6028896882530db4094428783e20a1a1f6c40f0d1e05ec22641d79076050404b81d6850f0cd4093828707d90fae230801c87d3028c46943cf919612da1e1c0f507850f264c88320878b102c1e1c47f096d0e3e3538145081612d21c6c14502ad0bbe204840b05420bba0efc1df06850e260c1839c870b0f8c1df4229893e08a43de437b924a09e2158c297031a0ac413c400781e6001c25a4375931204a21b4c191115a02e21b3c17b02ea1d741ad815686c703640cf435f86de12da1aec267066d0d3e05183a0869b1bcc0a0827310cd0d1e0cd80b8856f205420582b6849f1014127422b819a0252007c00f045508be007822e8453003c114433d801e1f6202bc00f00ad0cee00788808043003c010400b801e002a163c00f058d0cde00788b0865b003c4b84327801e260a12dc00f04b50c860078798862f003c3d54307801e204a17dc00f0a690bc600783c885df003c2cc42e9801e10b2171c00f0dfd0646007819085ab003c2b142c9801e238215fc00f11890ade00788b484c3003c13040b9801e02e2159c00f070900b6007802c855b003c41c429b87220a6620289610ae20fe2146c00f1266123c1cd83890f322252145c14307f10a0624984028483003c251813712e108261048975048212ca13bc027079d09ae24f83d904b3003c20289330452095e20284b0849f20cc249829f01ea12dc2de83f50e06117c27e424d880a108a11fc4c5083102be4b783d9015d08e621c8746846f11b40b74235875220ea118c49307b6116a117c0790b25024604887e4845b0f5c1df422b90720ef2114c4b5107a108a112c0a10146101415484b68403106c1ce41fb86ee0d0a0d2c17b051206920fcc0a1016a0e920b6c29f0519058e0b1816d0f39026e04d800083eb036c1d241f3814a02d40ce41e5875a03ea0f1c77311d61e720ebc2f1077907462ad83f4839f258c43441b1892e06c20b2c32302c9059e06d8166800b036c00241cd806225fa047c151011d072e197814883830a9424441b1875e1b120d6c0c511c506a6089865c82570b24095416586da05920d1c24f03d9010e1f88042809f03ec07f804f11ed05be323862911b605bc0d182070739068e231863e832b0a5c13c418388ce00720c0c267032a0afa0bfc40d119905e6152829082df05bc4a6864682df18a41ec864682d70f6447c416786e2)))) (q (q (q (ReplayFast.packedGroup 6 0x54202800b0d1e12d425b849308d60fd44b0833305a203ac0b880d900b2191421088b90056000c21c877f0f5a044c40b402b8f5e19342428650801700ac202800b0146029406884bf0061002e0ba80151266101401b800b04920ddc03382a8806f05d401b8245080a1ef400a827d04ae124c1fa82d1007e191201bc40504ae124c4b08015126600dc05c402b802a24cc06b802b056a05d4171806d04ae12b40ce406d82ea0054202837700cf1adc0ce402b81ae101425a84b7092608f41fa8377005500de05b81f302720f3a018c015027900ae4998405045e002c3ef8960802b021420280150332093c0c9828b12660c5c25a849312c20ce40148351068500560428405049e005401584af096e0a8c1d58393018100ae00a8085049e101401580a10726030414c402b805602141d582bc80571014499848d01b6008412083c4802b101400a8895096a12dc11e80db00e10056146824d010a01d4202824f12660a8c1d582a106d202ec1c9839701b60354067857b02c2026400a87bd08860b4c1a1820500560b040a9806d00de00dc0188067099613b416d882b104a08cc404406f8c9225b430b406d80de01b4322406f8e2a1c3437887170d061ba436e816306ca01bc06e4037806e04542448474806f07143f04031806200dc3ad4015813202141d583970726074412784ab002a03140818398802b02141d580cf02ae02641f98405072607442c7826b105a127400a8276813302141d58397049a101406d84ef0b8209ec1f0408580ea101412780b7014a02d41b5838106e202141454075880a093c077807501f20fd41b580751266119c083407581de11941058405055624cc20983e7028e0bbc0cc828d026a03b415082f105661844085836904b60c840e580eb01760584080849f0946031c17a8075087e058c04c818f021b1f843ed830f0d8d026627584e90a0e069c20085df01320952080c40502020fd449980ef026a03b4150824f02160bc40e881de820726241a1410192661014077813501da0a84127810b06d2096c08182b3051a06642c7849307520a24273810109b6087c00a81b682170a040d14107880a093c07780f907ea0d0c014813f0672028412082b881f3124c1d884c3096903be202896107f212bc1d7846703f503b644a820904b5037e11b864881a70b3c45740c987ba23e2063c49f07c103161f0824c818311440a140bf853a0af205ec02701f1024e20584de811f038c4bc80ec8073055c06980cf00710216258809300e3124c201406b817e03043e94065808e03940a780fa802f00ac00b81c880b706544928782806703ac345803280ab0644024c40504ae092425a403f8006247c229403d883e183a01cc35b006a23d2019c97907ed00361be80b8800700f43e5800d0daa041c01e87cb097a1084001819f117a05cc40187a300660c8c1e387fc806700f43e584bd0842000c0cf802f83f2117c30c4003828e00f43e5842100061d3c00686d5006202f4017814b0f8a08543fd876f00660c2419181cd100a07b43fe84c909960b0c29484d111fe02144038349063100ce001874f001a1b5401880bd097a210c1d2880306d6057a017c03d0f96003408686d4801b00f43e5832b001a0cbc0e58421005e0e141f2402f88420f7c24c84a6801b00f43e5800d083e200c400802f100200f43e584bd029201ac3bc801302260192017c32507821ff2006c32b001a1de40a483250ffa00bc40084a9007100be01e87cb100223dc42583c11005003607b803d0f96200408987a3108e000c075815880070d6c02a803d0f9600bc0a88779097a003436a811f006620040b287fd00060e7c1ce836b06e2123c3ff8807100a1fdc21a81ac80070034001804903d5000e01e87cb005e05443bc800d0daa047c40081650ffa0ca43fd82c3100a0c2408887a30d1613040a687c5022e05cc019807101be01dc3fb80c5088e22740018221060e10da006c055007a1f2c017814d0f8a01c40a8877901be12f44a9803f06560324184832f064a1fec1df88050ffa016c161800d0fee11841d1810b06e2120c4034055807a1f2c01781510ef20534210835b1002031c08f86d5007e086c0f3402f807a1f2c25e802f0daa01540cf8421100211bc08f810f0ef1015601786d500aa0d643fd803d0f9605740b8817702ea05cc3e288030ff21e8c03881110ef2159404787f706920d4c06282270ffe0b141b084d701dd00be01e87cb12a600fc25c832f0716200401780ff108e1de408987a2822f05a43458802821f011c0a8885c821b1de4088810d0f45042e254865a820f2004237811f10f61de2032c1070f4500f603286d502161e8c08b810f1002072c3bc400d83c2085c3f487f5007a06ac006410b80ca1b540718779023a200425e810b002626320afc3410ffd0196032818502361de4071815e897b035406d81ec88f7127c3de88c70965115e23d84bc8697207c22b87b086830b141a580ef0682021227ec3b70b5d0dce18488370f7e043407183730fc21e1c08d870c89f7117432443318c0a18ec12885dc85e70ed4179409b820a198a03fc07f01360cc227cc01512cd13de13d86428233045c08c86c686eb13dc186831b0d81032e33380cb0cc10a261ba82fe84ef0a2413a421d851224020d9c2770365031e10e80c683ef05d40bb868e83531a440fb84f90352) (ReplayFast.packedGroup 6 0x33c05d802b004a12040838049006a03f408f831503c5047e3e887c70f9a1f8c48487dc820f0094004831b062a041c03f411d80aa0f7a08cc7eb0e96083c3f74107918204bc02e889f020e204208bc27d009b030422f87c100c2252c0898117005604540f781ed09e606bc02688570b55045e1c38245126a0dfa08ac3050ec1030608a80c1022e128c2be8596822f168408ac7c1057e252a060c45d0182190a089c00309a504461d4803c821f0fd401e410b88be24c447884ef06ce08ec178410388ca13dc21640c7853e0a42019c59b007900a61f881e900662222001c0c7021e000c085894d07b21d8c42680ff08361ef41b8864f093e12d421083dd02060a9c495803905e200a424e84bf084a11a2063c10b129a0f641ee841b0f7a127c07f83710836108406380e50071031e07f84b500060bdc063410d92620cb4067870a8217040c24f894d083612d43de810b08420f64443810d022212ec087862b04a221ac3004111820625341ec85da821f253420d848b0f7904364a6841b0f7a0dc41ee83d90916138c231862482170dc406d83ab0009041e3f982130eb1040e4a683d908ca1892080c3b3093903e6001803c81e7118c32140ef86da0152076c8ab111100f601e80ec813f0fac1ce403d8c4218d4317845d0c6600f4005809f004a17ac1ec80ee807b17ac04f862f08ba00f420982b1071217da04cc44f004902161ea8024807b021431a803d0c420f6404c86330bd603be08283d30612129422084a1089e18c2076c0ed0c0500f600585cf0bd618d40768603031600f43b6823e807b0a5434783fd007903b64368634813f0c240424025804a03b430a402582de185c308846508c60094235846d04ca184a012c0ef0bfe1764128860b01e6185c07c82950d1e0ff4012801d0016172c243818b013d00960018025010903e607785ff055e249c28e40f381e6119430840f38c22117430a80ef0bfe17cc2ec816f03e2094426385e681df21b430b406f853e0664037807281db117430840e9893e18b2070c00d12ad0346006895c812f0864123400d853e258c06880030332066c04b883309660704006409781a20664436829f0336261c249849502da217c31680030282009c04b83bb01c222f40eb84b708ca109a068c86d01a2037600e80d788ca190a068c98706c5031e0ad815680e706644988895018e10240394015826e131414f82dd12c6005426640cd826e1314251839305e2102c19640c7857a0aec49d835c818b0ffc01e40c1927a076c060406180c2252a061c17b02fa1a3a060c49f089902fe1cf860f0e11008601083268133117431740858c6a1884103860c80eb083c10987ea80e7008425b407186de0d7a037c0b3053a04cc05f815502ae23b448b829080d7187c2e980830bc1019e033806b0e9101b60a4832b0779019e061825280af190408c8056801b05dc006405b86f2214202cc0a31121015e35481210f39015609582fe80a308f4181404f83ee2232024c1870312171a01fc051111100f61e88536806f088c0d5890a806b0dd40864033859a0bca018c003071d00ae06c803c805305ec10e401581420f5a005c00b08ca18da005c637002a18f400585a506621814250816f0bba11542f6810500b6118c2fc861b003a17440d0813101061e4439c80cd08ad002e31c863d002a18ec2f68105129a002c19f8622802b117431b400b889e0be41b9400788ce11841ce4003880a00a400180070b820d544794007801618b2001c0070016000c25184490c59001e0148003094624cc09b80550b360054202802b00620d4c0034031800600a4221847d080a03d409b8933053205ec1b4402b800624cc202800b088611f407a82590b820fe40bd81ba805300ac005800304b2128c014849b0752148c16c402b880a03a400184a3002a17041fc803101fd00a6001844308fa101407a84a3002a24cc4b0817b01e60bc429f802a8017000c09b8405088611f4005893305e20a6425180150052163c018c139086500a60018259127e002c49984a3088611f417881d10b1204dc20282990172033c06a80db07ba09ac07a8015034a127447e80ff0362076410f807f0bb5002e001825907ba101407a894b02f61d741a883f8800724cc202810b0006127c347864f00160e6c163817b0535002e2028003021612fa001c0150016000c126840504fa00a419780330b5500a61f085c1059623ca005c003049a002c1c883810052124c2384029809211fc12b400b801600c412b837100520a62018c40509260fd4015c05d0d4500a620284b50092095c0bd841d08fd002e001824d03960054202800b092612b41fa807306d611c41a1802900620894015845d074100c6202849307ea0dac039893309560b541a784dc8057005420284b7044a0aa411d8245006a005c0f4402991b21d8a005c405096a0054005817b027203ca005c25706e20124202829b09b5000e49984050006002c0cb814b12c20fe4249804900ae0152005c003080a03a4210804e800724cc2028003084208a2001c01500161014322802902ea00c412b802b09260fd416b82d10552091413e891f000500c60148175002a002c499847704920bec17180d1027900ae00a840504ae124c1fa896105a203ac13e834a8053002c4998405096a12dc249847708f20fd44b0819105ae0ce401485b88017)) (q (ReplayFast.packedGroup 6 0x140068015052a028c05283c2802b03e4002816f0b42178432482410c8a010c23685130bfa0a7c3db85bd096e1d9c1218826800300642788019005a0014324816f0002225449880f905420a8c15980150946191430f846d013224bc2af8555011e10f200ac2a312620a841598199034600e408680e5002900c601685d2805300b40144019805a0064014c0290c59006600983fd000200b430f85e10be203e420580e10bfa00642e9828702dd00660828895052a0a841c68279012200642864013805a03ca000c00104ce04dc1d5809301e9000612e89410002010c178400184ce098c1348001012a06fc10d804d0026011c00a875d026608b40748030800300b412e826704d200042e9804d0e16042415b8035002a13f424980e912721d7200ac0f900e60a7c03d4001828e00b41318269002a011407486450c9201ac2f88001020a038c3a38643038e0262022c147005a191412e8263002a01ac2f8800109f201740ea81b508aa04143a282390e7900d6026810900de00c2016c0c902d6169413d8015005a21ac248803501fe10ac0c0846301ca0132016c02d019209ec0228103021611a2022c0c902d6169413d801501fe00d63c080350efa15343bf80a70d1a03540224035813a20dc3bf402d819205ac2d2827b002a11743b880ff072202c43c082ed015a1df404e877e802b0054001862c802b001400a40198a760f2a00ac02d006a03dc00a8979110a0ef41ab875c802b015c07b8019077a0eb424980f7002a20cc0188154803305ac07b832b0032078a02bc0f708360efc211832b111606a2025c02500ad00d607b822d006a0052016c199002b05ac07b800501f219242e9816f0052178400a8645008611b401685130bf900b60b5816f08da00a407c895f024a08d403483bd0c3e0b9c3214015802a00a60b580d6802b03e40b585d3002a17f42d0816f0bc20a1c066861e802302040538010804b0094014801906522302012c019005212844b7800508b5006600c82eb0c850066321802908ca012c172842505c2028400c809701b6036406a80b3055a00b401280a90212128c22a829f037a039c48a85ab03b201fc2f040a981420b9401280db05ce00141f480a88167070c0e94025814209f401240a9814a0d1a04bc0050c860b9c1728029014204dc1d04025812e0092050c005015100a60148005014202a63da8642805300140508019015207e41ce82e7129a0ed4195849f0042119c030802881530ca44a640a181420b9400186428143000c3228643013213ea04bc94308420edc19585ab0c8611741738444804b0cac01280970dee029c18f8816812f0cac012809701420c7c37a402586561be4054881d004a0c7c40c40a986561be426a83b702361e02041c36f11a100362f8861f010602a400685fc8157044408740838be217842e98349010602a42fe87b7053e255c075822b020a1d0a054c0f90ba6049c1bd8284804b0c4c01240a7862a0092050c311004902761868024812f0c74012409187a60092047c2f9004902261f3834480f70f9c0a2403d87ee00f203ac3fb007901c609d803c80c7103c01e405b881a00f2028c1390079013e00284be809b040c26c4043800a0f1200ac015069900d60818428805700140214023879a23a200fc08f0be209f40828664802f00144bd4011823200443a8820d0ea9004603a8210800b0014026400f806a0092002c461000a00ac41a8011048e0184138845d02260074015848b001e0a4c25883ef0045004622e849f0c850016230800509160a9c05080b3014e12dc03881ce801f0a9c05981cf02fa16f2002c113000a02a405b8479099e0a9424980e9096e10441f5845f060a118400f825f0496004405e81ff0082003a008c4cf01d21174230849308f20a9412581ff05be07a2002c0050706005c2308010802f0a7c006895704120982008c011000a0e0c089801d070e0e5426984f5017e029422e8113003a00ac0f484e5002e0c0422e802502260f2401a4023828220ec078826c8023044c0028383070e035405f84d2800b1184002898f0b41001603d8079018e0044002845d0c86127c25287bd0112165a008c011004624740f4404d88c2018c269849f00561174026805b0122025c02781e900a2001423d40918366005c2798275085e0402031c4d3093e044c252805b065e0f7a02dc4d3093e15f4026811300c61a3c42a805a80c7134c027889b093e15f4089805b88be02fa027c86d09a50136269849f009a11742be8624809b134c24f84a509a6127c22f8113009a150405f886b1135013601584d3093e013c1d48061009a11e40bf892908ba02e423080ed067a016a030c1b9048d016e06a81e8809f044c1ef404d89a6044c1f683de805701343e0802b128201842628387053e117422f84a31296044c164836f0ec20a2444283e30616034c0d4404d8b4a00ae22e84610056008c00881c9003202ac04e807d00ee01ec03c80c108be044c1cf80090b0a162c460804f00c60ca4024809080571f044a5806108e600ac1c3824506fe1c0417e805b0c8500ae23984a31296101c23980c108be252c089860f019e02ec3e0811500560c14026836f0946018424081d9074e0aa400e811711821a2c08e86d705b203f404080490d6a1aec36186b912121b2207ec4a308be11cc06086d705b223044a581130c1e) (ReplayFast.packedGroup 5 0x20c03e4013802a02ac009803506a2005c02e8342802f000416583bc802b001403d801500e2080200ac07b00e200040398061002e119c23180ed007207a2009c011000200a4016801d00a2055c00a806300b6004a008c029002201ec02680710055004603d804d00d100060148493010a01dc0388001005601a2000c493010a044402b803100020044027c0830115000624d802900020a9c1474011892e124c02b80110896021408888d1009d015e249807700e2126c0944031892601dc0388085010200a40078019005600c2014c02900060062014c0450bf6015c2f7800300160a5c0144023808a0014001839c8033118c00c401183ba008a004c011001101f603e8371009d022e1b8807c80d7036c035403180620f22000c0c3000100860108000809300c4024404f809e0002044c1f7000102164b7800081032464000407f8062256a03ec7bd000101ee4a6800080f3230c0004077894a000203ac4a1000101ce24f800080e30f6c000406f80621802035c03104dd01a601881a080af00c4303405380621792026c3d9000100f601e85cc806b02d405280b706de00d2022c2070001010e0578000807b17a401880010006127c30086230316068422a809a8007000c000401f80621804311801f11d100e60b38000806b0cec055403190da0002015c183013d008e49f8000803f0f443114019800208c42d1401780f20062000c0f3002e15ac285801f00020f4401180050c92106420a818507fa17c413c82950b75007e2a48017800a005c324855d0a2209fc32184650bc205bc2bc8283003e1162011c0010056008c01885490a1e0ffc496816e8063008c00083ff07a21052011c62d0062000401c80230aa614843218609031a014c23285e080470444321860905ca008c1dc40318002104c002839c8057005c00086530562192a000c0050c92035c0008609002e09fc2bc85e1025a17c200fc295003d0006000800a803f11ac2368030802f007c07c800b0bfa00ac06885fd003e03e406e80d7002e174a015c0d70bfa007c316811101f209f4070893b12be099c038802b066e016c087401f806a17f430f85d301ba05bc19a801f0c8a04dc044800104fa19aa00fc61f0bfa00d42e9816f01ae001406f8069024a257c00f4039800a192201ac03501ae00e400bc413028e00142f086490c1201ac128818b002e032a01cc03501ae051c00285e10c9218242d0806b00160944321862d0862153c002866101b6233c10483a0806b000400580c50be100c64bb8644805b014401e4029810a10ea00cc07d00e900560fe8178802701dc045400d81ca1d9a000c013000200c40148019005a))) (q (q (ReplayFast.packedGroup 3 0x1f3c01d8087006d001600b8011002601e403a8077076e005400385150082003400780011156019449b8085000a00841ce81e908ce0e9c0048048802f004c03c8075010a00ba006c007002601e400a805d10a60bfc44f80ab016a0032003c01300ea021403c80010052005c13980070119005e009807500ee01e400a84f9076e0214008889901f60104023801700aa003c00e839d00b207d423380490406002200ec029002601d4000846109161b5c0464017802601d404280b5009e00d200ac01300f200a403a80850055004e0088013009a00041dc832b0086038c0254013808a004c000806c80270014022801303f2) (ReplayFast.packedGroup 2 0xcc028808900fd00160038003000a002a003c003001601ec1e68001031a105c2a5853910ca17a2002c0c500a50006000845f00450006002801300ea021400c801500f20044000802904fe0e7402c834908ce079402f83bd01de00fc035801b06560094033892105d2009c101800900921dcc3e987c90e92)) (q (ReplayFast.packedGroup 1 0x14037800300f60f34000800b031a041409184e10aa6007a002c0010012000c00580f7000a00f4000800700de000415885f4801300042f440078006) (ReplayFast.packedGroup 0 0x85e90002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15023 : (runProg 6 (evenMask 217) (s15023,get4 s15023 0) p15023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s15023 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7593 u28 28),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1070,(R Z2425 u63 63),(R (R (R Z5342 u26 26) u42 42) u90 90)⟩,⟨Z265,Z1461,Z2878,Z6725⟩,⟨(R (R Z490 u76 76) u90 90),Z1814,Z3545,Z6859⟩,⟨(R u71 Z749 71),(R u104 Z2058 104),(R (R Z4060 u26 26) u90 90),(R (R Z7135 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z7768 u28 28) u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R u104 Z2498 104),(R (R (R Z5374 u26 26) u42 42) u90 90)⟩,⟨(R u71 Z320 71),(R u127 Z1588 127),(R u121 Z3046 121),Z6755⟩,⟨(R u12 Z564 12),Z1846,Z3619,Z6888⟩,⟨(R Z807 u76 76),(R u104 Z2079 104),(R (R (R Z4308 u26 26) u60 60) u90 90),Z7204⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1169 71),Z2657,(R (R (R Z5405 u26 26) u50 50) u90 90)⟩,⟨(R u7 Z337 7),Z1659,Z3327,Z6786⟩,⟨Z647,Z1902,Z3739,Z6906⟩,⟨(R (R Z887 u20 20) u50 50),(R u43 Z2194 43),(R Z4695 u117 117),Z7277⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1217,(R u126 (R u118 Z2813 118) 126),(R u58 Z6057 58)⟩,⟨(R u1 Z398 1),Z1746,Z3439,Z6818⟩,⟨(R u7 Z713 7),(R u7 Z1992 7),Z3806,Z7042⟩,⟨(R u84 Z1008 84),(R (R Z2292 u76 76) u107 107),(R (R (R Z5206 u26 26) u60 60) u90 90),(R Z7472 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z7610 u116 116),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1075 u117 117),(R u127 Z2435 127),(R (R (R Z5350 u26 26) u60 60) u90 90)⟩,⟨Z271,Z1485,(R (R (R Z2904 u40 40) u54 54) u64 64),Z6733⟩,⟨(R (R Z541 u76 76) u107 107),Z1818,Z3572,Z6865⟩,⟨(R u12 Z771 12),(R u104 Z2064 104),(R Z4240 u117 117),(R Z7168 u116 116)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7815 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),(R u121 Z2542 121),(R (R (R (R Z5378 u26 26) u42 42) u90 90) u117 117)⟩,⟨(R u71 Z325 71),(R Z1600 u91 91),(R (R Z3120 u122 122) u128 128),(R Z6762 u116 116)⟩,⟨Z615,(R u104 Z1855 104),Z3642,Z6892⟩,⟨(R u1 Z814 1),(R u121 Z2115 121),(R Z4416 u60 60),Z7241⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1175 71),(R Z2662 u116 116),(R (R (R Z5415 u26 26) u60 60) u90 90)⟩,⟨(R u71 Z361 71),(R u65 Z1689 65),Z3351,Z6792⟩,⟨Z654,Z1924,Z3759,(R Z6944 u116 116)⟩,⟨(R Z915 u90 90),(R (R u43 (R Z2210 u41 41) 43) u59 59),Z4930,(R Z7409 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1226 84),(R u118 (R Z2821 u117 117) 118),(R u58 Z6509 58)⟩,⟨(R u65 Z422 65),Z1756,Z3469,(R Z6827 u116 116)⟩,⟨(R u7 Z720 7),(R u7 Z1997 7),Z3825,Z7053⟩,⟨(R (R u84 Z1019 84) u116 116),Z2310,(R (R (R (R Z5317 u26 26) u42 42) u90 90) u91 91),(R Z7491 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7705,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1082,(R Z2449 u107 107),(R (R (R Z5357 u26 26) u50 50) u90 90)⟩,⟨Z295,(R (R Z1497 u94 94) u125 125),(R u121 Z2955 121),Z6744⟩,⟨(R u12 Z548 12),Z1826,Z3591,Z6878⟩,⟨Z788,(R u104 Z2070 104),(R (R Z4264 u26 26) u90 90),Z7191⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7830 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1146 7),(R (R Z2610 u116 116) u122 122),(R (R Z5392 u26 26) u90 90)⟩,⟨(R u71 Z329 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6770⟩,⟨Z626,(R Z1868 u116 116),Z3663,Z6897⟩,⟨(R u65 Z843 65),(R u121 Z2128 121),(R Z4464 u60 60),(R Z7256 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1197,(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R Z5506 u60 60) u91 91)⟩,⟨(R u71 Z365 71),(R u65 Z1698 65),Z3373,Z6806⟩,⟨Z689,(R u118 (R u104 Z1953 104) 118),Z3763,Z6975⟩,⟨Z943,(R u43 (R u12 Z2249 12) 43),(R (R Z4945 u26 26) u90 90),Z7437⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u121 Z1279 121),(R Z2850 u63 63),Z6715⟩,⟨(R u65 Z430 65),Z1761,Z3500,(R Z6837 u116 116)⟩,⟨(R u71 Z733 71),(R u104 (R u71 Z2013 71) 104),Z3832,Z7078⟩,⟨Z1032,Z2336,(R (R (R (R Z5325 u26 26) u60 60) u90 90) u91 91),(R Z7520 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7752 u28 28) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1114,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z5363 u26 26) u42 42) u90 90)⟩,⟨(R u7 Z316 7),Z1574,(R u121 Z2962 121),Z6751⟩,⟨(R u12 Z555 12),Z1833,Z3613,Z6884⟩,⟨Z800,(R u104 Z2075 104),(R (R Z4282 u26 26) u90 90),Z7198⟩⟩,⟨⟨(R u1 Z42 1),(R u71 Z1161 71),Z2623,(R (R Z5398 u26 26) u90 90)⟩,⟨(R u71 Z333 71),(R (R Z1654 u94 94) u128 128),Z3318,Z6781⟩,⟨Z635,Z1893,Z3719,Z6902⟩,⟨(R u65 Z851 65),(R (R Z2183 u110 110) u122 122),Z4535,(R Z7270 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1207 u20 20),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z5772 u42 42) u60 60)⟩,⟨(R u104 (R u71 Z369 71) 104),(R u65 Z1704 65),Z3385,Z6811⟩,⟨(R (R Z703 u94 94) u110 110),(R u104 Z1963 104),Z3799,Z7009⟩,⟨(R u84 Z998 84),Z2280,(R (R Z5196 u26 26) u90 90),Z7465⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u127 Z2860 127),Z6719⟩,⟨Z484,(R u43 Z1773 43),Z3517,(R (R Z6846 u28 28) u116 116)⟩,⟨(R u71 Z742 71),(R u71 Z2021 71),Z3868,(R Z7097 u28 28)⟩,⟨Z1046,(R (R Z2345 u110 110) u125 125),(R (R Z5333 u26 26) u90 90),(R Z7588 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7594 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1072 u117 117),Z2429,(R (R Z5344 u26 26) u90 90)⟩,⟨Z267,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2885,(R Z6729 u116 116)⟩,⟨(R (R Z492 u76 76) u90 90),(R Z1815 u107 107),Z3546,Z6860⟩,⟨(R u71 Z751 71),(R u104 Z2059 104),(R (R Z4192 u26 26) u90 90),Z7154⟩⟩,⟨⟨⟨(R u65 Z29 65),Z7799,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1132 7),(R (R Z2503 u110 110) u128 128),(R (R (R Z5375 u26 26) u42 42) u90 90)⟩,⟨(R u71 Z321 71),(R u127 Z1589 127),(R u127 (R u121 Z3055 121) 127),Z6756⟩,⟨(R (R u12 Z569 12) u28 28),(R u104 Z1849 104),Z3620,Z6889⟩,⟨Z808,(R u104 Z2080 104),(R Z4322 u91 91),(R Z7217 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1171 71),Z2658,(R (R (R (R Z5406 u26 26) u50 50) u60 60) u90 90)⟩,⟨(R u7 Z339 7),(R u1 Z1663 1),Z3335,Z6787⟩,⟨Z649,(R Z1920 u117 117),Z3750,Z6908⟩,⟨(R u84 Z894 84),(R u43 Z2196 43),(R (R Z4716 u60 60) u117 117),(R Z7288 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1219 84),(R u126 (R u118 Z2815 118) 126),(R u58 Z6173 58)⟩,⟨(R u65 Z415 65),Z1749,Z3443,Z6820⟩,⟨(R u7 Z714 7),(R u7 Z1993 7),Z3808,(R Z7043 u28 28)⟩,⟨(R u84 Z1010 84),(R (R Z2293 u76 76) u107 107),Z5240,Z7473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7634,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1076,(R u127 Z2437 127),(R (R Z5352 u26 26) u90 90)⟩,⟨Z287,Z1487,(R u118 (R u104 Z2907 104) 118),Z6737⟩,⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z1820,Z3574,Z6866⟩,⟨Z774,(R u104 Z2067 104),(R Z4248 u60 60),(R Z7170 u116 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7817 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1141 7),(R u121 Z2547 121),(R (R (R Z5379 u26 26) u42 42) u90 90)⟩,⟨(R u71 Z326 71),Z1606,(R u127 Z3255 127),Z6766⟩,⟨Z620,(R u104 Z1857 104),Z3645,Z6893⟩,⟨(R u1 Z817 1),(R u121 Z2117 121),Z4422,(R Z7246 u116 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1177,(R Z2663 u116 116),(R (R Z5462 u60 60) u91 91)⟩,⟨(R u71 Z362 71),(R u65 Z1692 65),Z3352,Z6794⟩,⟨Z679,Z1931,Z3760,Z6952⟩,⟨(R Z938 u20 20),(R (R u43 (R Z2212 u41 41) 43) u59 59),(R (R Z4940 u26 26) u90 90),(R Z7413 u28 28)⟩⟩,⟨⟨(R Z189 u76 76),(R u84 Z1227 84),Z2825,(R u58 (R Z6545 u28 28) 58)⟩,⟨(R u65 Z424 65),Z1758,Z3473,Z6830⟩,⟨(R u7 Z722 7),(R u104 (R u71 Z2007 71) 104),Z3827,Z7071⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z5319 u26 26) u90 90) u91 91),Z7505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7716 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1088,Z2454,(R (R Z5358 u26 26) u90 90)⟩,⟨Z296,(R (R Z1498 u94 94) u125 125),(R u121 Z2956 121),Z6745⟩,⟨(R u12 Z550 12),Z1827,Z3594,(R Z6879 u116 116)⟩,⟨Z794,(R u104 Z2071 104),(R (R Z4266 u26 26) u90 90),(R Z7192 u28 28)⟩⟩,⟨⟨(R u1 Z37 1),(R u7 Z1148 7),Z2613,(R (R Z5394 u26 26) u90 90)⟩,⟨(R u71 Z330 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6772⟩,⟨Z628,Z1871,Z3670,Z6898⟩,⟨(R u65 Z845 65),(R Z2131 u107 107),Z4484,Z7258⟩⟩,⟨⟨Z88,Z1198,(R (R Z2689 u20 20) u50 50),(R Z5606 u60 60)⟩,⟨(R u71 Z366 71),(R u65 Z1700 65),Z3378,Z6807⟩,⟨(R Z700 u110 110),(R u104 Z1954 104),Z3764,(R Z6980 u116 116)⟩,⟨(R u84 Z947 84),(R u43 (R u12 Z2251 12) 43),(R (R (R Z4950 u26 26) u60 60) u90 90),(R Z7442 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u121 Z1280 121),(R u127 Z2856 127),Z6716⟩,⟨(R u65 Z431 65),Z1762,Z3501,(R Z6840 u28 28)⟩,⟨(R u71 Z736 71),(R u71 Z2016 71),Z3854,(R Z7080 u116 116)⟩,⟨Z1038,Z2339,(R (R Z5328 u26 26) u90 90),Z7539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7753 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u118 Z1118 118),(R u104 Z2485 104),(R (R Z5366 u26 26) u90 90)⟩,⟨(R u7 Z317 7),(R Z1578 u63 63),(R u121 Z2963 121),Z6752⟩,⟨(R u12 Z557 12),Z1834,Z3614,Z6885⟩,⟨Z804,(R u104 Z2076 104),(R (R Z4286 u26 26) u90 90),Z7199⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1163 71),Z2632,(R (R Z5400 u26 26) u90 90)⟩,⟨Z334,(R (R Z1655 u94 94) u128 128),Z3319,Z6782⟩,⟨Z641,Z1895,Z3722,Z6903⟩,⟨(R u65 Z853 65),(R (R Z2185 u110 110) u122 122),Z4654,Z7274⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1210,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R Z5786 u42 42) u60 60)⟩,⟨(R u104 (R u71 Z370 71) 104),(R (R Z1736 u42 42) u50 50),Z3386,Z6812⟩,⟨(R (R Z704 u94 94) u110 110),(R u118 (R u104 Z1966 104) 118),Z3800,(R Z7014 u116 116)⟩,⟨(R u84 Z1001 84),Z2282,(R (R (R Z5198 u26 26) u42 42) u90 90),(R Z7466 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u84 Z1438 84),(R u127 Z2868 127),Z6720⟩,⟨(R (R Z487 u76 76) u90 90),Z1788,Z3519,Z6849⟩,⟨(R u71 Z745 71),(R u71 Z2022 71),Z3875,Z7107⟩,⟨Z1049,(R (R Z2346 u110 110) u125 125),(R (R (R Z5334 u26 26) u50 50) u90 90),(R Z7589 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7595 u28 28) u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1073 u117 117),(R u127 Z2430 127),(R (R Z5345 u26 26) u90 90)⟩,⟨Z269,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z2899 u40 40) u54 54) u64 64),Z6731⟩,⟨(R u43 (R u12 Z503 12) 43),(R Z1816 u107 107),Z3547,(R Z6861 u116 116)⟩,⟨Z758,(R u104 Z2061 104),Z4212,Z7155⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z7801 u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1135 7),(R u121 Z2535 121),(R (R (R (R Z5376 u26 26) u42 42) u50 50) u90 90)⟩,⟨(R u71 Z322 71),(R u127 Z1594 127),(R (R (R Z3118 u116 116) u122 122) u128 128),Z6757⟩,⟨Z599,(R u104 Z1851 104),Z3633,Z6890⟩,⟨(R Z809 u76 76),(R u104 Z2081 104),(R Z4350 u91 91),Z7220⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1172 71),(R Z2660 u116 116),(R (R (R Z5410 u26 26) u60 60) u90 90)⟩,⟨(R u7 Z340 7),(R u1 Z1666 1),Z3337,Z6789⟩,⟨Z651,(R Z1921 u117 117),Z3756,Z6910⟩,⟨(R u84 Z903 84),(R u43 Z2198 43),(R Z4724 u60 60),(R Z7322 u28 28)⟩⟩,⟨⟨Z141,Z1222,(R u126 (R u118 Z2816 118) 126),(R u58 (R Z6193 u28 28) 58)⟩,⟨(R u65 Z418 65),Z1752,Z3445,Z6822⟩,⟨(R u7 Z716 7),(R u7 Z1995 7),Z3823,Z7049⟩,⟨(R u84 Z1013 84),(R Z2294 u76 76),(R (R (R Z5314 u26 26) u90 90) u91 91),(R Z7477 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7636,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1077,(R u127 Z2441 127),(R (R Z5355 u26 26) u90 90)⟩,⟨Z288,(R (R Z1495 u94 94) u125 125),(R u104 Z2914 104),(R Z6738 u28 28)⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z1821,Z3578,(R Z6867 u116 116)⟩,⟨(R u12 Z777 12),(R u104 Z2068 104),(R (R (R Z4256 u26 26) u90 90) u91 91),Z7173⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7827,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1143 7),(R u121 Z2548 121),(R (R (R (R Z5380 u26 26) u42 42) u60 60) u90 90)⟩,⟨(R u71 Z327 71),Z1614,(R u127 Z3256 127),Z6767⟩,⟨Z621,Z1859,Z3649,Z6894⟩,⟨(R u1 Z823 1),(R u121 Z2119 121),(R Z4446 u50 50),(R Z7250 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R Z2664 u116 116),(R (R (R Z5469 u42 42) u91 91) u117 117)⟩,⟨(R u71 Z363 71),(R u65 Z1694 65),Z3353,Z6795⟩,⟨Z680,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3761,(R Z6957 u116 116)⟩,⟨(R Z940 u20 20),Z2242,(R (R (R Z4942 u26 26) u42 42) u90 90),Z7427⟩⟩,⟨⟨Z194,Z1228,Z2826,Z6713⟩,⟨(R u65 Z427 65),Z1759,Z3489,Z6832⟩,⟨(R u7 Z723 7),(R u104 (R u71 Z2010 71) 104),Z3829,(R Z7072 u28 28)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z5320 u26 26) u90 90) u91 91),(R Z7510 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7739 u28 28) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1103,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5360 u26 26) u90 90)⟩,⟨Z297,Z1553,(R u121 Z2957 121),(R Z6746 u116 116)⟩,⟨(R u12 Z551 12),Z1828,Z3595,(R Z6881 u116 116)⟩,⟨Z798,(R u104 Z2072 104),(R (R (R Z4274 u26 26) u42 42) u90 90),Z7195⟩⟩,⟨⟨(R u1 Z38 1),(R u7 Z1149 7),Z2619,(R (R (R Z5395 u26 26) u60 60) u90 90)⟩,⟨(R u71 Z331 71),Z1640,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6779⟩,⟨Z629,Z1879,Z3677,(R Z6899 u116 116)⟩,⟨(R u65 Z847 65),Z2164,Z4486,Z7265⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1203 u20 20),Z2735,(R Z5632 u50 50)⟩,⟨(R u104 (R u71 Z367 71) 104),(R u65 Z1701 65),Z3382,(R Z6808 u28 28)⟩,⟨(R (R Z701 u94 94) u110 110),(R u118 Z1956 118),Z3787,Z6985⟩,⟨(R Z969 u91 91),(R u12 Z2260 12),(R Z4985 u50 50),(R (R Z7451 u28 28) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1282 u90 90) u91 91),Z2858,Z6717⟩,⟨Z436,Z1764,Z3505,(R Z6841 u28 28)⟩,⟨(R u71 Z739 71),(R u71 Z2018 71),Z3861,Z7083⟩,⟨Z1041,(R (R Z2342 u110 110) u125 125),(R (R (R Z5330 u26 26) u42 42) u90 90),(R Z7568 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7764 u28 28) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u118 Z1121 118),Z2487,(R (R (R Z5367 u26 26) u50 50) u90 90)⟩,⟨(R u71 Z318 71),Z1582,(R (R (R u121 Z2964 121) u122 122) u125 125),Z6753⟩,⟨(R u12 Z559 12),Z1838,Z3617,Z6886⟩,⟨(R Z805 u76 76),(R u104 Z2077 104),(R (R (R Z4292 u26 26) u50 50) u90 90),(R Z7200 u116 116)⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1165 71),(R (R Z2634 u49 49) u59 59),(R (R (R Z5401 u26 26) u60 60) u90 90)⟩,⟨(R u7 Z335 7),(R (R Z1656 u94 94) u128 128),Z3322,(R Z6783 u28 28)⟩,⟨Z644,Z1897,Z3735,Z6904⟩,⟨(R u65 Z854 65),(R (R Z2187 u110 110) u122 122),(R Z4666 u60 60),Z7275⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1213 84),(R u126 (R u118 Z2809 118) 126),(R (R Z5855 u50 50) u60 60)⟩,⟨Z387,Z1740,Z3388,(R Z6816 u116 116)⟩,⟨Z705,Z1977,Z3803,Z7037⟩,⟨(R u84 Z1004 84),Z2285,(R (R Z5201 u26 26) u90 90),Z7468⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z1443 u76 76) u90 90) u91 91),(R u127 Z2869 127),Z6722⟩,⟨(R Z488 u76 76),Z1794,Z3522,Z6850⟩,⟨(R u71 Z746 71),(R u71 Z2023 71),Z3881,(R Z7129 u28 28)⟩,⟨Z1051,Z2401,(R (R (R Z5338 u26 26) u60 60) u90 90),(R Z7590 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7596 u28 28),(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1074 u117 117),Z2431,(R (R (R Z5346 u26 26) u50 50) u90 90)⟩,⟨Z270,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z2902 u40 40) u54 54) u64 64),Z6732⟩,⟨(R (R Z540 u76 76) u91 91),(R Z1817 u107 107),Z3550,Z6863⟩,⟨(R u12 Z770 12),(R u104 Z2062 104),Z4236,(R Z7156 u116 116)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7813 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),(R u121 Z2541 121),(R (R (R Z5377 u26 26) u42 42) u90 90)⟩,⟨(R u71 Z324 71),(R u127 Z1595 127),(R (R (R Z3119 u116 116) u122 122) u128 128),Z6760⟩,⟨Z609,Z1853,Z3641,(R Z6891 u28 28)⟩,⟨(R Z810 u76 76),(R u104 Z2082 104),(R (R Z4364 u60 60) u91 91),Z7227⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1174 71),(R Z2661 u116 116),(R (R (R (R Z5413 u26 26) u60 60) u90 90) u117 117)⟩,⟨(R u7 Z342 7),(R u1 Z1672 1),Z3341,(R Z6791 u116 116)⟩,⟨Z652,(R Z1923 u117 117),Z3758,(R Z6915 u116 116)⟩,⟨(R u84 Z906 84),(R u43 Z2207 43),Z4924,Z7404⟩⟩,⟨⟨(R Z164 u20 20),(R u84 Z1225 84),(R u126 (R u118 Z2818 118) 126),(R u58 Z6305 58)⟩,⟨(R u65 Z421 65),Z1755,Z3446,Z6823⟩,⟨(R u7 Z719 7),(R u7 Z1996 7),Z3824,(R Z7051 u116 116)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2295,(R (R (R Z5315 u26 26) u90 90) u91 91),(R Z7484 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7641 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1079,(R u127 Z2443 127),(R (R Z5356 u26 26) u90 90)⟩,⟨Z294,(R (R Z1496 u94 94) u125 125),(R u118 (R u104 Z2920 104) 118),Z6741⟩,⟨(R u12 Z547 12),Z1822,Z3589,Z6868⟩,⟨Z782,(R u104 Z2069 104),(R (R Z4262 u26 26) u90 90),Z7189⟩⟩,⟨⟨⟨Z35,(R Z7828 u116 116),Z35,Z35⟩,(R u7 Z1145 7),(R Z2556 u117 117),(R (R (R Z5391 u26 26) u50 50) u90 90)⟩,⟨(R u71 Z328 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u127 Z3257 127),Z6768⟩,⟨Z625,(R u104 Z1862 104),Z3661,Z6895⟩,⟨(R u65 Z840 65),(R u121 Z2126 121),Z4450,(R (R Z7255 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z70 65),Z1184,Z2672,(R (R (R Z5504 u60 60) u91 91) u117 117)⟩,⟨(R u104 (R u71 Z364 71) 104),(R u65 Z1695 65),Z3372,Z6799⟩,⟨Z683,(R u104 Z1951 104),Z3762,(R Z6961 u28 28)⟩,⟨(R Z942 u20 20),(R u43 Z2247 43),(R (R Z4944 u26 26) u90 90),(R Z7432 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1232,Z2848,Z6714⟩,⟨(R u65 Z428 65),Z1760,Z3498,Z6833⟩,⟨(R u7 Z725 7),(R u104 (R u71 Z2012 71) 104),Z3830,Z7075⟩,⟨(R (R u84 Z1022 84) u116 116),Z2334,(R (R (R (R Z5321 u26 26) u50 50) u90 90) u91 91),Z7515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7750 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,(R (R Z2477 u46 46) u64 64),(R (R (R Z5361 u26 26) u60 60) u90 90)⟩,⟨(R u7 Z315 7),Z1554,(R u121 Z2961 121),Z6749⟩,⟨(R u12 Z553 12),Z1832,Z3611,(R Z6883 u116 116)⟩,⟨Z799,(R u104 Z2074 104),(R (R (R Z4276 u26 26) u42 42) u90 90),Z7196⟩⟩,⟨⟨(R u1 Z39 1),(R u71 Z1158 71),Z2620,(R (R (R Z5397 u26 26) u50 50) u90 90)⟩,⟨(R u71 Z332 71),Z1649,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6780⟩,⟨Z632,Z1885,Z3716,Z6900⟩,⟨(R u65 Z849 65),Z2177,Z4494,Z7269⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1205 u20 20),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z5696 u50 50) u60 60)⟩,⟨(R u71 Z368 71),(R u65 Z1703 65),Z3384,Z6810⟩,⟨(R (R Z702 u94 94) u110 110),(R u118 (R u104 Z1962 104) 118),Z3795,(R Z6990 u116 116)⟩,⟨(R u84 Z997 84),Z2279,(R Z5036 u50 50),Z7461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1358,(R u127 Z2859 127),Z6718⟩,⟨Z440,Z1765,Z3506,(R Z6844 u28 28)⟩,⟨(R u71 Z740 71),(R u71 Z2019 71),Z3866,Z7084⟩,⟨Z1044,(R (R Z2344 u110 110) u125 125),(R (R Z5332 u26 26) u90 90),(R Z7578 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7767 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1123 u94 94),(R u104 Z2489 104),(R (R (R Z5371 u26 26) u60 60) u90 90)⟩,⟨(R u71 Z319 71),(R u127 Z1583 127),(R u127 (R u121 Z3045 121) 127),(R Z6754 u28 28)⟩,⟨(R u12 Z561 12),(R u104 Z1845 104),Z3618,Z6887⟩,⟨(R Z806 u76 76),(R u104 Z2078 104),(R (R (R Z4306 u26 26) u60 60) u90 90),Z7203⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z1167 71),Z2652,(R (R (R (R Z5404 u26 26) u50 50) u90 90) u117 117)⟩,⟨(R u7 Z336 7),(R (R Z1658 u94 94) u128 128),Z3326,Z6785⟩,⟨Z646,Z1899,Z3738,Z6905⟩,⟨(R u65 Z856 65),(R (R Z2188 u110 110) u122 122),(R Z4675 u50 50),(R Z7276 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1215 84),(R u126 (R u118 Z2812 118) 126),(R (R Z5860 u50 50) u60 60)⟩,⟨(R u1 Z392 1),Z1743,Z3390,Z6817⟩,⟨(R u7 Z710 7),(R u7 Z1990 7),Z3805,Z7038⟩,⟨(R u84 Z1007 84),(R (R Z2290 u76 76) u107 107),(R (R (R Z5202 u26 26) u50 50) u90 90),Z7470⟩⟩,⟨⟨Z247,Z1447,(R Z2874 u117 117),Z6724⟩,⟨(R (R Z489 u76 76) u90 90),(R Z1813 u107 107),Z3524,Z6856⟩,⟨(R u71 Z748 71),(R u104 Z2057 104),(R Z3966 u60 60),(R Z7130 u28 28)⟩,⟨Z1060,(R u43 Z2402 43),(R (R Z5340 u26 26) u90 90),(R Z7591 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15023 ok15023)
