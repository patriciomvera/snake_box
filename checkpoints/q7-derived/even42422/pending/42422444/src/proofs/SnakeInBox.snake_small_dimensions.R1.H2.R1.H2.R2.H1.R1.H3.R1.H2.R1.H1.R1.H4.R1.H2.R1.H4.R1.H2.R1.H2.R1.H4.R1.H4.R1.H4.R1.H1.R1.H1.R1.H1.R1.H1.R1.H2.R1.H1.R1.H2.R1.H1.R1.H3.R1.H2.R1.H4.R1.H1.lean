import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s36079 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 94567328546860) (lf 7305703376888051138596) (lf 286739)) (node (lf 1333122667527847972) (lf 837764094328520748) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8117504253868195217548) (lf 9150611993433217990732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 7453178237092054122508) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 1008908580441292858) (lf 972878686393663536) (lf 1302667)) (node (lf 3288719405) (lf 1026922976333217844) (lf 3288719405) (lf 3288719405)) (node (lf 66526963769431) (lf 693631316280950796) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018049) (lf 6493947549655459119124) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 123154631229524) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299262110) (lf 8486367067296275890234) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 1130514567882424352) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 8560289130689348747284) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 1035913683047710748) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 134704671424600) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375473) (lf 6272631660065350516762) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335443) (lf 1035922479140667403) (lf 8191327236412815376420) (lf 1335443)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1035951066443415636) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 6494001588452941152268) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 105562445103168) (lf 130854635896894) (lf 1204243)) (node (lf 3959857203) (lf 119860189937716) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 1130488178797658132) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 1071944682176774164) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 125353386082390) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744825) (lf 102261695610938) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 1103475378334548006) (lf 1859683) (lf 1859683)) (node (lf 3375437) (lf 8560027923010472411158) (lf 3375437) (lf 3375437))) (node (node (lf 1008911880453079196) (lf 109961632448540) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107668906183) (lf 119860189937748) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 1103509465343000646) (lf 136904835915977) (lf 136904835915977)) (node (lf 3449251) (lf 882806692369694746) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 9060401204) (lf 936849888703545382) (lf 221195)) (node (lf 130303739125901) (lf 94563772039212) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 123152416637014) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775325369) (lf 972878683977744396) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3557007381) (lf 13422878806) (lf 7969885257028256448574) (lf 3557007381)) (node (lf 2031801) (lf 123151745450036) (lf 2031801) (lf 2031801)) (node (lf 14832853197) (lf 1130496975025029142) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 7231871355800711905300) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 1026943869403299936) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602263833815416992) (lf 9150593969139103825978) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304280644) (lf 1130525563401519142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490135) (lf 8560081966206000955414) (lf 3490135) (lf 3490135))) (node (node (lf 1351717) (lf 1116978477548601372) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1035951073020133472) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742765) (lf 138004683096168) (lf 7315742765) (lf 7315742765)) (node (lf 3441023) (lf 7969741125347505913888) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112711552868493) (lf 136347495333899) (lf 1071978768245702694) (lf 112711552868493)) (node (lf 4228259887) (lf 9150566939844758159404) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 8486529217773582450784) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 6124994653782087483412) (lf 2105589) (lf 2105589))) (node (node (lf 10134634630) (lf 1008918473160097803) (lf 8560289160376162697290) (lf 10134634630)) (node (lf 9224218816401005428890) (lf 1026943867054456884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269373646) (lf 138001058578458) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424565) (lf 891813891221798932) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 136347495776267) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 9150503900445091135552) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1130507971886301232) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 7674755344256643710998) (lf 3391845) (lf 3391845))) (node (node (lf 843815) (lf 9150620974244193681436) (lf 843815) (lf 843815)) (node (lf 12249124497688531386380) (lf 1008918473160179788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407076245678) (lf 8559955859918876213260) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967351324) (lf 8560289137286418513952) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1106053) (lf 109962706608172) (lf 855785095276511268) (lf 1106053)) (node (lf 58827831861283) (lf 8412553061706957799468) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898083468) (lf 119852807929940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 6125039685380314759180) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 102263641948218) (lf 7453340386469849055280) (lf 1433735)) (node (lf 4362477613) (lf 918839882200645684) (lf 4362477613) (lf 4362477613)) (node (lf 6510288981) (lf 1130496974353940492) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 1071941383641841684) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 9060565076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935485086) (lf 109963645730874) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890961569) (lf 1130494776941264932) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506497) (lf 6125039690877872898070) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 837755298235498524) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511682) (lf 9150611986836148224064) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 1130512370872401982) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 828755801064947750) (lf 10000375941)) (node (lf 26941055082509) (lf 981894681473007660) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 125351439925332) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 8560036924712169029644) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 1026926277217255488) (lf 999906881764573252) (lf 5570256915)) (node (lf 102266595197074) (lf 13422641204) (lf 102266595197074) (lf 102266595197074)) (node (lf 1558295504352788506) (lf 1103478675661520916) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 9060565078) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 1026922976333447226) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181459523) (lf 134702523793446) (lf 7181459523) (lf 7181459523)) (node (lf 3211601) (lf 7305658333195195957270) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 109961632628764) (lf 1335331) (lf 1335331)) (node (lf 128107668971721) (lf 13422641236) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 1130517869235929162) (lf 136355080093896) (lf 136355080093896)) (node (lf 3187075) (lf 7674755346455666966554) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1269899) (lf 119856096297012) (lf 130854233096230) (lf 1269899)) (node (lf 130304007577741) (lf 1035922479140995116) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 1117018059967332438) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812360920) (lf 7453367388276404027404) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 125357748158475) (lf 1071975471321382974) (lf 85771907383428)) (node (lf 32439015923739) (lf 136347495596084) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738461) (lf 1130507970141470742) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 7969741118750436147220) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 123152416636939) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 918844288031883328) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 138004682555430) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473755) (lf 936849887629803542) (lf 3473755) (lf 3473755))) (node (node (lf 6778363941) (lf 1035913683047989276) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 1117018065336205412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645)) (node (lf 774704900767711243) (lf 8560081971703559094304) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 112711552966797) (lf 109963646165050) (lf 7674638261661448142890) (lf 112711552966797)) (node (lf 11879702699) (lf 8486529189186280128556) (lf 11879702699) (lf 11879702699)) (node (lf 102762974708232082422267924) (lf 9150621011627589025888) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007277) (lf 7010438369321756573716) (lf 2007277) (lf 2007277))) (node (node (lf 188437) (lf 112159515033676) (lf 8560289168072744091736) (lf 188437)) (node (lf 12953559213) (lf 1035953265466703924) (lf 12953559213) (lf 12953559213)) (node (lf 123160269275294) (lf 1130517866014703642) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 1044936278552674324) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 774704903452196892) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 1026926274868314176) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643239) (lf 1130514568956166192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539301) (lf 1071971070590451734) (lf 3539301) (lf 3539301))) (node (node (lf 126455515504774) (lf 109962705928236) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510062301387) (lf 1117004865827684428) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317388120144) (lf 6272568601973985820684) (lf 202317388120144) (lf 202317388120144)) (node (lf 85767678558219) (lf 7010510435711887654948) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1597573) (lf 94563771711499) (lf 936849888569327652) (lf 1597573)) (node (lf 102816082665643) (lf 7527136367765052981292) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 7114244180) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7305631306099873546252) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1116994971498381370) (lf 8191327243009885143088) (lf 1695919)) (node (lf 864788446912544912) (lf 1008911876090232884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007624) (lf 1130512367516958732) (lf 136354476007624) (lf 136354476007624)) (node (lf 3350935) (lf 6493974571253223391252) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 136347495596043) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 1035937877941076026) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441441) (lf 1130507971080994852) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195205) (lf 7231844335302459260950) (lf 3195205) (lf 3195205))) (node (node (lf 123705863954589) (lf 837755299711893532) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035937878814244998) (lf 112163608510540) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860263) (lf 1130531062570352702) (lf 860263) (lf 860263)) (node (lf 3391859) (lf 7453232287984164061210) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 105562444922932) (lf 7674638259462424887334) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 1117002670294368300) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223437) (lf 136347495776340) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 105560230330379) (lf 972891881070067792) (lf 14161191059)) (node (lf 1387172460461588500) (lf 981896874993221684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 1130514567077117972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7674584206371291693076) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635348) (lf 136348770959446) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197695665) (lf 8265123232001670463546) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 1103489671985922086) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 8560036930209727168534) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 918820093004709916) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296258756) (lf 125357748158550) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1630362445917470794) (lf 1130531063778312272) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3416479) (lf 6493992592248802672672) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 125351036878859) (lf 7969885243834116915238) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1008900880974135340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 9445854496202495295672) (lf 7969903243938975268876) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85771907383428) (lf 136352864723064) (lf 1071975471724036164) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 126450683002932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338139) (lf 1130522263792844822) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 828755799856988180) (lf 3195179) (lf 3195179))) (node (node (lf 8117288054694580748428) (lf 1117015862219309152) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 1008916280579457088) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 1130511270018580522) (lf 128108474179749) (lf 128108474179749)) (node (lf 3318163) (lf 130854232965142) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565637) (lf 8412697168098940895260) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 112155958083660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 828743704692031500) (lf 15906676909) (lf 15906676909)) (node (lf 85771235524636) (lf 972878685319921696) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 7527046286980976582794) (lf 102260219002891) (lf 7453340383171314171946) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 9150620983040286703660) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1117018059967381604) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 7969669061156398088212) (lf 1941693) (lf 1941693))) (node (node (lf 5972959253) (lf 9060401236) (lf 5972959253) (lf 5972959253)) (node (lf 4362592315) (lf 1117019159478976564) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018337) (lf 1103473178908606496) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 7674728321559367811092) (lf 3522871) (lf 3522871))) (node (node (lf 10805829783) (lf 9150359765465805717532) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 981890277923536960) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805324288199) (lf 1130525564072607792) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457383) (lf 8560289131788860375062) (lf 3457383) (lf 3457383))) (node (node (lf 7046750245) (lf 981879282806980652) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 981896876067078220) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317119488048) (lf 7453160222693544607756) (lf 202317119488048) (lf 202317119488048)) (node (lf 1008892087766876188) (lf 7969741127546529169444) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1597575) (lf 1008900880973791243) (lf 130854233079844) (lf 1597575)) (node (lf 783720904639398026) (lf 8265006130714777223212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 1035947767908483156) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 828752500785184780) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 105558753935371) (lf 891817192172601406) (lf 14026940557)) (node (lf 105564995960976) (lf 1116998268757737524) (lf 105564995960976) (lf 105564995960976)) (node (lf 136354476007624) (lf 1044912087216488460) (lf 136354476007624) (lf 136354476007624)) (node (lf 3514795) (lf 7305631310497920057364) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 119856096297046) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 918836585679126586) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191840) (lf 1130525563267301412) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211591) (lf 6272631657866327261206) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454621) (lf 864776896133988380) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125765) (lf 1035940077903855692) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032805) (lf 138004682801220) (lf 8121032805) (lf 8121032805)) (node (lf 3252619) (lf 7674611231267590848538) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 112159514787892) (lf 855785095410728998) (lf 1368199)) (node (lf 130304007577771) (lf 8412634126500250615852) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 119853881704534) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956300009) (lf 828759097855049740) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013756563) (lf 112163608911948) (lf 130856380727384) (lf 12013756563)) (node (lf 170427658059798) (lf 112157300195380) (lf 170427658059798) (lf 170427658059798)) (node (lf 9224371956933029609626) (lf 1130491477466808342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 6272640663966070390804) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 119853881704459) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545776) (lf 9150566947541339553850) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 1103496269055787046) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 828759098526138390) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 1008892084881096732) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1008926176720978010) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 138004682965080) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 6494001599448057430048) (lf 3539325) (lf 3539325)))) (node (node (node (lf 95117487743109) (lf 9060565044) (lf 8191327237512327004198) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 1116987273641639980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 9150612001129799385178) (lf 6107586579) (lf 6107586579)) (node (lf 2105595) (lf 1071978766500872204) (lf 2105595) (lf 2105595))) (node (node (lf 5838725143) (lf 112155958018059) (lf 1071978770393186374) (lf 5838725143)) (node (lf 102816351084699) (lf 1026940568519524404) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376054863) (lf 1130494776270176282) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 7969786154746709934100) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615890572) (lf 1117018061242564708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 918839882737614912) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 1130525563669954602) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440993) (lf 7453367393773962166294) (lf 3440993) (lf 3440993))) (node (node (lf 125355399856260) (lf 1008892085552283676) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1035940071327039564) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 7453151215494289850380) (lf 16040902830) (lf 16040902830)) (node (lf 109961632899100) (lf 8560145022098342395936) (lf 109961632899100) (lf 109961632899100)))) (node (node (node (lf 1187975) (lf 102263910219834) (lf 855785096081817648) (lf 1187975)) (node (lf 16040452263) (lf 102260219002932) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 138002668888144) (lf 1777753) (lf 1777753)) (node (lf 3129406) (lf 5903651739295679725588) (lf 3129406) (lf 3129406))) (node (node (lf 1269787) (lf 119852807913483) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 864793388808405050) (lf 516155) (lf 516155)) (node (lf 1585320401457315872) (lf 134702523744288) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473723) (lf 7969930269934786052116) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 85767678754844) (lf 12819095707) (lf 12819095707)) (node (lf 918844288368394372) (lf 8265123235300205346880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 134706147754032) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 6272613645666841002010) (lf 3457387) (lf 3457387))) (node (node (lf 401445) (lf 94565113954348) (lf 401445) (lf 401445)) (node (lf 121510062301325) (lf 1008918473831350348) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 6125012663782550487052) (lf 811091) (lf 811091)) (node (lf 85771235967004) (lf 7010528450110397169700) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 548883) (lf 837764092583575563) (lf 7969786163542802956324) (lf 548883)) (node (lf 1400875) (lf 837764094462738476) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1035940071595622476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 7969687071156861091852) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 1026922978950807610) (lf 999900284157935664) (lf 1433739)) (node (lf 401455) (lf 102261695397940) (lf 401455) (lf 401455)) (node (lf 6510288983) (lf 1130493675819008012) (lf 6510288983) (lf 6510288983)) (node (lf 17248821441) (lf 7010456383720266088468) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 125351037141003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583406) (lf 864793390150582330) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025113761) (lf 1130522264463933472) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 828747003898052630) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 85769020932124) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849154) (lf 8486511185782886891584) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9076843046387410583718) (lf 134705745166440) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408241) (lf 6493992588950267789338) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597587) (lf 94565113888779) (lf 1071975469576552484) (lf 1597587)) (node (lf 26941055131685) (lf 918844286689706028) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 123152416637012) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 828753600296828940) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 981890277923356683) (lf 909834889216999492) (lf 1812111379)) (node (lf 483379) (lf 123158724870196) (lf 483379) (lf 483379)) (node (lf 1558297154224275530) (lf 1103473178103300116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 126452897726550) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 1116994970223018042) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 1130496976098770982) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 6494001593950499291158) (lf 3457357) (lf 3457357))) (node (node (lf 8265006124671624773776) (lf 109961632464924) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119311039013061) (lf 123158724870228) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835899593) (lf 1130531063107223622) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473785) (lf 972878684917268506) (lf 3473785) (lf 3473785)))) (node (node (node (lf 352267) (lf 5771788299) (lf 972878685722574886) (lf 352267)) (node (lf 97318390243469) (lf 981879282807242796) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322191048) (lf 1117015860944044118) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 130854232883212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704491029) (lf 13422911574) (lf 1071971073274806334) (lf 5704491029)) (node (lf 16644571321) (lf 125351037141044) (lf 16644571321) (lf 16644571321)) (node (lf 14832853149) (lf 1130500273559961622) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 7305658332095684329492) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 1035951068658057312) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1026922976736215098) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1103509463195516966) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359067) (lf 855785094336987158) (lf 3359067) (lf 3359067))) (node (node (lf 6778298403) (lf 981870486714236956) (lf 6778298403) (lf 6778298403)) (node (lf 120410416455883) (lf 123158724952160) (lf 120410416455883) (lf 120410416455883)) (node (lf 893029) (lf 5534689831825006821388) (lf 893029) (lf 893029)) (node (lf 3473791) (lf 8191102054232423186464) (lf 3473791) (lf 3473791)))) (node (node (node (lf 95118293049477) (lf 136348770959412) (lf 1071984265803923494) (lf 95118293049477)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1026943867457142880) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 6272568606372032331796) (lf 2105581) (lf 2105581))) (node (node (lf 10604437638) (lf 1008918476045942860) (lf 8191327260602071187536) (lf 10604437638)) (node (lf 12953559227) (lf 1035951066443415604) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 1130507970409906202) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 936849887495585812) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 136348770959466) (lf 2080595991) (lf 2080595991)) (node (lf 1459212463857246274) (lf 105558888316992) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 56631493189671) (lf 1103489672657010736) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 7969930271034297679894) (lf 3424613) (lf 3424613))) (node (node (lf 95668720124038) (lf 1116978477548781596) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124496039062568972) (lf 1026932871938097228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315726417) (lf 1071938084570038284) (lf 7315726417) (lf 7315726417)) (node (lf 85767544340491) (lf 6272640672762163413028) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 1138821) (lf 918828891312324652) (lf 882806693040783396) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 837764095804915756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 123151745466452) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 6272613637970259607564) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 102261695397899) (lf 8560145030894435418160) (lf 1695879)) (node (lf 532529) (lf 105558753935412) (lf 532529) (lf 532529)) (node (lf 8120901717) (lf 1103478675124649996) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 6051252713483388846100) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 7114227723) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844126878) (lf 981894682412531770) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890896033) (lf 1130496975964553252) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 6493974572352735019030) (lf 3522881) (lf 3522881))) (node (node (lf 6510092321) (lf 837755298369716252) (lf 6510092321) (lf 6510092321)) (node (lf 127007486189767) (lf 9150620994035402981440) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 1130514569895690302) (lf 7047274597) (lf 7047274597)) (node (lf 3506545) (lf 828753601236353050) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074117765) (lf 102263909990452) (lf 828759099599880230) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 1026930677746794540) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1117018059967332436) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 828755799320117260) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1026926274868150283) (lf 130855038550084) (lf 10134659219)) (node (lf 1387172460461703204) (lf 136352864600116) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765570287405265141786) (lf 134702523645972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 7010501419716539875348) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 7114244107) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 1035930175722405946) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181459491) (lf 138001058676774) (lf 7181459491) (lf 7181459491)) (node (lf 3244369) (lf 7674593214670058078230) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1117002669220626460) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769540) (lf 136352864600148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080077512) (lf 1130525565817438282) (lf 136355080077512) (lf 136355080077512)) (node (lf 3219847) (lf 1071967772323954714) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1400971) (lf 123154362794036) (lf 7969849215037097885734) (lf 1400971)) (node (lf 103915460010125) (lf 94565114216492) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 126450951569494) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445854497302812360888) (lf 7453376395475658784780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85771907383428) (lf 125357748478052) (lf 7969930296323065118788) (lf 85771907383428)) (node (lf 1414164371814629418) (lf 119852807929908) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008927827197264028) (lf 1130512368188047382) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326241) (lf 8191102047635353419796) (lf 3326241) (lf 3326241))) (node (node (lf 121506840682637) (lf 123154631311456) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 109964048367680) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 1130500274902138922) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490139) (lf 972878684648833046) (lf 3490139) (lf 3490139))) (node (node (lf 6778429477) (lf 85769021210652) (lf 6778429477) (lf 6778429477)) (node (lf 927853687049044106) (lf 126457259835494) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 6124985642184786214924) (lf 7315693613) (lf 7315693613)) (node (lf 774704907143184412) (lf 882806692772347936) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 6346382602072256233604) (lf 918836583665713163) (lf 7969786166841337839658) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1026915280154820652) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 1117015860944126048) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007261) (lf 7305586274501646270484) (lf 2007261) (lf 2007261))) (node (node (lf 270359) (lf 1117004866834595916) (lf 1071978771601145944) (lf 270359)) (node (lf 12953559197) (lf 125351439925300) (lf 12953559197) (lf 12953559197)) (node (lf 122610177917086) (lf 1130525562596212762) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408183) (lf 130854232948756) (lf 3408183) (lf 3408183))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1035933474257272896) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726957799) (lf 1103496269726875696) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359079) (lf 8191327228716233981974) (lf 3359079) (lf 3359079))) (node (node (lf 1035923583015338118) (lf 918828887084269612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 8265123241897275113548) (lf 130306155323595) (lf 130306155323595)) (node (lf 202317388120112) (lf 6493929530858903093260) (lf 202317388120112) (lf 202317388120112)) (node (lf 85771235803164) (lf 7305658340891777351716) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1138823) (lf 94567328825388) (lf 972878685588357156) (lf 1138823)) (node (lf 102815948431523) (lf 864785692092792876) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 136347495612500) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 7453205258689818394636) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574581133446) (lf 109964048785472) (lf 1071975470381858864) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 1026926274868150324) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034163400) (lf 1130514566540247052) (lf 15034163400) (lf 15034163400)) (node (lf 3416479) (lf 828750302298767380) (lf 3416479) (lf 3416479))) (node (node (lf 120409073885339) (lf 136348770959444) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 918836584202731578) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345375905) (lf 1130512369127571492) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 7969714098252183502870) (lf 3227973) (lf 3227973))) (node (node (lf 123708011454623) (lf 9150422815860589019164) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177416278150) (lf 981896882375311436) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032807) (lf 138004682752062) (lf 8121032807) (lf 8121032807)) (node (lf 3424627) (lf 1071947981114359834) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 13422878772) (lf 7969786164642314584102) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 918828887621337132) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513262256791076940) (lf 1008926169741606998) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1693419988130267224) (lf 7969759128750899150860) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 999913478834339920) (lf 10403111059)) (node (lf 4228177943) (lf 1008918473160097844) (lf 4228177943) (lf 4228177943)) (node (lf 120410684874907) (lf 1130517865612050452) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 7969732111551181389844) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635340) (lf 1008926169741606923) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695649) (lf 8412697184591615311930) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 1103490771497566246) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 6494019608349008805910) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 9150503880653881835548) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766045382) (lf 126457259802710) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1630362445917470762) (lf 138004682899536) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3441021) (lf 828752502127362080) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1206988891270258698) (lf 125353654517812) (lf 7969930279830390702118) (lf 1206988891270258698)) (node (lf 8707655931444491223180) (lf 1026915279752052780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 1008926170412744794) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 8191264172823892541452) (lf 2056411) (lf 2056411))) (node (node (lf 10470203524) (lf 112159246417996) (lf 1071967775276744774) (lf 10470203524)) (node (lf 105015911276715) (lf 7114244148) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338135) (lf 1130525562327777302) (lf 6510338135) (lf 6510338135)) (node (lf 3309867) (lf 7674611227969055965204) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939732) (lf 1035953267681312868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 1026930679088971840) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1130512369530224682) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342687) (lf 7305766419586253045782) (lf 3342687) (lf 3342687))) (node (node (lf 94569074278532) (lf 8486484144393913319452) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 981896874993287244) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301)) (node (lf 837755301926486044) (lf 999900283084193824) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 7527046286980775231620) (lf 102263910203450) (lf 8191210146121038413866) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 1116987273641803820) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1117019159479009382) (lf 48934106488855) (lf 48934106488855)) (node (lf 1810621) (lf 8191029990041315360788) (lf 1810621) (lf 1810621))) (node (node (lf 729109) (lf 5772050443) (lf 729109) (lf 729109)) (node (lf 4362592315) (lf 136347495776308) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 1130494776672829472) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 7969885233938512265236) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 837755296490618908) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 1035933474257289280) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805324288167) (lf 1044931878425788464) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359083) (lf 1071984264730181654) (lf 3359083) (lf 3359083))) (node (node (lf 401447) (lf 1008900880973856812) (lf 401447) (lf 401447)) (node (lf 130305886871693) (lf 9150566957436944203852) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657384043480219696) (lf 7674521151578461880332) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 1026906486276390940) (lf 8560036937906308562980) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1204363) (lf 1008900883859898412) (lf 7969849213937586257956) (lf 1204363)) (node (lf 837765199746654346) (lf 8412580083304722071596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448519) (lf 119853881704532) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7453223273088327909388) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 105562445086784) (lf 972881985465417790) (lf 11879587985)) (node (lf 105564995944592) (lf 112163608428596) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 134706147459084) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7453205263087864905748) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 123154362794070) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421857) (lf 102260353433658) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 1103509463061299236) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227975) (lf 6493992586751244533782) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454609) (lf 8043645193033766928412) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 112163608674380) (lf 128106595147973) (lf 128106595147973)) (node (lf 991337) (lf 1130514570432561222) (lf 991337) (lf 991337)) (node (lf 3375481) (lf 7969759136447480545306) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 9060384820) (lf 882806693175001126) (lf 1630343)) (node (lf 95119232770189) (lf 8486421102795223040044) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 1117012562409111638) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956299993) (lf 7453277316283856453644) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14161240211) (lf 13422878804) (lf 1044957171689521246) (lf 14161240211)) (node (lf 1573049) (lf 1117004865827602484) (lf 1573049) (lf 1573049)) (node (lf 9224362949183415074970) (lf 1130493676490096662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 6494001592850987663380) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 119856096428122) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545760) (lf 8412724206189379584058) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930162520133) (lf 1130517866820010022) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359063) (lf 7305703369191469744150) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 1026906483659014172) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1026940575230492762) (lf 58829979607107) (lf 58829979607107)) (node (lf 893035) (lf 1130531064717836382) (lf 893035) (lf 893035)) (node (lf 3359103) (lf 828753601639006240) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112709673787525) (lf 7113965579) (lf 8560262118987189125158) (lf 112709673787525)) (node (lf 1433647) (lf 8265123224305089069100) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1035947768177016922) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 5682272796012252938260) (lf 2056429) (lf 2056429))) (node (node (lf 712727) (lf 112159514869836) (lf 1071984267951407174) (lf 712727)) (node (lf 9224227824150620029098) (lf 1035947767908483124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105784551419033653416149022) (lf 765696606900404250) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 8191147083631627206676) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 126450951569419) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8043699256020504772672) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1130531061228175402) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490145) (lf 7674728322658879438870) (lf 3490145) (lf 3490145))) (node (node (lf 1026915284114751620) (lf 9150593952646429409308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 112157300260940) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 7674512144379207122956) (lf 131407076245678) (lf 131407076245678)) (node (lf 918820094950866972) (lf 8560226086891635212320) (lf 918820094950866972) (lf 918820094950866972)))) (node (node (node (lf 1302673) (lf 981886982408585274) (lf 882806693846089776) (lf 1302673)) (node (lf 16040583343) (lf 102260353220660) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 16846274677) (lf 53332287348821) (lf 53332287348821)) (node (lf 25636356158) (lf 6051225691885624573972) (lf 25636356158) (lf 25636356158))) (node (node (lf 32437673631771) (lf 119856096297044) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 8043645209526441345082) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 138001058627616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506491) (lf 8191327227616722354196) (lf 3506491) (lf 3506491))) (node (node (lf 14966579355) (lf 981870486713958428) (lf 14966579355) (lf 14966579355)) (node (lf 1026930679425286276) (lf 8412697187890150195264) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 138004682637360) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506539) (lf 7010483408616565243930) (lf 3506539) (lf 3506539))) (node (node (lf 7046832165) (lf 1116987273641361452) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059)) (node (lf 1116978477548142603) (lf 7969759141945038684196) (lf 1116978477548142603) (lf 1116978477548142603)))))) (node (node (node (node (node (lf 548899) (lf 837764098019508268) (lf 8560081973902582349860) (lf 548899)) (node (lf 58827831877675) (lf 8043618180232095678508) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 9150621000632472748108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1071941383104970764) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 1035930175722176523) (lf 1044936280431722544) (lf 1695883)) (node (lf 4362477613) (lf 1116994970222805044) (lf 4362477613) (lf 4362477613)) (node (lf 8120901719) (lf 1103473177566429196) (lf 8120901719) (lf 8120901719)) (node (lf 141303889002688) (lf 7305604288900155785236) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85232590831888008332066826) (lf 126452897726548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583390) (lf 9150449853951027707962) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345490593) (lf 138004682506272) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 8191048005539336503318) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 1116978477548339228) (lf 4362346525) (lf 4362346525)) (node (lf 1468229558850871362) (lf 1008911876761583680) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9076870068535266164902) (lf 16443621560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441009) (lf 7969732114849716273178) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597603) (lf 94567328989228) (lf 8560289139485441769508) (lf 1597603)) (node (lf 26941055131661) (lf 109962706190380) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1117015860944044116) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 7305658327697637818380) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 1008911878707740736) (lf 936856486981271620) (lf 1812127763)) (node (lf 12550824099) (lf 125357748158516) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 1130494775867523092) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 6272631656766815633428) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 126450683002891) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744817) (lf 981886979388653626) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 1103478676869480486) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 828753600967917590) (lf 3490125) (lf 3490125))) (node (node (lf 1008911880453079184) (lf 981894680399265820) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 125357748158548) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093924) (lf 134706147934278) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506553) (lf 999900282681540634) (lf 3506553) (lf 3506553)))) (node (node (node (lf 614411) (lf 9328836660) (lf 999900283486847014) (lf 614411)) (node (lf 130304007577765) (lf 1008900880974118956) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 1035953265466703958) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956054201) (lf 7453340366678639755276) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5704687637) (lf 123158725189728) (lf 8191327250706466537534) (lf 5704687637)) (node (lf 1531963) (lf 126450682986548) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 134702523662358) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 7453232284685629177876) (lf 3473693) (lf 3473693))) (node (node (lf 103914654638229) (lf 1035951066443415563) (lf 103914654638229) (lf 103914654638229)) (node (lf 4765294659) (lf 9150611983537613340730) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1130531060959739942) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 882806692101259286) (lf 3391835) (lf 3391835))) (node (node (lf 29140078338083) (lf 1008892084881113116) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410282221763) (lf 1117015866312949856) (lf 120410282221763) (lf 120410282221763)) (node (lf 893005) (lf 5682263784414951669772) (lf 893005) (lf 893005)) (node (lf 3506559) (lf 8560036935707285307424) (lf 3506559) (lf 3506559)))) (node (node (node (lf 112710479093893) (lf 864793387331960843) (lf 828759099868315690) (lf 112710479093893)) (node (lf 4228243499) (lf 1008900881645305900) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 9150612004428334268512) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105565) (lf 6493929535256949604372) (lf 2105565) (lf 2105565))) (node (node (lf 86871553228934) (lf 1035940071326973963) (lf 1071975472529342544) (lf 86871553228934)) (node (lf 12685107373) (lf 123152416636980) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373598) (lf 1130512368456482842) (lf 123160269373598) (lf 123160269373598)) (node (lf 3506485) (lf 972878684514615316) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 774704901304713244) (lf 4228112411) (lf 4228112411)) (node (lf 1459221259950268482) (lf 981890277923520576) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1612345848116297766) (lf 1103490772168654896) (lf 1612345848116297766) (lf 1612345848116297766)) (node (lf 3457381) (lf 8191291199919214952470) (lf 3457381) (lf 3457381))) (node (node (lf 1035923583015338118) (lf 837764092583641132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 1035940071327055948) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315529777) (lf 6051207673089068548108) (lf 7315529777) (lf 7315529777)) (node (lf 85771235786780) (lf 6494001601647080685604) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 1204357) (lf 94563637493771) (lf 891813892295540772) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 9150422824656682041388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 125351037157460) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 828750301761896460) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 102263910383674) (lf 8191246178216592326704) (lf 1433759)) (node (lf 106114751783085) (lf 105558888153140) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967257) (lf 1130500272888872972) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 6125039689778361270292) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 9329000532) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 1008916280176803898) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 1103478676735262756) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225564) (lf 8043618171436002656284) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 927851487757353094) (lf 1116998268758081600) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047274597) (lf 1130517868430622782) (lf 7047274597) (lf 7047274597)) (node (lf 3539313) (lf 7010510430214329516058) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221601413) (lf 105562176487476) (lf 7010555472807673069606) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 1035937877001551916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 126450951569492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 7010528436916257636364) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 999907981276201030) (lf 10403094675)) (node (lf 1387172460461703188) (lf 112155823800372) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350171) (lf 138001058529300) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535))) (node (node (lf 10477894764999764770828) (lf 9329000534) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557105825) (lf 102261695627322) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 1103486373450989606) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 7969741119849947774998) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 918820091528314908) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 119860189937750) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 59930564976683) (lf 138004682850378) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375485) (lf 1071971070858887194) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1663115) (lf 123151745187851) (lf 8560145025396877279270) (lf 1663115)) (node (lf 130303739076749) (lf 1116987273641623596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 136347495776342) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 1071965572361142284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10470203538) (lf 126457260073062) (lf 8560226106682844512324) (lf 10470203538)) (node (lf 1414164371814629402) (lf 123151745466420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 8560036929110215540756) (lf 3424553) (lf 3424553))) (node (node (lf 121506572181645) (lf 1117015861950873696) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 109964048384064) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681061) (lf 138001058709546) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539291) (lf 999900282413105174) (lf 3539291) (lf 3539291))) (node (node (lf 55528894341157) (lf 1116978477548617756) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 1117019164847833190) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315497005) (lf 6272559594774731063308) (lf 7315497005) (lf 7315497005)) (node (lf 85770967089180) (lf 891813892027105312) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 7526974222789667537028) (lf 918836587893719098) (lf 855785095679164458) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 9150611975841031946284) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486509076) (lf 1035953265735155812) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007229) (lf 7453160227091591118868) (lf 2007229) (lf 2007229))) (node (node (lf 729111) (lf 1117004865827602443) (lf 1071984269159366744) (lf 729111)) (node (lf 12684992669) (lf 1117018059967332404) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 130852219428890) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7969849205141493235732) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 8412490002516081475612) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 105560230494272) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 1130517867491098672) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408231) (lf 8560262110191096102934) (lf 3408231) (lf 3408231))) (node (node (lf 3288653861) (lf 94563637559340) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082829) (lf 8412697194487219961932) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657384043480219696) (lf 828744804203675660) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 981870486713761803) (lf 7453232293481722200100) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1204359) (lf 981879282806915083) (lf 999900283352629284) (lf 1204359)) (node (lf 102816082649251) (lf 864785692227010604) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 1008926169741606996) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 7969714092754625363980) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 918839882200645643) (lf 1071978768916791344) (lf 10805715085)) (node (lf 97318457409680) (lf 1035933474257109044) (lf 97318457409680) (lf 97318457409680)) (node (lf 16644833497) (lf 1130517865075179532) (lf 16644833497) (lf 16644833497)) (node (lf 3449251) (lf 7010483405318030360596) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 119855827861590) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047604256) (lf 8043699252721969889338) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191888) (lf 1130514568150859812) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342661) (lf 8560009908611962896406) (lf 3342661) (lf 3342661))) (node (node (lf 106113677893777) (lf 900825489059872796) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 1008918480139583564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 1130512371275055172) (lf 8121032805) (lf 8121032805)) (node (lf 3473779) (lf 828755800259641370) (lf 3473779) (lf 3473779)))) (node (node (node (lf 882795696851353733) (lf 13422198795) (lf 8560081975002093977638) (lf 882795696851353733)) (node (lf 97318390292645) (lf 918828887755554860) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 1026940568519524438) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307144808) (lf 8191120057635816423436) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013723795) (lf 1116998268757737483) (lf 130855843856464) (lf 12013723795)) (node (lf 170428463464486) (lf 1026932871938015284) (lf 170428463464486) (lf 170428463464486)) (node (lf 9224371956933029675210) (lf 138004682407956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 8191093040436098662420) (lf 3408153) (lf 3408153))) (node (node (lf 1279038238836817932) (lf 1008926172627337306) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197630113) (lf 8486484160886587736122) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1130512369261789222) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 828755799991205910) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 85767679016988) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766045380) (lf 13422641238) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1630362445917274154) (lf 1130525566756962392) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3473789) (lf 7969732118148251156512) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1207006483456303114) (lf 126452897726516) (lf 8560226090190170095654) (lf 1207006483456303114)) (node (lf 8707709976289488486540) (lf 1035922479141011500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 8560199054298754662412) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 112159514853452) (lf 8191291226307494019142) (lf 1237015)) (node (lf 105015911276699) (lf 136347495612468) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001951) (lf 138004682424342) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375405) (lf 828759098391920660) (lf 3375405) (lf 3375405))) (node (node (lf 8117414157133615939724) (lf 125351439925259) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 1035937878343729216) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1130514568553513002) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375457) (lf 7969849206241004863510) (lf 3375457) (lf 3375457))) (node (node (lf 125355869642914) (lf 981870487788011548) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 1008918473160163404) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307430383788) (lf 7231790286609372577804) (lf 130307430383788) (lf 130307430383788)) (node (lf 864776894657298443) (lf 1044936279357980704) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1216014783430770698) (lf 102263641784378) (lf 1071961176327831594) (lf 1216014783430770698)) (node (lf 16040452267) (lf 864793387331960884) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 138001460928574) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445858999802391134396) (lf 8559964871516177481748) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 729121) (lf 9328836692) (lf 729121) (lf 729121)) (node (lf 532543) (lf 900825491073138746) (lf 532543) (lf 532543)) (node (lf 53332287299617) (lf 1130496975696117792) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 8191246162823429537812) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 109961632186396) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 105560230510656) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 1103509463866605616) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391851) (lf 6051252716781923729434) (lf 3391851) (lf 3391851))) (node (node (lf 7046832167) (lf 1026915279751774252) (lf 7046832167) (lf 7046832167)) (node (lf 130306155323589) (lf 8412724216084984234060) (lf 130306155323589) (lf 130306155323589)) (node (lf 958563) (lf 1071939184081682444) (lf 958563) (lf 958563)) (node (lf 1035913683047514123) (lf 1071947981785448484) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1335435) (lf 1026915279751708683) (lf 7969930278730879074340) (lf 1335435)) (node (lf 837764100167843978) (lf 8486367059599694495788) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966989007) (lf 1117012562409111636) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 105562176667712) (lf 999903583229689918) (lf 14027071633)) (node (lf 1466419) (lf 13422460980) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 138004682342412) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 123151745466379) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 1026922976333430842) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397715736690848) (lf 134706147655716) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3342663) (lf 828752501456273430) (lf 3342663) (lf 3342663))) (node (node (lf 864779649745649808) (lf 9150449837458353291292) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119311039013063) (lf 1117004871196672076) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835916005) (lf 1130517868967493702) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408249) (lf 8191120065332397817882) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138699) (lf 5637570571) (lf 891813892429758502) (lf 1138699)) (node (lf 130303739125925) (lf 918828889097732140) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724066449) (lf 1026943867054456918) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775456473) (lf 7969786150348663422988) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 13422460939) (lf 130856783380574) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 5772050484) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956382669815962) (lf 1103473178237517846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682651) (lf 1117012562409111563) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595480224) (lf 8486511182484352008250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 1103500667102363686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408215) (lf 7969786155846221561878) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 1035913683047972892) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 119860190068826) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 138004683014238) (lf 7315742821) (lf 7315742821)) (node (lf 3383707) (lf 7010510433512864399392) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293082253) (lf 9329000500) (lf 1071975469710770214) (lf 95118293082253)) (node (lf 3288719403) (lf 8412697176895033917484) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 5903633724897170210836) (lf 2056413) (lf 2056413))) (node (node (lf 86871553228934) (lf 981896874993221643) (lf 8191291228506517274698) (lf 86871553228934)) (node (lf 9224227824150620029082) (lf 119853881704500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195727) (lf 1130496975293464602) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 8560081965106489327636) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 1117019159478976523) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 8265060184905422045248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041038983332) (lf 138004682588202) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 8560172038198548529174) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642884) (lf 1026906484061798428) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551661581) (lf 1117004865827668044) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040706222) (lf 7969660049559096819724) (lf 16040706222) (lf 16040706222)) (node (lf 918820090991050763) (lf 8191327234213792120864) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1433745) (lf 981886982677020730) (lf 891813893100847152) (lf 1433745)) (node (lf 8781505959783715651750) (lf 981886979388424244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882133) (lf 1103463281961631756) (lf 66526426882133) (lf 66526426882133)) (node (lf 25636356158) (lf 6125012668180596998164) (lf 25636356158) (lf 25636356158))) (node (node (lf 32437539397651) (lf 123154362794068) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405487) (lf 8265006138411358617658) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 1130507970812559392) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522875) (lf 8560262109091584475156) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 1008892084880834588) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 8486484164185122619456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 138001461477438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539307) (lf 7305631313796454940698) (lf 3539307) (lf 3539307))) (node (node (lf 860197) (lf 7084387488397454164012) (lf 860197) (lf 860197)) (node (lf 121509793800333) (lf 8486529206778466173004) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987)) (node (lf 1116978478823964700) (lf 828759099465662500) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 1161964990027153418) (lf 864785690750451723) (lf 1071953479343669284) (lf 1161964990027153418)) (node (lf 58827831894059) (lf 8264979109117012951084) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 1117004865827848268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 6051252709085342334988) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 1035930178205564986) (lf 130854233178160) (lf 1302663)) (node (lf 401453) (lf 109964048203828) (lf 401453) (lf 401453)) (node (lf 66526963769429) (lf 1130494775330652172) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 7969687075554907602964) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 126450682986507) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 109963645714490) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 1103473179177041956) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473729) (lf 6051252714582900473878) (lf 3473729) (lf 3473729))) (node (node (lf 6509830173) (lf 900822190524940316) (lf 6509830173) (lf 6509830173)) (node (lf 1468229559387799623) (lf 1026926275271098432) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9076870067985174806694) (lf 16846274744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457393) (lf 1071946881602715674) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7158066364012550996100) (lf 1116987273641295883) (lf 1071984265669705764) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 109962706206764) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1035953265466703956) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 7453232280287582666764) (lf 958517) (lf 958517))) (node (node (lf 3422773267) (lf 1008911876090232843) (lf 972885284000301124) (lf 3422773267)) (node (lf 12550824083) (lf 126457259802676) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 1130496974890811412) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 126453166162006) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744801) (lf 1008908577555529786) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181492323) (lf 1130500274633703462) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 7231871356900223533078) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453062800) (lf 1026930676673052700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107668906181) (lf 126457259802708) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 138004682817606) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539321) (lf 7674701303260138422298) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155211) (lf 119852807651339) (lf 1044936279760633894) (lf 1155211)) (node (lf 103915728511117) (lf 1026915279752036396) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322190992) (lf 125351439925334) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136904835801273) (lf 1071961174314565644) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801187861) (lf 125357748445284) (lf 8560262132181328658494) (lf 46732801187861)) (node (lf 34638576050203) (lf 7114227764) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 138001058545686) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 7674593213570546450452) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 123154362876000) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730115) (lf 9150620990736868098106) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 130853024735270) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440987) (lf 891813891356016662) (lf 3440987) (lf 3440987))) (node (node (lf 3557138469) (lf 1026906483659030556) (lf 3557138469) (lf 3557138469)) (node (lf 120410416439491) (lf 125357748207716) (lf 120410416439491) (lf 120410416439491)) (node (lf 892973) (lf 5903624713299868942348) (lf 892973) (lf 892973)) (node (lf 3539327) (lf 828759099197227040) (lf 3539327) (lf 3539327)))) (node (node (node (lf 112711552835717) (lf 864793392365174842) (lf 7453277332776530870314) (lf 112711552835717)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 1035951066711900256) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105533) (lf 828744804740546580) (lf 2105533) (lf 2105533))) (node (node (lf 2214780949) (lf 112157300195339) (lf 1071978771064275024) (lf 2214780949)) (node (lf 12685107357) (lf 1117015860944044084) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1130514567479771162) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 999900282278887444) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 900814493943431196) (lf 6375596059) (lf 6375596059)) (node (lf 1459221260487139394) (lf 1008911876090396736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608643271) (lf 1130512369932877872) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506533) (lf 8560226081394077073430) (lf 3506533) (lf 3506533))) (node (node (lf 126455045701766) (lf 864785690750517292) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082885) (lf 112157300277324) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 6124994649384040972300) (lf 7047094321) (lf 7047094321)) (node (lf 85770967367708) (lf 828753601907441700) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1335429) (lf 94567328809004) (lf 909828290805055524) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 900825490133614636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 126450683002964) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7010483400919983849484) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 1116994970222805003) (lf 7969930285327948841008) (lf 1695903)) (node (lf 106114751766673) (lf 981890277923356724) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930377) (lf 1130507969470382092) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 6272613642368306118676) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 136348502523988) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 1026930678686318650) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 134702523777060) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178821) (lf 7010483406417541988374) (lf 3178821) (lf 3178821))) (node (node (lf 106113677910173) (lf 8264979100320919928860) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 112163608494156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032807) (lf 1130525565012131902) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 7305658335394219212826) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 105557411659787) (lf 7305703377987562766374) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 109962706370604) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 1117019159478976596) (lf 1712209) (lf 1712209)) (node (lf 16645021926) (lf 7305676342096147333132) (lf 16645021926) (lf 16645021926))) (node (node (lf 12013707411) (lf 1035933474257109003) (lf 130855172767814) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 112155958018100) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 1130507970007253012) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 7453223277486374420500) (lf 3244303) (lf 3244303))) (node (node (lf 10477894764999764770828) (lf 136348502523990) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288670369) (lf 1116994970223034426) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 1130507971215212582) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 8191102048734865047574) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 8043699236229295472668) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747652) (lf 123158724870230) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 58830516477995) (lf 1130525566220091472) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391869) (lf 6125057710773940551712) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1155085) (lf 123154631229492) (lf 8560172046994641551398) (lf 1155085)) (node (lf 6936768500368374268044) (lf 981879282807259180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 9187586568371679461560) (lf 7674755338759085572108) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10000416900) (lf 13422641163) (lf 8560262135479863541828) (lf 10000416900)) (node (lf 1414164371814563866) (lf 125351037157428) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 1130517865746268182) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 6494019607249497178132) (lf 3457321) (lf 3457321))) (node (node (lf 6936696433977169445004) (lf 1117015860944044043) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 981894682815184960) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 1130507971483648042) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244383) (lf 1044936278686892054) (lf 3244383) (lf 3244383))) (node (node (lf 125905692565667) (lf 8265123215508996046876) (lf 125905692565667) (lf 125905692565667)) (node (lf 981896882577490058) (lf 136352864600170) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941)) (node (lf 85765396856843) (lf 936849888300892192) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 7527046280383705464964) (lf 102263641767994) (lf 909828291207708714) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1035922479409578028) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 7674521155976508391444) (lf 1941725) (lf 1941725))) (node (node (lf 270357) (lf 1117004867103031372) (lf 1071984269562019934) (lf 270357)) (node (lf 1564735) (lf 126450951569460) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 138004682457114) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473719) (lf 7453367392674450538516) (lf 3473719) (lf 3473719))) (node (node (lf 10805829787) (lf 774704904928591900) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 1116998268757901376) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 1103500667773452336) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424615) (lf 1071975468637028374) (lf 3424615) (lf 3424615))) (node (node (lf 319525) (lf 94563771777068) (lf 319525) (lf 319525)) (node (lf 130305886871749) (lf 8486484170782192386124) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317387923504) (lf 7231799293808627335180) (lf 202317387923504) (lf 202317387923504)) (node (lf 1008892084880637963) (lf 7674593222366639472676) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1335431) (lf 981879286095626284) (lf 1044936279626416164) (lf 1335431)) (node (lf 6862972516324592599178) (lf 8043645201829859950636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 1026940568519524436) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1071944681639903244) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 105562176651328) (lf 1071984266475012144) (lf 11879456909)) (node (lf 864788446912544912) (lf 105560230330420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644776136) (lf 1130525561656688652) (lf 16644776136) (lf 16644776136)) (node (lf 3482023) (lf 7231844334202947633172) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 119852807929867) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 8486421110491804434490) (lf 175926222913568) (lf 175926222913568)) (node (lf 8302034753247350751392) (lf 1130517866685792292) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162439) (lf 6125057705276382412822) (lf 3162439) (lf 3162439))) (node (node (lf 123705863938193) (lf 864776895999770652) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455614661) (lf 1026932878649098316) (lf 114912455614661) (lf 114912455614661)) (node (lf 860261) (lf 134706147917892) (lf 860261) (lf 860261)) (node (lf 3506547) (lf 7453250302382673575962) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 112155286732811) (lf 1071953479477887014) (lf 1237127)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 1035947767908483158) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307144792) (lf 1071950179198124044) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161207443) (lf 1116998270033264704) (lf 999917876880851032) (lf 14161207443)) (node (lf 170428463464470) (lf 1035940071326974004) (lf 170428463464470) (lf 170428463464470)) (node (lf 9224371956933029675162) (lf 1130488178931875862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 8560027921910960783380) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305586188) (lf 1035947767908483083) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7121298999747529801888) (lf 981886980462428218) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1035953273856082082) (lf 1130514568285077542) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 8191120063133374562326) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 981870486714220572) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 136352864600150) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 134706148081752) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3506557) (lf 8560027928508030550048) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1207006484530044938) (lf 126450682724363) (lf 1071971071664193574) (lf 1207006484530044938)) (node (lf 8707709974640019669132) (lf 94565114232876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 1026940568922259546) (lf 6107586627) (lf 6107586627)) (node (lf 25502318700) (lf 1071967771384430604) (lf 25502318700) (lf 25502318700))) (node (node (lf 253975) (lf 112159246434380) (lf 1071975471858253894) (lf 253975)) (node (lf 105015911211163) (lf 1008926169741606964) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 1130491477735243802) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 7010555462912068419604) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 1117018059967332363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 109964048547904) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229092) (lf 1130517867088445482) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408225) (lf 1071961174985654294) (lf 3408225) (lf 3408225))) (node (node (lf 1026915284114751620) (lf 9150566931048665137180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1026932871938080844) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902862) (lf 7305577262904345001996) (lf 16040902862) (lf 16040902862)) (node (lf 109961632866332) (lf 7969849211738563002400) (lf 109961632866332) (lf 109961632866332)))) (node (node (node (lf 1187979) (lf 102260353220619) (lf 7674728333653995716650) (lf 1187979)) (node (lf 12819226791) (lf 109963645501492) (lf 12819226791) (lf 12819226791)) (node (lf 12617996333166656897046) (lf 138001997799494) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3129438) (lf 1071939184618553364) (lf 3129438) (lf 3129438))) (node (node (lf 1261056276323024916) (lf 119855827861588) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 4362592303) (lf 864793388674187322) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 1130500274231050272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 7674755343157132083220) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 85767544537116) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649893058) (lf 1116998268757917760) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 127008828350631) (lf 1130531061630828592) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 6125039693076896153626) (lf 3441003) (lf 3441003))) (node (node (lf 860199) (lf 1035922479140732972) (lf 860199) (lf 860199)) (node (lf 114912724033677) (lf 8486511192379956658252) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 6051225687487578062860) (lf 958547) (lf 958547)) (node (lf 85769020735499) (lf 828755800930730020) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 1597579) (lf 1026915282369413164) (lf 8560226089090658467876) (lf 1597579)) (node (lf 837765199679471754) (lf 864785693569187884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040730831) (lf 1026943867054456916) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 6272640659568023879692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 105558888153099) (lf 1044939579503476798) (lf 14027202705)) (node (lf 434227) (lf 13422477364) (lf 434227) (lf 434227)) (node (lf 52232909840411) (lf 1130485979774369812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 8560009907512451268628) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 123154631229526) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389089) (lf 1035930175722389562) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746396616225063072) (lf 138004682539044) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195211) (lf 7969732112650693017622) (lf 3195211) (lf 3195211))) (node (node (lf 1008894837821505680) (lf 918844285615964188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107132035271) (lf 13422477396) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608659657) (lf 1130525565549002822) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424633) (lf 1071953478672580634) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 9328820276) (lf 909828290939273254) (lf 106507)) (node (lf 103915460059277) (lf 9150503889449974857772) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556881) (lf 1035951066443415638) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 8560081960708442816524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 13422911572) (lf 130857454469224) (lf 1220629)) (node (lf 16644571321) (lf 119852807913524) (lf 16644571321) (lf 16644571321)) (node (lf 15101305051) (lf 1130494776001740822) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 7010510426915794632724) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 1117012563684425818) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933327044768) (lf 1008908578226700346) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162274341) (lf 1103503965637296166) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424599) (lf 8191147084731138834454) (lf 3424599) (lf 3424599))) (node (node (lf 8338730055520019054755) (lf 85769021194268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1026943873765376096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 134706148212840) (lf 7315742797) (lf 7315742797)) (node (lf 3408255) (lf 7674593220167616217120) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112710479126669) (lf 136348502523956) (lf 8560289140584953397286) (lf 112710479126669)) (node (lf 3288719399) (lf 981879283881033772) (lf 3288719399) (lf 3288719399)) (node (lf 119860928987282) (lf 1117012562409242714) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056381) (lf 6051207677487115059220) (lf 2056381) (lf 2056381))) (node (node (lf 86871553228934) (lf 981896878281670732) (lf 1071975472126689354) (lf 86871553228934)) (node (lf 9224227824150619963546) (lf 1117012562409111604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195679) (lf 1130500273828397082) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 882806691967041556) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 1117019160754192486) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 8412634137495366893632) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 134702523875376) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 1071965573032230934) (lf 3375461) (lf 3375461))) (node (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 981896874993303628) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407076245678) (lf 8191020978444014092300) (lf 131407076245678) (lf 131407076245678)) (node (lf 918820095219302428) (lf 8560262115688654241824) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1695889) (lf 1008908580172857402) (lf 936849889374634032) (lf 1695889)) (node (lf 1450033) (lf 1008908577555300404) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 1130484879725854732) (lf 5973401685) (lf 5973401685)) (node (lf 17249018081) (lf 6272586620770541846548) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 123151745449995) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405471) (lf 8412580091001303466042) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179297) (lf 1130512368859136032) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 1071975468502810644) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 1026906483658752028) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649892996) (lf 981890278997311552) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 134704134553680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3285391) (lf 7969714100451206758426) (lf 3285391) (lf 3285391))) (node (node (lf 860209) (lf 900822191598682156) (lf 860209) (lf 860209)) (node (lf 8707854109071898132676) (lf 1026932872340865100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1666395640378834994) (lf 7305604284502109274124) (lf 1666395640378834994) (lf 1666395640378834994)) (node (lf 94561490010123) (lf 7010555471708161441828) (lf 94561490010123) (lf 94561490010123)))))))
set_option maxRecDepth 524288 in
private def p36079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316e0758cfc8e8b012432f86530cb2196c32a827f067a05bc09091db004200340e98255043e07cc1388d2e8de71efc349c7b10e89180e1518693248a189c16686f30dee1bf43de87a10e1a1b7437687c705560ad40e581e10c06490c33d46038cf6180c309865b249649243298c5b09ae312a925c65318ae135c62352498b3a155a922d2450cf649243df52458ca62b7426b8ad28d27188434992450c6a1e74924c7b10dea48ba923c39f0889491630186130cb616242cc855715d51a4e31082a30d2549061519240a487194c62f84d71899490616686f30f7a1c0491fc28b0621462e8c586f28f3f1e843cf46b18d6201d291ecce303ba332291dc7410eba1f12398c7b10e6148e631382a105592c0e32a82f9160548de269867aa46b0a8415552338092195410e821b00420234378523182de476a0eec17703b948be15182f9059946e604a91b8a45b107c2ee47bb8f7a1eec33d522b88561772914c41f0125484e20b84152425489e0bc830aa44b09ec2ee5223a35e09ec32a921f861609ec90f5221806e05f406e521f811e177290cc40b0bb9320e90c8c831911487604780910615486e3298d5522aa354a90cc229044a342a90bc17d242b00dc07152139a6e455469a521185564604166520f8f7a1bca906c09d0a1e0692905c08f0615482631382ab232a18d2641c22319051a863d586a0a23317fc32b91190f1d481e31092058d3a19ea901d0ff0ebd48066ce91ef1b5d47062ff91c10ebd47fe04c91fd805601aa8fdc199068147be21391eea3f30574093807500aa47de35587a90d3d46fe20c91be8d231c7403a86910d6547d63578074a3e701d41c286af23e31e6438d51bf808e194c8df4389869211d41c451ef8ca613aa8f6c021043d47ae6b491551acd077602481dca3d345546cf51e78caa05cc18551e58082010c66e51b9808e050c8dc51e384ee1dfe01c81e28d7b1dfc35e51e1839630f28efc655063a0c0a8eec26d238d476e09d91caa3af197c32d865504aa0964025827323ad476612c91d7835e087a8eac3d30ca645541f883ed1b4e36646d983450d1236f438bc42309d51a363d487168d13103c0b380750d561abc344868d0e4e1c6c21984cf0705474e35d91d18f561ab28e7c6ad00e947360b9865504da0c8c18351cb8caa194c08fc049023d46ee8dd8127008e32728e4c65f0cb21954181830b04da0d028e3c655061547160bc86f0a38702ac06e51c18f7a1e3a8dfc3ed079944f6026913ca37b1efc3bac7b10ee9077632a8653237907560ea800f03b946ce02491bca35f46cc8d751bd816604828ddc123024a049c65a8c9d237300a403551b78ca6105c20a91b59b4e45546d651b38caa021c044830aa35f46bc13b826d2363469c6a451af8caa0c0c6c3831d1af607cc0fc8d49235b46a468f51ab807209dc8d4c1ad03c5469e0f98d7aa34b00e413b81ad03c91e1e2f586978d2e1e1a8d1d1010c65468601d834b0721467e008802503a5467633c869d8f761a743d6c7ad0cad1bc632a8653060b01240904303860a0234181469b8d361bc2349c2cd0de61bd434e86930dba1e6c37582ab0c6a07c415a5181a3021bca8cdc1b70372187a8b3c2eb0992459a8ccc0db03c23cb234cc6990f49465e0c384f8a32b1e7436fc7b10dbd464e04884e8a3234504013518f89f2189422787590e66119a8c6c18b0625462e34e87010625462638086e98f7a1ba28c3c28b2249461627b86e18e621ec43ab46958dc20c4c34a8704a3071eec8c0c7bd0db945fe15691438cae450c370517d81b60ada3c9c7930bfd1cce3d08732a2f702741a046b78d321ada8bcc72f0e871ef43a151778332147a8bac6950dda0ada8b9c72f0e771ef439d51718caa0b7416f82a5043145be361916d8f421b828b5c021004614da8b4c4c900be065c0aa5167832a017c0aa51658906448606d84768c0b184c3029120a2c70bac33a516184e208628afc6770bd21eec3de8780889718cc27b879f0f421d62221c44300fe112a8aec2f50569456e006802306f145660d881af22a1455e16e9151009606bc13982188a270d4c2895155809a10841a983d08ca319fc3285153819200840ec42e18caa0b9417051518caa0b828a7c2e90ce9453603f808f033d0e3601d838c8acf159c2b8861ea29705fc0725149810a022c01351478c46151c8a2c6570ec6450e3d087b2a28306c40d9861ea27f00ec210838ca27b108c1e8513b8076192431683949deb10ac0494e739df639cc2398ef4a27318b432751378046034289ac4c50811069e03c8087034506860d3807b034144ce2478650a26318a4328512f8a061074224512d813644ae1978298a25309bc2ef4513809a10841e445018a26142c33a44e58a0213f433a44e189ca023c270512782ea140c20e84e6a24b195c18887af0f621c0a31bc48d0c6d448e26482ed0ce94486175911f899219d288ec3b90b7e128c88dc6570e8644663de87aca22f09d410d5115836a085a889c5bf077216d2888c6210c6a150c3ce87618f621d82887c5cd221b08b4885c6570db21e243da5109898a19d2883c3b90951441621c84410125440e31a867922031e6c87fc7bd0f7543f631084850c6d43ee05d811ca1f3188431b50f78b8e0a242f941eb836a09c40f550f5899e115425150f38b8a0f7a878c2890b8e08b2319c6210c65) (ReplayFast.packedGroup 6 0x25c6a54da38caa35540258cb904ea345610f8d37035e34460f78d1499f732748df8db299af363c6c68c8f093e4a02663cd591912355c24f91bf1aa9316e66b8c5b011e023467d8cc719ca33cc9484cc799f6316c66b925923ca056c047808d250e331c0b8817302ea4a3c68880750d5a1eac35d91bb19e6357466a8da31b2546ee6658d531b12368e05282c70211331e663817f24e64a2a663ccd7198e49cc046808f19f646bc9474cc7a4e6335c6d18cfb1a224a1c62d925923ca056c03a91bb23be05f466351bb8d5a1eac36886bb23ca056c8dd81071aba0b1c6c951bb82b601ec6ae8d051b2646ec16382210212000410546b38d6601d2943ccfb250e05d495052a399a6127c666528799ae023c04692a302fe4a1c679928aa50f05fc943528fa51e09946c48cf31b254a3e92c8d4f1aa633cc94752a7a51e364a952d2591ab94a1e67d8cff01d6332a688c08f011a194c2ee91b71b3e344494352a399f64a869398dbd093e46d632991b4a53f194c6c48d8f22aa127c6c5528da436127c6ac4cfba51a49cc67d81731b2533ee94f817d1b46477c663ccfb01d6331a94fd28d24e6364a94ed1e524de04240528cd4a5370f4c1e6528d99ae49649398d5d24e64a4462d8cd724b24794946815b251e01d435687ab0da20b1c94e820b04424a6a94eccd7011a021c0d481e2a537368c94cc07b011a0a5294bc0750d5e1e6438d8345252b0e142af81e8a527003c0f2529198b633ba947c2651ab94a3693984171b7a05d40bf928b9a0a03ac66a525387a235526d1cda3011e02349294987824e261a944c265058e000c00281090776083a6d1c08f011a177466b81f91b454a1e8aa8daaa50b369c2098daca5071aac03a5281a37e362a93fcd1304c2353a66bc08f011a177466b4d779aee15b46b35267858e2cc2685c653082a105c6c591551b11335e66b817d1a1649166a482671b25342e66b817102fa342c04680810caa35246828d931b7a49146ae821f035e07bc68f524598b633bc020815b236e01d435687ab0da21aec047807b0102194c16381ab041608848dd8103020e000c24f8dad22aa0f346d383d323f232748df86891b6547a68f48daa9a3306bc0f78d18a3cf491466c4d0b82fe335e66b8d0b0566342c07591e719fa07cc6be8d61065e49fa8f3c08d01d6342c8f3807b011a07cc67d926719ed49fe03d808d053235823c8c7b10f2217fa93ec1ab058e08841054d0b811a023c685527786960de2939c08f011a1772909c55f0bc136ee6ae88891a3d344e132825d1ac13446047808d0826367c6de8cf38af2178262dcc5b02f649dc6a091ad1a3207f46dd92791b79316e939927702de316c0758cf29a1717746a44d018ca6484a62dc08f011a316c2ee91b698b749cc62d8d0b24b234040fe8d5b24f23572680cd010e361e64357815b1a25342e680871b0f321abc0bc815b235a342c6888d138086099403a4d0ba4b246b46854d019a2649cc0b7808f011a021c040865303c600941e880eb1a0146b604680872351344e68992729b47023404391ac9a27023404381e303d206b42af83891a26369c68f857503fa3702689c57924f2344c0fe8da2a4f7157c0f25279811e02342b785e0a4ef05e4047808d24e60acc2ee8d92a4eb023414c527383ba335a62dc17902de316a8e8c26d244d1d46003807523a21a2a369c7510da549c6055914aa4df49bc6774889835e22228a5c037229549be1638d5c94f3030c0608a78a4db00dc05592688e271e64389526b81564882070c03701c149a60b880dea4cf0c7414c5265808e195411b821aa4c702ac067526184de17728fbd1f700e9497e015823b24bb06bc0e951d3858e01d48e98102a4b7352c1638d60a4b3012c65c5257812e0a42444c655009608d410e46039112180a92ac455099e1292596c0391659494e2ee8d7aa487023492152518086082a31ac6210c69493e1368250a49b0a1418b4cb98caa32e2925c7bf0deb1ec437a524380f60a62920c6470585484604d8298a3fb1cb48edc6ff0d51471601780ce8d4f1b4c3a886a69a07011c04b824323f933463cf8704997306d4138821e996f328456380c31305328606080c5137d327e27684e098eb09ac0f14b038c6a264632b879d0f621eba367c6e30f121b3a444c0ed01ea32e2301ccd101d6340a06ec0dd05f2180a3a2c0370156038206ec60305ea2c0c17786530caa2cdc4448745193e32dc4c880ab01ba05c40bf8ceb09a233bc8e28b3e9323327c30182f51606194c6508c7519d6138432a8b210cbe197432a91db02a626428edc6550332264263ac6530caa31d459b4991818626428e2c65f0cba196419e851b19c309bc9164c9f83ba1d1464f80ad0de2335e046808f0bba335264fc655164207743a28c9f018a2a0a34cc6990e6d2cb613591a88e8b195406d8b2c8c07180c911923d19c635f466b8caf0576039c3a2832f19f9335e3298655166e02b4378817b18ea363a3a2c6551506197c32c865b1ac20cf43a2816f23b6344412c81c7141531d626b8b2c8c07490432a82a30c06070466b830318ea484454b4cd78c06335c6be924319c205cc8e691c523b6008400691d703a5490e8e4817919c1335e32a924319ae0c2c13d91aea49316742bf524583e6337a66bd243063e05e40be8cd701d632da921c603247a338c3a28d61065e)) (q (ReplayFast.packedGroup 6 0x96c10d8383190e088438e83d723b6015a954c6ad0d5e1eac3cc86bb0e364a941c14d19884a024420786ad0d5e1eac3cc86bb0e363464952c165000a0104001834902120b1c6d1420da44a331a002c0050ca6316c10684eaa547194c6c6912719f94a8632a815d061633f294fc097130d4a6e3299127239a3632949c653252301341e8420d841a001467fc42b198d33de0f98d3a991b47bc67f4987807209ac0494717809a194c2118c5b09ce0f34163820305de197c32c865b0caa498434491bf224e10ec12a833d0e2e27fc1448af48e2f197c32e80f902aa1954646898719ed0836329800518b61c5c106527b809a194c1e8834d00320f3432d826b23be024c04b9134841b001462d8653041a102c2754cf384f233ca649c3810826103c9428da9192648b2106c20d000a316c329927b09d54a3e13585dc9aef07cc0fb8d76a4f7109c2158da6a45701fc107c09105290836002820f041a36b48d3c42b193f09e42ee420d800a316c329927b0419083e64f820f0201327e002928f04d608349158dac841b00e48d382650082059403a86af0f321c6c35687ab0da21aac3d48727058e001462d86530caa4a348e38c9f0abe0f4c1dc83d72526223410684eb044201fc215806f19394a3e002820f1b5a10ac930420fa34e0994020816500ea1ab43d586d10d561ea439382c7000a4a3462d8653193e0ee410784eb035610ac6a4528d98b6194c275841d085636ca64fc653193e10ca945c04d0ca6108c62d84e7079a0edc17780f90cbe197432c921b081e35746ab91bf2376449c21d8c8902aa09bc67a833d024e352c1878994a4f702442755265883a13aa8d3c00519f635740258cb91a92469c6ddcd5d009632e46a481ef1b754756209840f1aaa4a1c6d44d9f84c2099c6934cfb8ca6316c641c42b09d5096e1349264800b00146de8c83000a367c12d8cc702ce01048ea826b19f54756132927b19f746dc13280750d5e1e6438d86ab0f521c9c34f865322aa369c6bd91d5009a194c67d8db3044a106494d8056a4f7316c8ef91b700ea1abc3cc871b0d561ea4393865322aa369c8ea8db284b700146cf927b009a194c04883d10686096c8aa91b702ce010403a86af0f321c6c8db8da709ae0e0a93dc00524f6331a8efc04d0ca6477a93dc0051b3e320c0b3804104ca46dc03a86ab0d5e1ea43cc87270e3646c432991551b4e01348db8c5b23aa36cc8efc419013e4a3c1e851d5809a194c26b84d1070610cc1a183d3079d354669781f31ac1320e0028c83198f46bc6c94c839b3e013400291b702ce010432f86530cb64754048825b079a0f441e9802500220d0c1a6927b24b209ac9468d511a96477c6638075009e1aac12a87a90d3e1c3c02b8365190614e40eb527ba3aa49ec1348005236149ee0028d5ca3ab001495291d483d300e40f451d5800a0bbc9228d9f236e059c02080750d561ea434f804d0082316c32986551aba086c10f8221004a0f3c1e991d500ae32728f9c07f0531367e24f8dad000b00146cf91f32375367e00291f3245a00146cf91f384de09e46b891e583e635026cfcd9f0bb9471e20683490709367e0028dab1b5e367c6c78c5b238d367e00284291b3e0d24042840d008205940d48d5904ca01d435787990e3634661c28d158abe17620d4c65519723462002c00504f209bc12d80910106127c0b380410ca6324c8aa83d10686175c2af81a9082e47ca688cd4b19af07cc6914c9384f209bc08046899a7607cc6b641a99a6a07cc6b341019ad207cc69b40058bba001424f8c5b0caa10941858d8a800b48b48dd868904ca06a424f8167020201049518da9014a104403a86ab0d5a1abc3d487ab0f321c9c35d86d10e36040c2ee8da908220214045807f0852366c0028c9304151a2624f86530d12335c026842500320f420d4d22d006e040466b826523761774020849f1b52059c20880750d5e1e6438d86ad0f561b4435d86ab0f521c9c01b8c5b010a01fc2148d9b000a082c64981030142037a002c1a9000a06ac1c2927b1a6d324e091865d0cb60884649806b00e200b41ff4c939b521044649805109a210ca66bc49f0d1247e48f2921a8d1319546aa804b19723452080c1010d1209ec9458d8e8d13316c32a928b0616363a080c0ff020201046888689085e4a4412d826f04f609d466b8d4f1a16358411291f700a54a3e00c80928d133444020865d0ca6196c947804d084a0f341e883d306860d34204804f2522096c13d8cd70d124a7a948d1bb251f344424f8c5b0caa362c929c27b0615344624f86530caa0b1c688801700260064044808b043e494a945c655058e35640258cb904ea346610f8d191a8146ee21285dc9a23127c32a82c723764a340258cb904ea087c0d78d1123f319540258275043e0094329842507a134466888d36a3770b1c24f80ff0202010462d8653082e47e48dd842f013a107c9438d55198e01341e6809307a6015412d91f6a377127c62d865d0ca6196c6d1804d084a0f341e883d3004a0d0c1a68409237602548ef809304ea355a8fcc417093e010432991e5085e107c9438d5519ea331c02683cd07a647e412d85dca50f107c940c2750bb9479624f8c5b0cba194c32d86551b46013421283cd07a20f4c0128343069a102402791bb23be331c13a821ea3bf010434451bb8caa096c1308093043e) (q (ReplayFast.packedGroup 6 0xc68980750d5a1eac35d8203000a316c329865524b621ec08480a1014a037c66140a9800616bc0548d9f04be34ba054c5af014e010403a8cd723f209d490980a88b5f000c6b08d4b23f209d42d740a7814e31e4001888924b2029c8d78b319af64a9c02080750d5a1eac35d86d11aba03941638cc681cb0014020810900020a1c10540a78122316c32a842b1662024462d865506161094048800300820394212888924b2024400180411a9e352c13080a698f305946634889800622248d84b3583e63522444c09118b61954215888916630c2c17d48898122316c32a830b084a02440018d510b5f000c0208d9f014d039668980a781ca01d2001cc5b014e09ac001840b0b5e17748db8c5b1b7a47bc6d345af8b5e102c13583810826105c44491df24c24a12444c6531b5e36a493d84e68b5f102c329840f081a1c748da84e719e649ec6cd4003814e09ac62d80030b5e059495091cd25360bea2d7c5af0006029c13592590072001462d8b310bba331c6ae86530caa2222598cd3b083e10a46ce45af814e09ac62d86550616029c13585af0bba331c053826b000616bc2ee8039000a316c32986551b762226163887d0126027c6d9471f8856107c6d745af8006029c92c80050b5e4a9c59845af8082194c32a8425083e36a46c68c790b5e355a2b1c2c70ac50f4627582fa8007000c38f83d118b6194c2758dbc8e3f1c7c6638003014e09ac92c8039000a03e462d86530caa222404d809324de21f2444c4cd11111c7e00183d1a51e029a001c0a704d6316c32a830b000506a62698c388007000c0d4816505f6109c6c441a98352331c053925903524a9c020807507a2000e0538c5b000605940b1871f1991000e0d48cc7014e49640d492a7008201d435787990e361ab43d586bb04d600e40028dbb058e042400192949663331c02080750d5a1eac35d80a704d600e40028dbb058e4a5c08381091b32048c05080a3196a2c2e01880ca8e3f00e48ed8c748353029c92c80050082194c32a842b084a10a417d81a91b1231dc6a98d9b0b5f0b1c1328563966e01d42d685af0d5a1eac35d8cff02110bee0b281671b1d06a602081a900ea0bec2b182651af9158e053925905f635320d4c42503510bee212842b00fe029c135925900820bec0d48075225633f41328cf485f710bc0539259000a010432e86590306146c0d4807505f613cc6c782651ab10bee32986551662314c10382fb1a9d06a6053826b01cb3454054c6af0f321c6c35687ab0d76471c1c292a51b15029e0538c5b23b9029e0538b0b01ca029c6c6841f198d029e62d8653014e102c27580a9236e36f2054c40b24c1029e05380e52519029e0d492611a92059402080e5035249849228075014e0e040b2804100ea1ab43d5871f0da21aec00286530caa36cc6dd91b5013e0b1c0d59289077a21f4083820b07a60144091822100e23272053d2450c26182c2c38da70d5a1eac36886bb02ca001402086530caa31ec6dd82c703562cdc084820b166a02a405385c10ac644620d4c0e50352491468c4d3b9b4e106c6d94d1982ca010403a86ad0f561aec00286530caa31ec6d98dbb083236b41638b37021216b42d78cff8152029c88c41a98122022c0b280e50082316c212841f085236a46d78d3b1b3a099c03a86af0f321c6c68a838901c6333a072c1a901ca316c3298cff09d532ee3d5871e835306a4205840f081a49848da41a981ca316c32981a909d5324602582690125096e02683cc8353039421592450856022c020816500ea1ab43d586bb000a316c6dd82c70212028405280df19a9039607281a90e3a096c585d261198d1c763298411081a47a212dc1a924c24914020816500ea1ab43d586bb02ca00140208dbb058e041c0918c5b1112361c04d825a8d57026c0cf41a981ca06a46c48429198d06a620580e5000a01040b281a9248a01d41e8c6ad0f561b4435d8165008246d46dd92890d5a1eac38f86bb02ca102c03f8085000a01048da8dbb077a0b1c1e983d507ae041c6cc8c9d024600b4036425b865e06720d4c1650816024404280410caa10942148d9b1a6a099c03a86ab0d5a1ea43d5869f0d761b4438f81a9077a4a246a9825b0436324411080568353099c03f808500820f4c1ea83d71b2a324412d802d1aa649f403740e58352498466381a924c249142078005008203e462d865302ca01d435686af0f561e6435d871b0e3a32ec04d8b0b009a0f4400c8023012609a4072929c96171abc3cc871b081e001468c83850d5a1eac38f80410ca619546de8dad1a9236ec23783bd0ac20b1c6dc83d51b822c2c1d38d989a330d246d64cbba4c2222621786590cba146c00286530caa36f46828dbb09e6499a38ec38306860d249498dac835306a46c78d2f02ce331c048840f000a01042128d8b06921c7468a91c68e3b1c6438d87ab0f321c7c35783bd00ea0f5c1318c8f04b6353a0d4c40f0082316c0b2871d248a01d468c8da30082059403a86ad0f561aec0488085000a03e494e81a9111211d465d81ef197d346635787990e361ab43d586bb02ca103c00280410706000c08482c71b751c760b2809101160214207804118b6195438e8d1900ea09941338d411a4611d410f8cbf23b7008406f4da38116038a38ec42502ca0244042840f00821954954807504ca099c6d18d230692) (ReplayFast.packedGroup 6 0x12462d8121014206ac003420d81c6327c08481e38006479a071c10918b6194c32a808501160244214820d024200840718d6703e6078c69a40e38212195404880850ca6316c10681210042087c17d80ad03ba000c21580e5083e022c07181e50abe15bc12f42fb9a2649fc6a5425f85f636c40ff8d6c81c7042420f86890202102c0848d9f000610ac072809101c50836001842b01ca107c214840b0122337c6738ce919ca098407141098006316c32986550212338c91e804904bd04260848c5b07760f34135815d0cbe1974329865504190f36084820b02b90bee20580a705f633321ddc10902ba082c04586530caa021462d83ba8417077466a82b31a9105760018cee82130f4413785dd0212338400186530caa0f340ae8ce90e3e07741058cce879b000c214808b010a33940ee8ccb079a0acc69a415d800610ac21281090ca619540ae8ce71b560774666820b88ea0be4592415d84164964001842b01ca102c045808504de316c32986550ac607740908021015a07942af80a704ca0574660456384164964001842b01ca102c1378cdd04ca038a105c003084a082c001842b01ca102c042826f18b6194c32a85630242008410f869104ca099c691469184de038a2b1c00308560394205826f19b2099c071410982120f460018389a47a338c32986550092316c12fc121015a03a4657420d8092472c0908015015a097c049410984de1774001842b01ca10a4212840b01160214084826519c209bc62d86530caa08341e6838919d207740908ccf015a03a465943cd8006316c329865519ca0eee090802118e90e260018c5b0ca619540718ce703ba048466680ad05f703a4658420d8212010c13280030856039420580750d5a1eac3458429084a0214670826f07120bec1068da88713010c00180dd18b6194c32a8ce51a6a366c09081ab0776028400342fb800610ac07284250816038c105cce71a6e07741598ccc8213338408492590415097e04b809b02b1082e0018cdd03ba330432986550092316c09080ad02bb03a465341078092041a084d26104de000c0428425085610a40ae820b02120394133820d808a102c137800300ea1abc3cc871b01c633a438f8d1503ba0e24667420b8006316c329865519ca041c6a9415d8006316c329865519b2041c69141098006316c329865519ce3554083d1ed024103960b4816d19a6077467540e39a2a029e0228691238d00163c6870d0e160c5a001c003235e000c071840b2449000e0718003000a197c32986590caa041c05391b71af6042407282c71b7a449c19e8d05061e2bea072cd93014f038c05382792431029e071840b18b6194c0538d0b09d6363a053c0a702ba03940838003000a316c32f86530cb21954163820b224e0cf457d830f1919082e10591e501c9082e07180e503e63402053c15d01ca041c071840b014e001407c8c5b0cbe19743298413082e082c6c78d8b09ce4a8c893804d237e0f3421d8155191e049c4d2420b81c6105c20980a700060014163820b0e2e324a105c2030cbe194c32d86551b5646fc12a8c97044a28120aec10701c6029c62d86531b1a05746ce91551b521054900415d81c6102c64f80a70826105c6d487171b5d0396071840b193e000c6b0810701c6316c0ae8d6701ca10541e8415d81c6029c0018413082e35a438b8d70820f000c0838d7b1aba012c65c8b348213029c6d9410781c6041c6a781092436105467d8d588213105c8ea928b1ab1041e205928081c7488c2b18cc701c6158c053815d00820834001825f24b249fc03a86ad0f561b4435d80050ca61954163887d0212041c00080a30246082c1108225044636cc65a8c9d1a3e00bc17d45af80720e7c2ba839281c7097c92c80a71a9e158c0ae8041041a000c93f80750d5a1eac35d8039000a03e462d80e32539158e053815d00820834001825f24b249fc03a86ad0f561b4435d82790ac616bc6c6841f0bc215bc0ff8d908b5f09e405380050082194c32a82c710fa042408380010146048c1058221044a088c9168cb3192a345c64f802f00fe01aa2b1c27924b2355c20f85e10ade07fc6ad42fb813201aa12fc25f1a9207cc106425f814e097c0aec16502ba4a8c17d425f8ac6097c0018d13041a001402086530caa01d435687ab0d761b440f98d2f058e21f408481070002048c1058221044a088c64391ff1a11158e106825f250e335a12fc20d014e33da106c0031af6097c17780a7000635b420f820c84bf000c6bd80031ac205940538d6d250e097c6a540a7814e103c206871d19f646d2072c65323d5029e05391af01c90f468f78d7081cb029c2b19259254e01041e88cc702ca01d435687ab0da21aec07c80e48ac70f440538b3481cb357493780e487a3000c6bd80a798b6195492980a70006001402086530caa16bc1e89259193e49fc215842508520bec63b8d9b1b12158c6a943d1814e16bc62d865310f60f4405385af10f6000c44480a91a5d222602080a70b5e098403a86ad0f561b4435d8889058e0392444c0a70b5e21ec2ee827519ad21ee21481f31a6916be0018d67085233cc69380a99aee175a053c0a9235e029c62d865307a202a42d7925900062cc22d7c003236202a60539225014e327c62d865307a2000c02080a91a2601d435687ab0d761b4412f80e5058e07cc697425f8082)))) (q (q (ReplayFast.packedGroup 6 0x12da6ddc531004d36e626884a69b671ccc2334db184e60c1a6d7c7110e5136b614585f29b5710c46d4c5c507c1369e298852f004d368e21784f69b3f00fc0218287045d367617286749b37065c0c880929b3300fc02182eb05da22bc4108d95851208ba6c9c0c70269364623e8d609b1f16ec4ad4d8d8ee61e5a6c5c13510ae031c4834d898f5a0a8490782d09b0f26443194d7d9aa2241a6bdc6570c4a241a6bbc2a105a135c60d782189abb011401f8d5c9adb01140218d529ad310ac2ed4d678f3e1dda6b0c99121f1357621883e09ab7010401f8189026535660c1833a9aaf1e7c87c4d538a4a16da6a8c4510951353e13982d7244d353639186c49a97011c04a80929a9300340e94d458ce219cc1ff4d41898212ea69dc34b07320e323c7c5650ee21e3a69bc02d00d934d612d9291069a44d2693c02f03b1348e35087189a3f18ac0ec4d19898e056228ec5d3080d145e28e86650a2d345e13682949a2b0f6c02b411f8236047c05d84b49a270a54688c0910889342e01480ce9a13027c14a4d05883a13a2680c31d061114de29b861e99ff09b41844247848e19d267ec08d01bd33ee93a819c86af0d5c1aa861e99ef010c13291d299eb0cd4196867499e7027c14c4ceb88221c32674c3290ce93396137829483c700dc0f14ce3864609b49084cdf83020c0266cc26d0531335e17f8092815309b40c080a8999f06046674cd5868a0e0a669c4270729333e13d8ef4999b109c1c64ccb8042033a664c3db00a9330e20d838c99830aac36f8703062132fe2a886470b5532e63a584a2849709341258674996b0c8433a4cb3a41e1eb2658c34b071932be13d85de994f45640e94c9f86960e5264ec68f0db9325e1a2838484a7106c1ca424f84a619c41274c95829201aa302c36f0b9e18142aa4c938e8217fa647c02101a1323604c83f700dd321e32b8c7b8e160c4a1a8c351069e187a63cc1670e1931de13d830898eb0aac15a8c5b8dd21b7259ac69d0ced2cc63d98b258eb613da3dec7250f651ee632385a88f6f00a493147b5802244da050c03f0141029e20980a68f6318a489d47af805e454a3d5c65522ad1ea620783848f4300bc0e947938c5244ca2a2c6230a89040e020810280af00fc02b410580820412029c03f00a50efe02283be877b01141de4055807e01523c4c43121e50abe31382ae855b189c15642b18c4e0ac2234c62508d111b6312846c88d7189423544678c4a119a155c6270555119631284648a8f188c2a345418c4615022a1c6230a851de63d087928edf1e843b7473f8f421cfa376c7a10dd91b363d086cc8ec71e843b1475d8f621eba36bc7b10dad1b063d886c08e1b1ea494146878f521a1a385c70d0e151bf638686fc8dcf1c3437346db8e1a1b6a364c70d0d911d6e3ae875a8e971d743a547418eba1d0239bc75d0e6d1c963ae87248d8f1d7436347738f121de23b8c7890ee11c8e3c487228ecb1e243b2468f8f7a1a3a3b5c7bd0ee51d4e3de876a8dff1bfc3a9472d8dfe1cb238ac6ff0e291c463d587108caf1ee432b47b38f6e195a3d7c7af0cad1e5e3da86568f2b1ecc32b45ff8f2e17fa3c7c7950bfd1a3e3c785fe800f1a3c00346878d0e001a57dc02f019116be20d85ae940b00e463a49a58c4e48d2444c04b22c11946314865090f718a489c4799813a44ba1e4c04d079101ce023807280df011c03745578c56155a1e5c04d07950f3e02683ce83cf00e40f341e58072079210fc04b043d085e02582168433012c10c421b8096086a3c6c04b22290876025821c85bb195416e46498c52192225bc653096d12e632984b88977194c25d44b58ca612d21c7c03b071d01b6023806c80d7011c0354071808e01c206fc03701bd155631585548abb18ac2ae45598c5615622adc62b0ab5192e314864a8c9f18a4327464d8c52193216fc65505bd0b6e32a82da8e3f012487d411d8092047208dc049023512f632984bc872300ec1c8439380760e4a38ec353227d07ae01c81ea8e37173c33a4717806e470a36cc6e30da31e2436c46bb87f6140235cc5d305d20942357c1712429054601b9268829f0544339814e8d5b174c1284691828600a4069468b82ea13fc0cf439580760e52344c4ff0cbf05d4274433fa29a13a219bc33f0cce0cda2b1c4d3149d0f4634f87a90d710f3612b809705310eee011837c871301240bd80a885f7072c888425f807246a2106c1ad041709e43bf41e382e2024a0eec26b035715bc2ec415d835a0762090c07b00fe13aa084c04b222d040613a85e081cb109c2c340e38096197c32d865523b2086a054c09f083a024a050d1f700ad01d613782988007488c001838900ea02a40718653009a316c32a80e502ba048405680a081cb07740ae40e3884a327a054c10900ea02a410581e28153000c62d84252526008c37891e680eb01d40ae86530caa012462d8121015a0774050ccd501d232d203ac0e3193e042407180750142012462d86530caa048400a80230152349c69a83950ada07fc6a240a98212038c03a80a10092316c32986550242005401181f30212359c6bb83948143000c0548cd880eb038c64f80e3041a028408485dd04ea01d408040a18006316c32984eb01c901d61a48413008a367c32986550092316c09080ad03ba01d435687ab0d1634440508cbf01d23292050c6530caa) (ReplayFast.packedGroup 6 0x1f641758f83065e0c7c0cc800311aa20ac6c581d310023e040e4885310ba08147fc86750992130c41c8849077238c411490669ff3213c04280770096173c41c844708620a1c8344f8180963e026c5c32f05d6012c7fc8d8a91ab0bac7c1831f03320cbc46a4ff98016007495f85d103b13e067c08ff9058e3fa40f98ffe9ff33fe478c82b31fc523ee2cb854291ab011c00d800b0096007402480cf02ae19bc26484c304aa074c46a88fb102e03140e38e5f1d460acc75548d5853e23544398881018a0ab496092d091ab0a7c96a86e511aa1cdc480881b018a11440e3846701da397a96ad239055603140e3880e91ab189c37392d5018a235440785cd0cad4b5637287370dba1ba402580491c1e23d4968c489259f11442334e0f8546383a3ecc7d9259b4b3406180c1107d4b363e880c50fc91f663ec801b0016032495e804b009221cc41f82a3055a1b7437488f51c1f036c96647d98036002c0648083003a1dfc95e804b0092383c3e987d105460ab436e86e90fb24b3c15180eb259b4b3415b52cf9d1a397415981f31d2a0c7474847d98036002c06480770102012c024831f033e1f6424792cf25a1383e00d800b0192020c00e877f257a383c415829f055a1b9439b92d525ae0cbc18f8869091e4b3c73081f31cc94b3e96780ed25b30acc76452d7808e012496980db10f14b56440895b10f14b4e72d8dc3024e3972968d2cd1cd14b3e0768eeca59b398c1638e5a9c1f006c00580c9010600743bf808106160be475f8e0f03e60cbc76b52cba58e247a964c44f08fe119a963c0db08fe030c23b917308cd4b161dc85b6a5870ab4960c6e70e713e0e023801b00160124067814e9f03011c02580491bee3e041128f82a57f0bac023804b0092093c12b832f0cde055295ec0810036037a95dc4cd0949336e3cb86970bd10b46025804905a2336c65952b98b82081416885b30ee61be23c3c7870f2d4ade3cb87650a8139fe023804b009237ec7bc812b1cfd4ad66c685b2a5671e5c34b85eea54303fc49d51758b76171c4124e838b2a150a707c04700923a0c9508e950252383a7bdd1750f813a0e7418f7aa56317143d952a38dce4a8a957c44908094ab6150917ea557134425252a98ef21f02953c6970f2d36ce6d98794a54b477c23252a38f4e18d2741ce83025637f2950c125024e374a70ac1291c294a76135928ea53700b403752978b824672165c5c1040a1eb490782ca837706ec0de861ea52b187c0de91508d63010c12e86b0a51f06b40f2528d89d24a2e03d8446a513027c223528783fe411a942c26702da47d211bc029012e08dc0375283813605cc049527f898a0fbc33a527d813605d4049527b88520e4a93ac269046a355e0d782168e0b0c4c6ab8704a4df170c4ae47bb8f761e6a934c4510949499e2928544a4c30f5c1ea8dd4a4b70a2489252598bd6494e34b87a29cef39dc07480f31edd39de77f80ed1ced49166ee80ed1b8548f637984a4a46b0aec32646a7844a014c353925082c7058c0528102a44f1d6c3d95223809609cc049521b81720c1290cc0330aa207628eec07f00fa17728e5c1770166037a8c5c5b3227f0bbc10182daa22f1d2c3e28676a0eb092414dc09700dd0a4e14d807d05253eae8b687049f2f081483a4d8f8676051c33a4d8b84a209540a58003049535f6264806902b135662cd859715d902a6054834099db0f5427b4c8185de3562054c0a90a3d2576291854292b7113c23d8466928b159449bc7530ebd239622788e4924b13e4483c75b0f89239623d923708ce22be39987c090431a0433a40cd81a6003406647f5a3ba1dec363803f10421fd40208d8a9043208449b8041008a010c4ad91c30ef61d2c6be48858b861eb2410d11712ba130c41086290ca6241c33a88af11ca2212457d11712ba1a04457867f128a010402182f3059e1bf43e392371249239688b895d098620843148653120e19d433f894511ca33b4020803f0226320402280431b1e472c3cb4d998ee6470a42bc27306112086020804305da0b9c4108857110a0a8416886f90da2171c6cc48e58986194c88b895d0c52010402189070cea1a0447288af02ae05640898183110a0bcc8c582ce920f16e4022804312b6470c3b989071af718943cb48e5a22e257402280430cfe25146bd882100d223942e2913e9af7445c4ae8681115e00fc02185c7051208bc36d8d7a99db01040228043027e256c2dd91c30ef61dcc3928d5d11ca3e5c1e185d719da1e5a7cbcf971f5609d42ec52018132111a8ffc6c9026947de2a087630eed472e3b991ca86ff189c3cb437786ee00441bf51ef8f2e1a5c2f951ed8efa1b6c87851eb813201ba8f4c02d07e20d341bc51e78c9218342ab51e5853e1b9c15551df8e6e1eca8eec0450086472a8edc4d109f147662de8d6ca3ab1cc43b085410bf211928e9c4d709554736227873108c9445e0228043222e1e743ba91cb92b6470e2dd85b4a36f0bcc16751b5807e010c6ca51b18b8a1e528d4c5c51ab945860898156a2af17048a9c7ad0ed616d289fc95b1aba43ec2da513b8d06145289cc4cd0ced44ce14f82f5056d44be3998464a2571e5c3b985b6869f18642ab855500660d3c1bc51278ed61b5288bd0f9120e11f449246f78dee45b491c511583320cea77ac4c31de943ee3b58720a1e71d5c27b4ef58226)) (q (ReplayFast.packedGroup 6 0x1d5639d8754a5df42cc96dc08b00f21122969c0c125a54af622792bd259745cc8b252bd818a256a950c2e505b9453e0b38129093e33241e8914e871f10a41c74fc99f9207cc7e251f7811e01fc0d2517580fe01f42ef514f814604a408244af895e0c12353d19b0efd00061638225229e040c00086a6a29f1af43528052a25f01ac037911f85ce447a353c25d0d4d41b61ad861ea0cf00c41be500f884a0d6c1e54fa5876e12e27cbc7970ee616c27adc7730e913d0e3b586dc8fc31f8406080c513751f864bf80c315851f367a187cd018a1f827a1c0c3018220ea756cead1d6611cc72f4f378072079400e80929e6b195417186749e071a0c8a742538762094c1da4ed18a4a1502736c4c70a35396e0b99222932316ec26889910bf238ae2d88e0fa37a19da4c8c4d1222e246249dc5c303960abc37186e50eca1cdc2a185f908cd11862fc84610a8924b6338866f02aa054c014806e904b14b441243e58f2e1c8c1f249278b8614948fb85b09233134425147bd8f7a1e2247ac5270b61221e17685d300d20952441c36b06e6009a1ddc00d077521f617a831290d300b403948538c4e4a82168d2bd0fb2214c04182d10102012c024892701b63cd478182c706163d0a429c7d9010600743bf80850106176c0f0904890931d8c3c248138b22257a2f6c62d0bc31a0432542d185960ba43ec804d008e012c41582d1049e095c13f85b90ba61744436888d1106165c29281cb0a86403c70c876107ae1e0c2f642d1911a16ec1688ff911210b463ec881311061a0416885e10b4621a22f0c5e10c95204e005801d0a720762402c79522da0aaa165c2cb102622447c08621100a4b6c4c848179e7240ac159907890270b2c3ec868110360b442f0864b1026221c4028085010601dc14a828703c2176c81b48138b4221a22f0c085010618b476884e110f2383c2f090bc8ff31cbc284c73b08ed0b4695e804d008e006c005804911d21f4c43c82d110e6032c22780c301b64b1c72d8e6d25a6133424f8509097221f2168c7d90d0221e495e80850106193431685e101b63d42165c7d9257a0b2c34188e905a21fe440988171092193240bc7cb009a011c00d800b0092032c407844f0186036c9638e5b1cda4b4c266849f0a1212e440b4849810a020c040862d0bc20c2c17c90a08ff31f6447492bd10921fac3fc82050096036c79a48498fb2021404080491092126c07f84eb1f4a214c10284d71259214e02580491f2921263ec82f9109208140268049127624b425f84b909762434266844d258d2126041808100960c2c83644e381864b22168c2d1010a020c040804b10520c2c2ee8f9712c50b2e16884e31052244c1658962904b167c2aa47f18a4e4462165c62505460be41654637845238aa271c6810c6e209427182eb0c52000c409891f11ea21242448625008e01243f888e308a2060c48c84c302a921262dc911f10911fc631280470092238c3d981830e6e053c05f846689c718dc3f588250c6e1f6442980850102012448c84e30fe1214e3ec8ed110a5209631b87d9099a20947688df310a7204c42988c2904b18dc3ec8825125a2464409804b009208143f580ff1f291e3e0f0878e904b0bac34087d90106020403b830b052a0ce231bc637104a13347078df3809a012426184b89bdf3cdc6f983d51bdd3cde1eb83d91eb53c166728338904b1f64042808301020c2c27482f921391fc607f8fa48c6f1f6431b87f11036021404084e3104a383e26984d71269362e1af912e904b4af46c588252089362e02580491e0a3cdc1028d8a904b020c04082b30616427240dc083101700743bf47f1810a0204271804910361f2c40b80ff099e3e9231bc6810fb201340248ed10c96193423c8637097212ec266844d20ce1fc440d880f1016189441288bf88622cc23f8c6810c96193442988bf20ce212470787f090a71a04325801b001600742d181d701964b344298ea8a0cf0134023906707520e9c2005067810a01dc0268047003e002c833808500ee013402385cf255d1fc696587f0a0cf11241bd84008c6f1f6433986810106020403b819f0c6d383e31291df1c1d3b460428081009a012430784e90979383e966895a91c7489c27c4637852a0d02168ce0f0c6e1f64471906722ea08142e082a3008e006c005804b05a238ac09480cb1da145d6486862122ea1d743ce848b21f141be21d851e9f2f0be47cb494b817e11aa471c8e9009a012c97784c90986238c49a894b040a0ee483752f18e6e1192977c2eb25db011c00d800b00924bae0678156a5d3132420248498b9a212231bce0f0c42171c31b4e0fa57a2004151801b0016012c024880f019e031415686dd0dd2383c40952e7855a1b9c3d390f8904b16fc41252e58b2a4442971c7650dc54b8614f80c105594b7e14f82ac91d30bac023804911d14b7605f8156a5b717044464fff853e3ffc15552d79d16049c6e452d58c420be488151ffa3fe195a95fc4bf033d4a868a189a4a0d31e7436f89a4a0cf1f440e389a51fff1b9c3d38f8090a7071c0e488528fb31f641604e7f8a4a150a705c04b1cfe382c09381291d1d382e73f8047009637340928e0a9ff318844c88f818b3618d26c5d2a10ff123a6263819902a923562438d608c6f264431b48498b8223a23ecd2bd01060134023800b0096007431486810efe) (q (ReplayFast.packedGroup 6 0x4dde2648158a6eb114423253738cee440688090f8a4a3170c2a35227a44e13ea286c4b10239141e283850c8da7074c2ad450d8a1a19d2358d2510da61ac29b8c62b1e05380e09581251c054dbe06388f0a6db1d6c3844149829219d29b5c12b00a94da692985e8a6cf08a402b53658a5a15529b1d2530be14d860f98dcea6bb4d7401c935f83e607e4751535d80724d6e75d81ef1d4d33a60f98e6086630cc467453598d3218ca9abc2f50cf14d5637382b0a32b18d48ca82aca6a7410c0f99080a6a3000c33a534f8d0619d41958518a69b11d448d534b9e7a07cc796500183de40029a4c7bb0c694d061948cf2a673005400480c8a6674a8c96f532f8396212a994c1ef20214c9629285bd0a854c662968556a62316ac2d4852d0ab54c0629185408b0b1b7c15845818b0a18342c04f7d9e8a03ac7e54e11a5fe4c026ffcdff1efa04a47084dff825604946ff424787fa091a97ec5d300d2102296dc79d21d31b7c1554855810e01e40d2890489eb13d4874864710aa021c03c8015001245ce0d290ef819e2412874d0e901d203ac043885500f2069400a8009019e4c22874c08710aa01e40d28039006e43a478a81f71e1143a601c8037002a002407780cf1cea07dc73050d585ce4c42482c0371d25215648290d509ea124c2d0931f1f7e4c9c95e8854a1ab13d44828647007200dc00a80091e4a03a40678ebc9e5f348c02a49058d0213d4797842f007600e401b8015001243541d7835f120a190406790ef22e607fc8748f30a2e700e401b91731cc23c8c077832f1e1145ce01c80eb01d24c241978ebaa1df13d486a868100763cbc21783af06be241432080150012033c01b81f703e643a47a08e75065e03bc78a50e9802a002406790e9007203a476650e9802a0024067801721d24be40ec80e903de3ada874c0db263d241627a84790c9618b4977931921de24142b090ba920b2414491844f01b645ca86ac49309e942ce0ec8fef8ba219d227acf2f085e00ec01b84f51fde0ecc97788c101b63daa7f7c4f5007200dc86a90b325fa3fbc79650d58b4642ce85984f50072002400b92db03b24354999932f1fe143560f781f326720cbc80150b389ea0aec8594953889e1192490c039006e03b407a8f0889eb13d4797842f0076248486a83b30c7e4b6a490c6810c924354874932889eb3cbc217803b0012005c49084f50766168c2d081d910aa254c9a081cb00f2022414c803b006e400478d8473263d330614f8cc089eb24847979325112620cc46288c709ea0a7c0e582ab0dbe4d1e381887ca64b4bf40f088cd0c5a4be2490cf2f007600e49a48921057640f2490c42f00764d1c1d985a31242212c23d88409243002400b81d900f2022414c8039006e4c947918fe508e62482992c039006e07e49928f1788e63c5a9a4cf2f085e022403c803b0012005c45d83b30b46076414c82bb260140be7f581f9205d4d1e462847b118124860e58920a68b0a2c4495343993a0aaa97ec59d0b464bf29a0c1e1051622b24a9c1e112a521560f08854a67f49bc99ed2e305554cee03c8089053200e4996d32d1fe1423e82981f3211d4ce601b93379e3e03ac7da533583e603cc7535333807200dc998cf2d01d63f02997c32f265b07e48194f65811601e47b2532b807200dc07680f31cc14c6e01c803726354ca686a85a32652002400b81d9007200dc241884b1282036c0e58f16a653002400b81d9007200dc420892103964c6e0768f16a1d31684994931ea1ab230424188c49f7f07844824f658b461122797d2ef1f7e00e400480171e5e41640fb81ef21d240840ec85a321a93cbe01b80ed1eca4c6c01b80391e5e02240f98cf31e7d4c6e01c803701da3cbc7df931b0d024ca431686490b424352994c483264f07844a1531b9f7e4c9c01d808b011200e40f088c1124618b42d0931aa64f00dc01c905901da3cba992c28b1139438e2d0931ea1ab00dc01d808b00f211248718f6521aa11cc460531f83c2248a977c08b010e13a296dc08b010e00dc85980ed09d23d32859c08b010e13a485b4fbf8116021c2748fbe9d273a4c07580ef1ccd3a4e74980e91e193f0e00a8009019d3efe859808700f24bbc32386411f86069496d8fbe9f874bbc3238039006e3f0c98f8f2ea5df42cc977532381d63f4a990c08700f20694175819e9f8703ac7e1531f806e4c7a98ecf4d01d23b9a859c087011613a485990ef006e4c7498fc1f71ee14c76043808b09d242cc87780e9002a00240678f0183ee3c02877c039006e00540048f2f01d2033c7655061a0c243642b090eea167191c1d490b2a63717742c25319807642b2592c677164a1f1298bc2f50cf64c5618893138e161f1a6bec2ed1af94c46261811302a540c636f82ac8eab1d548b24e6f81d603bc7374fef81b623027dfc009002e3fbc0ec92f9007200dc46681e120aa3cac0ff80eb20620cbc7df530f811201e414c4fe183ee07fc7dc4fc380723f0c0fb8fe0a61b0b8c19e530b898619d2984c0391d3e07dc74653079dba07dc75d5305a58248e27dfc0391f7e07dc7ed517388ee45cc2324fef80724c140fe81f71fdd4c1601c905503de407a981c03b006e3d1c0758fcca60300e481581f91fcd4bfe0f981ef1ff94bf60f088cca5f717442ae52f9807600e497bc52d0b054bd601d81f320f94bce004801703b1) (ReplayFast.packedGroup 6 0x51f626988e2a8f70d4c21083caa8f302441844c7b98f61f1aa3bc29f08aa4462a3ac5250b7a45142a152db853e4b6a7cbc5250b7a3e5a6cec6551b3951ce20c8448a8e3135c902546fa5221064204546d830e489aa35c08f061151a60119290a8cf134c61a54658eae465aa31c2e9104151863bb87631da1517e310862315d91c1617a87049253134c4945311a6221572a2ec269043d516e0108023043e0244948543f811a023ca1f545984e6515e0bc8306a6db4db418b50f38d2643ca6bbc0f91aed51560118011019d10f621e8092a8a70314156544980325122a28c6290cfe19d2a27c6190af951362408c0c9aa716f46a9544b821a0552a24c08b25214ab631392aca88f1cdc3b35445a54648e2a21c42504ea50fa9d6d3ad0bea17dc2db8f5b09514eb63d6912b0e864eb2a20c1bd035e155aa1fc21f004a4a42a0fcabf283e2b1a6b3cd6723f14f6e2c7867727b61f02a1ec47d188150ee3b982ef27bd50e61b78824a86f43e43ce94358dbe1cc49dd543383820d7c2ad5431813a1122a17c69525bd50b6a138c5ea85716742969416a853135c62053658b3a4d92a13d11b281950963ba94238f0617a2a10c4d1222e5032a0cc59d2831507e4c88ac0a83b149441b541b99de17ac0f68564a8331dfc2c054178c5a15f2a0ad16d0561504e17a8a86a82313442698c08a81f43d4608540d88a224628bcc4511aa245e4232540b89ae30faa04c2ef2691501e96f8fab062d501687f8ce685f7166417d540380220762a00c6010ce94ffe00b8089043d4ff61478258904318a441053fb811a06928c0cd77230226923ddc7bb21f14fe60d7855aa7ef161c2bf85a107194fd621d848f0a294fce1b7855aa7e300cc20453ef88f62ed29f6c43d27d70dc420453e98c4e311c2e193d2a7cf1ce437392dea7cb48dc56953e3a3864f863b993df8f8619e29eec37503a2156a9edc79f0c694f66063844f13954f5e3bc8776a7ab18843128ac8a7a71e549e8d16d25bd4f3e1ba8408a79b070415853cb88f631326c6d1c30b7636329e4c26905314f1e31193b88263062409853c387524f0a9e2c1b504e2087a9e1c39d0b014f06243847b176d4efe3b991f8a77316f49dc53bd9d3a3be42798efaa777119c2fe82aca773149489551ff8c4a031c8ff53b78b8631c23f8c44f0fe14ed62408d60a67f170c2dd8aeaa25f162c99f4fe18caa44ba67bc16519ed25162c589449f933f847e4528d883a4a3241bc5c3106d4e362de938ca57f05bc95f528384da4a0a963c44f258d474e22a91d2a207188488153ab89864eaa9c0c1b703cd4bf62069380896305ec258450d82f61432937c4c925f944b6137912ca4cf16f493351f98b7623d2677c58b24dd339e17a867a8f2719fc3c94cdd80820114673804319ba47e467744af82f612ba3c6c2710f1909061f982412767357403793b1801e00449d7c21901220f2a9d6c5f909514eae08984b8a74f044c9d2c4b70c3a45428dac041008635da6aec07d00fe086401283ca919310ac13a809290b7109c69d4823a2de0ab21f0c835274e0f82391c135018e242a34cc43109ed0f864648041008a1c8c42d86270cde198c2dc803f1aba0f844a4842f0d32147c0c181990fee195c36481328e47232442d86270b72011401f8823274a1e5c39183e306c2242a411d3ab1192189c2dc8823221646d29d5c8c911614ea6022892b21ea24e29d3c7230c4e16e43cb48cf8c220b6a34cc8c91216233c24789611256213434c90fca74b17444aa53a38b1e18d29cec1991cd923260228043238616e43138d8c917b123c4648361117935b63cb872307c1216e31385b9008a010c42d85cf22a6239a47dd10b045d216e42d86270b7225546c6939e90b716e46b688fb0ba6216c4734d6d8b72010c01f81cd04621b6c313865691f716e4411885b9ada14943bb8763106d213606292c8906f072c47d4835906a4e7442688370ba64ea2426c84d275621442dc8045007e0f84390876b274521369d588510b72011401f885b106e10c442693a70e464e9242dc623008a010c2e987ff22ae216a9d3c7c30f464e742f3842f0cde198c9d353aba73a17449d4c2870ffd4e9e89c851508f2123c3198860a74b4e941f153a39ada216a9cec85b273a4e8c3ff53a586c220f29d1c5b9007e010c9cf93a18efa1b6c117539f808a010c8e1539d8b721744428885b1ada165c3ba87830bd54e6e2c681c90b9625729ccc26b03d14e5e010800d03b1325604a8c94a72b06b40f34d679ace43e29c9c61b0b05494e2f992530c654e4604c8070a71f1094080538d86c2499a7bfc5bb0b8a170c5ff4e158b8e292a701ce031c2a3dfa9c5c09f0136145a9c4c59b17914e1e61783611809212642485ea895f02ec25753858c3e0d449c1c535004d468e8d18676a7030d1c1ea83bca05f0c2c18482e322a10e3e2b6838e911306d44445001a05e07cc80044b1884612c4273496da70225940e5896ca703071c0e4897ea57f04f495f811c8bb305f418445d78bae02442ec537f8cf21f04376876f056a17ec2b249458a4625149374daf87b6103c1a28daf19aa1c648f887110e560d8c24484329b5f0f6c23f848306c636bc219537d88fe120c2428c2481b30d1420783db1a2a028435180d923e20e0a9bdc5c90a8123f69bd88fd090223c29bdc48708fa246a9bcc29f2231))))) (q (q (q (ReplayFast.packedGroup 6 0x31044e58a43132229124e5c1a925d6503c8aa85c105ce189c1db891927de2d9434093d91396096c0128091084a50643cb93bf1831503e0d492eb0b820b9c31383b712323074a07852d1742167ca1089cb004a00441a681d30ab150862e79438a81f30642c78b02a7b318ac2e7911ea5d717041738627076e4bac9ec53ef85124fa69ab82f526294f6660a804d076e096c5ea80910f2e1eb43b990ff0e8616c433c85f905de546488352eb8b82189c2e794ad184250e45d149198f5a1d0c3cb877309a236e448c80f90bf216dc9029209840654328c7c45509ae445c251514789ae19da4ecc1c12411242607c84a8835324240d48a6b228e27648c7862712de031c3ca87332979463e0d48909228e276453586272a46463a96ec6e30eca20da8c7c62713ba031c3ca873329052766535862714ca276463180c72949451e53586271496548c6144e5b8986055c0a993b30786352a118c6270f2a1e5c8b686d1055e396c11850f18da21c1c1884e5b809e4b724dfc0bf0306054a484c1a9137e242472d89cb06b23bd40d48a6b076e43c4a75836129d9396e26489bf03522424173914702264e9ca4283c3096e187416e951505de003c00b92eb1cb6054c05f88e527d1451e1db81a914d626fc48494270c4e548ca7550f1835229ac1db9427076e53ac0e68597228d24265358627149630a40e690f109864e9c48493aea1e30edca078c1a921313244848a4b05ce044c9d383c3290a12dc60882030c3a0b74a8a82ef001e48dc97587bf24461b5c17f90f116d926fe0d48a6b14ca547463141a9a84206a41af8627076e463c51e89bf14ca2764a508bf8a31f50840d4835f06de463c65c8ba927de189c3ca873306be4a949ec846ca31f189c6118a6513b2171ca464d6d838e52ba65cc5c7145d287e3ae8703062d272e1e784c3275e4e9a0d4d4210c4e0edca9b81a9137f26fc51e86270f2a45b4a9a87b30eb626c421889cb13c711ec26984f6937f28f45258bdb137e10c40288d6c835354dc0d494210caa13042e789e31c2a32e42e38a73295625bc0638a1f0312295c23d918e9973385424385c7293a25ba4f1d421035254dc26085cf1972534431386550f2a1ccca9782e31042278c06394beaa5f54dca1081a909825344313875d0f061ecc36387ad21fe1e5439985cf2a5e256c4e58b75031204dc027840914ae10bca9cc2890bdd54be063952f0ced534631387ad21fe534433b5537a842308c4ec862714ca171c3ca916d2a6b031c96f540f8f5a1d0ca0754218352310626193a7275e173ca6541a9988206a4a108e14aa67171c5395421876e171ca108a5e83530edc31387ad21fe1d0ca98940d035219daa98d527183532e631385cf160635842c78cb9090e50e46164c418c4e0edc6298a650b8e31029c2c655004e0a949c2552f89a6272aa96c4d3232d43a62ca90e8997316242c785550a5a2f2a620ccb9188154ae36f873caa531d1c39f9164947b17142e38a3caa4f134433b55258e7e1d1a65cc4550f66135c65c4a6b8b8e170c535511196fe297c62b8cc18512073466050e98c6a44443ce85fb21d1548e0e691e4a8cf1344a33542f81820614a175521a9622982a8fc2f5170154760e69504aa37135c2688c42aa3303e48b8551785ea4812a8ad15105ba09cc10c55138c220b72a88c1f32081361e3108d86aa1f03e4a86c2ef05bd208e14f80c1104604d2a85c0bf25bd54263108d60aa0f062443e55058c4e4792a81c2f522494fe69fc8218aa03189c3ae54ff88aa2902a7ed0f5182553ee0e694f985ea3302a5bc27f296d53de22a8c12a9eb43d455e48f59c1e23d2a79c1cb19814bc676892f10ecd53c6312875c8283050412b54efa28a3b42a13c62514be509c53254ed8c4a2fe4a138bf0a9d7189462b942718c54fe629893f8a9d30d84952511f8caa447aa73c03306f5539622892a4a9c70d848ea54e189ae30f2a6fc1c9222153762309118a86f0314a1b54db831250baa6cc2031aa5535e961846ca94b1e548b694a4a9ab134c33b54d3853e1a3aa68c4d3182136ee2ae855706ea36eaa67d44d183d533697182b0a9970b9c26094850786044c9d384b70c3218743d582dd0ab609cc1f883750432055497580171cb5532630d87aaa98f1c2c92654c5a7ce256aa61c47d175d4a9631292a4a9771894a5d87b2a983073496dd2db21f1529e32a82e70226529a975c05f25d552fe4ad8c4ca97b256c52b51438b96450aa5dc737109952e6961884ca96f060c18b54b5a27e19e2a59c48728fd52c60e694af853e0aaa9c6c3610b7e18943d9879527721c943b183e3044e4e329d3c4c305ce4e9a836c35920d94d569aa8656a95b1e5c3b988f4a9570b8c41054a988fa121c61e4a398b7a28e29d8c5c10b7e27aa9d7d3af27624ecc173811325d5529e25b86070ce947968f28656a94b073415854a3a946172c2e48a3ca94729ac2e68bfe947317042df8a38a75f008401193aea94301443d9872507c5527e243949d818e50daa4dc02b00d9526697182aea92f1d9c3b486e70e6e522c157549584fe0942a49d23712f1524623d8be8a85f0bd4a17548f84fe0952a46c0c70f66450c1568737291717f42355489813201b2a43c42f0a293a860e082aa9d133a2475081271bc5521622e8119096d520e4ad8c46a90310641e5547f8c4e35828c7c4d3231d) (ReplayFast.packedGroup 6 0x13242e785ef085e0ffc1b78ba28643001c190918b27aa4472968cc41099a189c51e8b34a317001c3138321223b28f46208d91899a2cd2676c30922e131ae21183ca9883044c2618c410971235626693aa800f0c8400393d52a82235456f8abf1b222b2a46ac00711aa2b241908abb15ce4f542288af32aa6447246ac321000e4f5463588d519da121caa08d6099db550455683b90f661d2ca7a48d5aa8223545634c6b958255046c88acc8d0f2b94559954108b31ecc3d6874b21fe1daca0740a3818a4b42003c321014652340038627038a2982003d48d0c4e1ecc392845908a21a1c635800719da0ee488e84ef07be118ca9e4ced8c4e52343ca916d1ada28fa003c4590d0e31ac2288627291a1e543d9874b02460b145fd894f000d31ae9e58c6a8d0f1164313948d0f661eb43b590ff0e960b9c3439527281e2fea343d4e50f661d6c6358c07285a134467644598c4e52343d9874b184a30c45ee83b929f9028e19080a3147a1164a59868691ff285c22b8b7c8d0f28f431381c51485116660a86271b2230ca081c48b286d028e19080a302061162295c52d0ab1116634394cb08b2189c3d9874b08a2441c020879502460b14003c29f223245fc295800688b3189ca6584588d0f532ca1e947e8a530f5c2f744598f2a45b46b68a3688af4a5c293918a86cf50a425240a386ce028cab484590772115a22cc627038a292a22bc62705ce24621b3d5690c4e28cc0e2c79522da35b2051d5690c4e048c29c82c511fe29146118bd507721ecc3ca87250e9645b414f82ad0556071400385f908ae11648958687044e1c3c1b383e2800f44743bc910702ce14a405180068207121ca5985b908a2189c14f90f90f3a1b7c398879105564dd42909432800f040c35e8006aad355a42e685bf149555a65ed85c11465559e88d9268aacb0ee4a065541a76255044fc555f955a2afca0fcac70772507aaadc15302ae02540375543889a4a921bcc00f004a0de2a86d4bd0f56155a955c4512555532ea6585bf0b8228daa65cbf90b9a2992a61c5310a5e54ca8acc2e7297a173c2aa855706da4564a994e158b7638529e7c4c90b9e01949e7525d8992173c008806506ea51ba258d25d03a60a9416d41a9896206a2a5ec61b0a62545210cc2e705ba0b7c2a482a50431512626485cf0c56195430f94bd054e45249488405008e546404393f981120c229c2c0cf2a8516a6142831086430b9c190811323d2272c26485cf09d2021404583c3084e10ac9c28d4106da0dbc1ba860f0c32187422e802722a22224a2085870b51272e04089caa70b1074957c3c307fd47a62e794cb2755233e023804d00ee02149574491889e4a92190d3f909220c822a4c049002654fa248c37505ce12442a49515021e033a2a4c2a7019d12461ba8cca8643557c9fc837506de0db49ec84c90b9e0b9ca8684910ae20c841998327119e1522190c5cf27f20db41ba82e70992543424885712abe4f64aad832105b6186c15281d30aad15c6a2082188a930b9c264950d0b9e4f64ab39533043201e4045944908921014482813b064e0b7a248c2e709925434aaf84e127f20dd41b7836d27b215242a8849106660c840a981592aca043402f91e907ee4e14308862f0ad615c416d842d298608629c2c549270a16a2248d3f90a920b9c264950d2abe0dbc1ba836d27b24f04aad83272aca16a49c2861105ba043c2485385aace54cc00a845f2709559e010845f2979559601c88892ac7546416d555b85ce13240a991cb1d25530e00b81bf042a024a9c2c62b297a4e148a48039007602242ee8586a783530c9e0848d26fa304aa61cba329862f12248d3f906de1244070955aaac3134c95e4219843254caaafc68527b15576024801d2a29556e7a590430566426aaacc0792ab94fe626485cf05ce4fe4a1086d328de5564032862f2ab652f400a80cf0582074c2ad861b2a2a04ec482555b8992173ca379559008e0194a5e9532a7f3173c36993d90992173c173946f008e019402f93f92aba556ca99555d8116512422483feaab71a1401082a501c2033c16d8321064e3a4a9fcd3f901120854a99555985ce186430e845f0ab6043c3d546d3804a004429786d2aaaf213c4259532aaa310c454d50f3899e43cc27b83b90eb21cfc569955108aa4592aaac5270b65554e2678ad4aaa32b742678ad2aa9f108c274554d89062a7aaa5c4d309a22b2a8c7c3b9231d551601d80790116551210cc0890431552624684851599551e173951502a6055c007819500dd551622383aeaa870b9ca7682dd02e6054aaa0c5cd157154fe16e82df00965462a9ec29f22fd54ee024804b05bd54de03b8081034a3e0aa99c2e72a32009ca97c10f2a29546615282a7004d5436024804702ad45fe313917ea9db054c0ab8095034953ae1448a72a8df51bc20354d1947a299492d8b84a9931eb43a19106a97f0d341e554bd8c56195415285310c3d52961dc8990a1e7133c87990f4a6d34da431954a18b76171c52f549d8b7654caa46d48d0b7e170451f548d94e6173460354838b3a193a51ec5bb147950e60ca833ca84f134c5b8541981f20b72a07c3b9222619e42d8820305de17e416f80f9220d2d769ab8b5ca79b1554a64855ca4b3496431a53bf817e4f32975c58f0bd130662c1857f08520e324e5c08d030245c20d4c1a9076e)) (q (ReplayFast.packedGroup 6 0x6a663b918b04321a049ec8b5b03523a8451e86270f5a1cec47f8571183523fe313875d0eae278c14f88fe93c730e421889e2a21f1d1c39993749d4331dc0d4862705ce16fc3d6865721fe1d0c3b586e7221e503c750510faaca3d96a6a8d6d149d3a866b68a4298ef462c10c8c77035123fe26884510c4e0b9c88c92050f5a14841778743255603e4a8988fe98ef1a049ec8a3d0c4e1eb487f8c7729aa2f7a63bc6270da52e1687f952696b70c8410c868127b206a49688b5a8f171d6c3c54b5b8d024f642d18589147a189c3ae87bf16b6189c3ae878316bb10c42f44b5baa4e2e4a514c11309860b9c88747f1805a055a2b8cc1109631154267916484330c8417382190962130c0898c41297a13344e584f51432115c30e82a70976108c1e58011069a2e14aad44b1843206a42b884b10c4e28f43ae87bf0f061fc49ab8a1716b610c414385ee91ef290c9f78b648fe3189c51e86d38eba1efca93457191ee06a42b88627147a1eb43b5875d0f7e0b9ca9386d30a4e19e42d982ef04060b7c07c87f0937f220c2aa46d3a6ae2df22b8c8f704320b9c2e7925d1452012408689bf06de1b4c2aa85710c36530c9fc82da937f497451485bb009224a41b6810f021a173c5ae861b137e155a5aec5cf24ba15c417382db061202246dd89bf83825412494d25d0992173caac94c30aa91fc631387b30e961d743df8929137e0a7c9ab8b7d0fe22dc24dfca4316ca0bd494b492992324aac26883b919ce2d6247bc219035223dc19048ff8c4e1e5439986570dce0b9c22884d111fe198c337864908f2119c4df88e291ff54342ab829d1d4112c6190862d25f214b417385cf09924974a108a190aae1554467810d06da54cc25881ad18ee15fa47bc62711ee28f43ae86570f661c0c3c187bf0dce1d2ca9882e71252549c07c8b7f14be52f41448b5c91ef173c92e8a2901f23d9402488ff11ed3d96a5c8e149453173c1739432925328f49558bf116fe297c218953891ff0dbc2aa94c3125213d247bc75d0f661efc3a5943d2a61215e22b861d0c87553c25d4219864208642d185890352189c51e875d0f0617a42188b491296288a10cc3210b460b9c2e784c9119e086408991e9297a272c9778643194e156c1b6951908ad190e2648065279e1e640aa4457a2a2215c16e42198c8616ec10c86270f661d2c22b4219a4ba0c849ec86390992168c2e788cf05ce52f4653855b06da086447b861d2a323d94a2448f789920b9c9c2951488af06a422b925d064213242d185cf119e190c2ce858905ce03e447f92ab0c360a940e9855b06da546427a84d31229115e92e83210992168c2e788cf0c8616742c481a905ce385422b861b054a074c2ad836d2a3213d426888f691ff16ec31384570f661d2c47f92ab145123fe31387ad0ed61ecc3a5875d0f064aac4a588fe88af189c3ae878308ae284c14585ea88af1eb43b5875d0f06115c4a58b6a8c870c842d18643147a189c3ae94b2a9eb003c9c2c021270952cea68943785ea2d5a321c3210b46189c32191e9099a32e459a464383520c842ce93d90c8650dc2e785a30c4e0b9c92e94b301f252f4653855b06da086417794d119721d72a68c7bf0cf1532e010802508bd52ce31394b32973528495584d1222d52ce3d9874b287b4aac5de54378bae0a4c5b68a4b0512421aa16c3730ab150a606294b8838b189c0e2510f8c3a1174a8a800f27092e168e2855883530b9c19081a90d024f64a1494cb0c4e1d743df910f0c4e1eb43b587b30e961d743df93cb170950a6a658627038a29928acc7530f012d7614f94af062e0ab40e08183017e155c337815283534564a65862703521d743d987ad0f7e1d2c3b58b5d221f44e46204b5d85ce532c5ae940f28592e165ea940f1829252e14285ea83534564a6581a90c4e0c845c2875d0cae1e543df86db0e6650a44a58c4117f31334673494b94ca2e141448c2317f2532c17394bd0c4e314c22894370406443c11781c1009e155c2ac866f06be252c0ab54378c4e0b7c17794d0a853168c5e151598c4e06a48ac85bb0eba1efca14913923d150ce9e68a1906da021c0448309043150a692e81a90c4e456417385cf0b761d743df94bd194e156c1b6821905de19e28acca65128e2e141448a190b8e16243c34a198992173c17393cd06de0dd44679158914b0a1c1458a1886cf0a1498b41a9864203e408981a90d024f64a658367114a4f2e14f80c522fd229631387b30e964f2a1b3c62706cd06a608980f90c4e06a4a6587b30e9622949e586270cae1b9c3ae86eb28522de414f82f5295e45740f69124a853189c3d9874b0eba1efc228910716b94f2e60a8bd5220e115460548a58c4e532c1b3c7b30e96308c629845106cd06a6089832127b206a4a1485bb27962292a16d35716f12296313811305ce173c2dd875d0f7e49740249357114a530c33c855705de12c29e5c6270f661d2c3ca87330eba1e0c07c93cb08a235441db942ca23b13241738457051244742968943298550b626485cf0b1217a421783ff06be031423554298992044c92e80f90092189c6298a65128e2e1422894c30512171c3ae86570f661e0c36d874b09520edc88ec5c70b9e17bc2f5842f0b1210142ab804f038208ca0d4c627148a2d9c0d48e1505124a9c88e53cb94b62de4144859d0c860a4c2eb9086a23b) (q (ReplayFast.packedGroup 6 0xb9c51486811e6a35042ea861d22ce557416e91512a2a0bbc17f82fd0406005c04983c3275613345af46d3853e514a2b8c75d0f7e19ec88c82ef2979158e2b186810c52001c17386d3170e238c3138a3918ae311c7b285709473001c2b186d3170e238c3148681241a16e488f8a3891c7519c72d8ad88da7158c003950d29fa1a0431486d311c63d962dc911f2945238e369862305ce1e548b687331eca15c40518c108ae31d743df84d10cf60bbc3d687430e7a1a0492a94b901f2012c8b88269067a060c2b8847b11c53d96a588a5e8da7188c2de875d0f7e1e54369916d1ec9543e14f8778aa1b001ca7e954b0c4629ac59a54fd8ac6001c17381131a82187416e91512a2a005c17f82ef0c521a042618f350b72044c31185d522ce488c1e193ab29eb133490254ed81f2054a49dc5971275530e14f94c2a9b3072c86254c7839243128c5d1670529396e567845523152e1e2b18d410c1e187422e82e70226545400b800f05ba0bf417f82ef22a2130c34087f9170e033c0c1864d1cb611e49d584cd124b249433d54c3a55219da862c5970cee480c73f4b8785ce0b74a8a831f00421fe25afd43d237a19f22b1ca29000e158c86292b316be530ca338b872a2e189ca528aea970f4acc5c38ab4a987519c56c8b878c4e545a5afcb8716be52945bd54bd853a0b729c6c3b9271952e692a950f246d43160038a290ac6431495994b38c461d74a13c7bf26ad431695990c4a7f310c49134563800e29ac2b1509589a2189459a46d38c461b4a5adc3b70512188c32b86db0466013c3cb876524ce0d7c9fc8b5a9e7b03a479e45638ac628a484a80f9284e001ca3394b3241a2b3aa59d11724a9509e003946715b2189c59a45639452431431194270ac6545aa13c6230da6188c264875d0f7e339c31187970da21d9414484d32a9630e40e6823324ce3e5c5ad92f9809e0d7c1db93f8a18b188c8628b34a41b189ca338b348ac713442b1518399ce460ca5750eb839a08c284ac00714d6425497c84c92a6e52cc05f829d22fd43162689426a12b0b9c97c9537054e1324a5c8a2925f2552c26482e72a6e52cc153861109c24834a5e954d212a4314676827b21d552f626480cf002201941b8946f0cc648d2906ca2925f20a9c1739537241a52f484ac4e1011a01ec04782970bba2a1c4f4954b05124252a5ed54b09c233b4a5e82bb213952f613d82bb217952e6177917100fa02340d287f8a9670b9c0a994b329d948361739537099248343fc94b3811a05cc8b85449a7c250f297cc4c925f150f629285b2a5c7072c97152958caa4a54a8a53af876e4f1a514ca2902260b9c6a0861d22a24ebc4e58456a75f130c08993af09713506261811305ce3bd425d89cb2a9d29ae2dd8a6a945328a408982e71a823bd41e189cb09d150ce1f98154a83f1d8c41b52e3a95e4b8c73f540f853e4cf60e6933d1cfd001600285f2a1eb0a2487b90f506214fe621784009f5746347d582aca79b1b7c35a53b18a4e4e160f08564a41b13243fc94ed034a4834067814300fe00441b8929108014be617394f52a2910f6a928476886b10d421e4f5b9aa23d6c2d852d1839a20121efc3b907bd4b0e5179523155145e61dc836126ea45e439a80f90ee653648a8512f83960a7c897449186c21242959ca3929454a5e22a9296a3d31954a8a9151004247a294bc4cf2a524952929c357072947a6012845f03752866a23854690af0d84978473b801e008439d484b818a4b0a3fcc1531a160552190c2790d4d06a622787f8800f212c003811303520c8441d88571432168c54e511d89062e7a620c47f175d212e31280070352212c4fc85c7188236448f4484b800e044c0d4832118824f648f48681099a13d450c85890b46212a620c00710af0b9c08984c31882272c42b8c410642130c32a82e710421a0408989cb09d20214048807f084645c449684bb063e183c325864d0b46124a87ac6970e0d43ce2cd828b24a5332e05b80e08eab1d5427b4687aa4a43d210cc0e709f1001e0d4800715ca08640d4911d000e06a456e81a915722b1c2188ad3091243ca003c1a9000e2b5c10c81a9223a001c0d48abf156210c4aa584891649001e10c81a919961a1c92e80070b9e0dbc2d185550a6214bcaab4687999606a41738ac10c4a1a1a8c5c67724764592665c2190352332c88ec36f24ba173c00382e70b464f342aa80492986552c27a4ea1a98e195a665c1a92abe18949d886d298ef108c12d42198432001a494c2870bd5246620c825a91ff166c1439252843306a447f82190b1206a454e8aa9109718944f48a870b821166953894a843306a448c8219099249742e788cf12520db422c8ae515222b044f9884b15ae16ec3128a192a321eb43ae865701f21d0c3b587830db635441db911c88b306a454e8219035211645504b5b85124aca22cc625035220cc4f48aa91432170426880f92acd086610c81a908b22aca544c7430949116610c81a9155a08640d48ab10c4a086448c81a92a822a242689516843306a417383d32a8208645728ac115ae189422c42199542507c1e9954104322aa248cc1a911ff1a049ec8aa315362a84a528aa884330ee4312891883530b9c8c582190d024f640d481130986310447f95152a8e278e0078cca91ff130c08982e70c3a0a9c25d84230796004439dc0cf2ab5) (ReplayFast.packedGroup 6 0x28e60038c3916b60664263906f14712dce003819905ce131c3fc4a3994d60b9c5b9862d1a82289c51c8bb296e72dcc24d862905ce47a407c8f5a972b135c5ca4f5ba4764f2c54f4b7385ce4b4424d862905ce47a407c8b729b17135c22a8b9496e748ec5cf4b5b987229ac5ad82e70c46001c6c58b730c4608c45da4d8b846230425adca6b16b630e25b9c451093619fc26382e708764fd483784cd02ea115c27580f90276108c25284011b161d1a5adc49b000e19fc17384c716b618b42eb8d4116e62854513848f27ea41bc17a8175219251e42754b738cfe188c51c8bb316e64fd417a94f4943f060c50f4b5ba47a1144292849b0c52001c26382e723d203e408692f11eb648ec5a68a2716b64d0c29e94e4a5e319fc263848f08764fd4837864909d604ec2c4842326f24bc29dac67f091e4e0e2d08648a47b0b9c91e92d18c5a35045208a39181d350626b923b0cee03e43df8d4122a148f624d80070cfe18a417391e901f248ec52093430b1219242478b9ea477135c22a923d0ced30e6535923b24aa30e2837c67f091e41ba61cd2d11872306ca5d8adca5a3149431182e728ea290c527844f13e2543c3bb87c1296a50f292ac2e702260b7417e82ff241948ee535920729662dfca3a8a16a41b0b9caae8007022654548b4801701260f0c26e93aaa40f2e1c00384c705ce044c22b81910ff144e629290958c464252514c62314525482875cc3129d2301a248cc3b09222fca6b0c2e7000e131c32a85d528a1299622894fe94bf1144a7b4a398b164d0a17dc43f086e024a118c4d714bd001e51c82fb000e08c42b18c652952307a51cc2fb000e08c46318a630b82158c632947f15c108c600382fb046228e45359508947352a4a2645718c424ed217dc57105f6299457242fb85f608c42b8859913e515c62b882311ac2121c563920d2a3a292a2b8c571046216f451c829d227243aca3f51398b7a43a631192d08ae308c490385708a6714cc9c14e8385122d7c33b4a5f88aa1ecca38874b05de50642524a3994be28e47418a6594ca07342e590e904613e960e6879522da1d8c92a4e8394be0bee11885bd05f5297e51c8ae5147227cc2cc8a390ac62b9a52bd23b08ed28e617382311472297c6b084811f4a134452b86230b963a0a7d2c2311ac2297c51c82e709a243ac2de86231d07073490287950f660bbc8b6874b05ba0aac07c85fd0949358652f8231000e29aca3f4d4184061dd4a1e45998a4a16f42cc4a5f8462481c118862314be27e42e58d6094bf16f48b38230947308c451c8d4122723a0ca608a5e9d0744e42b84d41aa9644e49b94a398462188c17381131a820b748a8844d1f4a3a0c240848721d630440e6852514713a0e1778e832772295c880d101246d4ee60038a6b05f7149417d4e8384063a0a7d2c113000e29ac1018fa4a40f12042448abc9f4b0bbc2618fa4a27312042438c08a1d712042438a409d0707342e584c30226188c17390eb0f2a17ec3b18e828a1314243cd4fa58c461d743cb92070f7e1dcc26693e51f4a354a84ac1cd147116662cc94de8ae318842de8d608463158c003823118ca29b46158c710b8218942b8861d0eba1efc84a91391de915c61188563000e3194615862518e229b42e0875d0f7e15c484ad09518b115c6173811305ba0bbc91b8c488463158c9d2823114ce547457342318ac64e94a298623046227ec53985250ae218746a08a61087b1144a87843c8ae3158c173857114c2114426893b901f24aaca878746a7730b74177829f0ef34aa433d45718ac60b9c0898d4114b2113426985708463514c118829d0c3a158c9d2862325a2158c3118af30a4a350456f84510ef210f63e095268463514c2b193a50c460b9c118843d18be13443ae87ad0f7e1d0c95580f905ba0bbc33d443d8a4a158c9d28623087a073432b87970dce1d9414f94dd055d10f62b193a505ce2b7c9dc80f908794ee6268852522a2235610191bc84634e9431182e702260b7417788d515e6073411848d585ce044c8a8820305ba0bbc9d286230eba4ee43df83b711aa19eaa5cc62308a2528e2929118a8eb165c9a153a58b9616f453942318986044c14f82e70462481410184cd274946f633b91bd0b65514e2b19453159151860e6862329620a7c8c186dd0d1e13342268ef4a8a729340e6920d2a094de61af8400a687172c311875d0f5a51d43c1876b0bd6088ca1e52f9a8c250f2358c25d0d6110f656a8adf0912113c21e52dd889e14942de862326f149569338463056148362e585bd1495459e3118d60a237188c88d443d81b6133c21e4e7fa58211aa5cac0db087920161b08b94887b10f42524563900a158c0038c1f100a158c0038a6318c61704312879522da35b457048e3855a54ac23b48058ac6238c5728a65039a172c14f86231009396e2de862316b63e5a528c5bd0b2e0a2c4248e7e94730a7c9a148e391c61494311856314a2396c51c89f29cb7158c2928e5b159a0a7c0e68f65a5ba0aaa72dc56311c616f452884d71cb607348624e5b8ac6238c52881c91cb5294629285bd15ae30cc14f86232232113c60a4a399472294272dc5bd159a135c8624c9d8e624b225c3c2e7004254ba5afc5250b7a1efc3e187610dae1dd434b9267046616c497c85ee9473115426b94c294530a7c64e48e38986044c2de8629000e)))) (q (q (ReplayFast.packedGroup 6 0x3bd21f9c231000e131c173865507e6481c30e8609171a0f461f58674846317fc29282e704622dcc14f83d08463188c56a8adf14720a7411844a5800e131c1738113094a115c30e8ef50a0a28a2252c00705ce272c0c8851687e711e400384c705ce14542668a8907e613ac66480850122297c67680f909490fce00384c705ce195408984570c3a0a743048b8d172a19d41f98157017e45fa117c73b02c629ac46a8a4b0c4608bc51748d58a4a188c47b88d51ac227b452094771485235629280070cfe131c1738a6520de4fd43088191099a13ac048830911aa0b6a47bc0070cfe11e490386110c9229942c48d611c811cee53581630c461cec47b8d41045f001c33f82e7098e18a45358a6527ea1844266822f240e03e450995671cb5284e569823115b923de003867f08f2131c47b8a13053a18443248589267a437a509c73b11ee0b9c90386231f4a2a841188a9e91ef001c33f82e7098e299483793f50c220644266920709d6024418482db040614948de473b800e19fc23c84c7142623dc14e86110c92162499e873a91ef3a0c509920711ee425454e4e839426001c33f82e7098e18a421d8a6520de4fd43088183032208bc903813b09d60244211830908020b6c1af82031d060734933875f0ed650f2741cc7b1515390697189ec9ac311fc5134d4188fe2ed2664cc1d08fe30ea660c4550772135c1de952509452e3608984ba8bff2e3417a85fe94e701f403d83088bff29cc5798cc1171908be00384c705ce195422b89cb032208ba1aec35d2a31140e29285b0894b446c25243bd89ae0ef2248c11324aa124224ec4cd1cd9058e0b18a6b22cd0c4617a8310877b1154890422f8bfe05520b1c22f077a4e94304829d0c46001c26382e70caa058c2ea86750d06332424e8d410a061144a7283612946301a6a0cabb15e627ec9c68ade9993001c341861d098e0b9c0898ef50976137c26e8505009a0f2c0aa8ced002201f4037449da74a188c6188c1d0a4a4464311875d1f2e1efc24e86768bff131c33a83fb1cd9140e5c08a612a3e33020b1d3a50c120a7430e8007098e0b9c32a816303321a0c33a8503199235842ff94bb189917fe00386830332188c26382e70a4a350452f868f0bfe1cbc3a58467017e4ddc0a983fb01f24aec9ce4d6185ce044ca1984ba9993001c0cc84c7182630c45148c1d14be135c7414a29854e0b9c08987f88a071a0c3118ac915e62b54292844f0bfe1d04555843b273a13348904163a74a0a745ca8b7302c60f442928a73189a317c5c684d706cd0f463118a2914be44620b1c2a70c12187400384c705ce048c32a82c502263bd425d84df009a0f1406f8ced0112546415f87f900ca141427f85031c8249fc8588f4b1f46429c66483d102c52dce5268c3116de2dcc2929460972b188c54c8ac915e62b54292844f21d528a661d844f14512dce6098a4d1862307422a91389473188c56f8af314be528a1dec3bd1ac11cee545873b13d90ef6003867f05ce131c15383bd147206645b9906f01f20b5408991cb067607547ad8b9517793d6e6088a4b158e165c0e680db1e3e191c7904a39877a001c17384c70caa51442dc861114ca28e272dcb7f05ea4442509cb6d14962b1c14494fa877b001c17384c70caa51442dc82a7053a0ef40cc8b7320de03e40898a131cb6072c2928f649cb73d6c5504a13942643a45218a4109ae5362509cabd13da2afc26b94c6877b001c17384c70caa51442dc829d1426396ca5c83bc94cb19fc2479234877b43c41de8a64a1e30ef455050df8e762a1a532d2dd1759284e292800705ce131c32a94510b72184414e862321be23dc87890f514ca284ca8787c126ad43d6311852511ee43c433f940f0b1219242479094a1e32af4545845521d74aa49ab50958a4a2e7c22a9094a1bf001c72dc67f05ce131c32a94510c2218740898ef509760fcc0aa84ff24692e1e3b094229473188c961473b85120bd498b90f5099a521a248c007098e0b9c39d9514845f08bc9598d6105ce28e45c3849114be188c72d917921d5396e1188be8970f0b9c0899515000e131c39d4a398c460b9c6098a390462307251ccc3105ce044c16e915105de080ca24422f947208ba544c2e7021a272a117c22f24aa4e9431182e7151231341188c5e951308bc003868303324e945c38623098e0b9c72d8a5f21be2edc21d939d099a1fe407c8a890f59437e9d2862305ce08c2741c5250c46530c5644e5ba4aa3506a3a8a6096bf295c33b422fa74a188c1738b5f189a2e341188c5f29d629cc9d28007098e0b9c08982dd2a2a45441778215040648340c88155009e43c41174b5fa74a001c26382e71d06437c5af8a5f1a82296472d8b7696bf4e9400384c705ce2e04530828915be07345af867905de0b6c10191ed2879396e72d92a50a7a4d0a86fc00705ce044c16e915105de080c139920d09be4eac1db93e11aa53a0e9d28007098e304c5268b6f0512437c60e84d703923a0a86fc007098e0b9c08982dd22a2080c139920d09be06449d58155076e013c9d08d52a1934c4c33c4c7b85ea31ec9ab43bd8cfe131c9fa906f02ea13ac213842b0846102c21d848f07a613b486f90e521ae0d2421983bd187332ec3944b5b8c5a4ed251cc007098e2e1c61c8b5b033241bc5b980f9147243245cac451172a2ed2864cd8b1821) (q (ReplayFast.packedGroup 6 0xdc2468ee489e3022c04384e9038613c42b890f90f3643fc29f84d3107648da3decf6b01d23bea2b8c8fd09e3070c278853f09a611ec27a890e8a7f13c40e1848911e113c67e1808b010e13a401b84f1108223c40628e71223a021c03c8039034a031418f92d91dd913c60e1803b006e134c7b580e91ce510de2e287bc87df044c30e82dc857f168c0ec82991f45069e2b884f5122a183c97781a7098612dc07c8ef503860afc27883ef0c6214fc21b922f0dea1c0c88841a78ae2022404383ef061213d415f81c309e2069c99c87cd090643c474a4571857e23f415f93a1125d0afe15f857109ea253442f457187de0afc29f8089010e00ec01c8571125e18b4184892305ea3c4c84d90c1209618fc2b090c69e270fbc0438079002a002432091728ae315c415f8947038515c61f782bf0a7e070c0438079006e06940c580db1e1a1904789453f838622cc27a84d311390afe1f782bf105a070c306889d25b6070487c879d0e624b6c44b895306be15c42dc853f0ab622a215fc1c321f21e9c385863107de021c03c80390316069418b82bf03e63eea878c2f5113935069918f4c9993044c284c2e705b90fbe1f788fd0a1120ee01c803720b20acc7b545098a124dcc1f742cd85420b32284c50903860fbc41d8d4119920a8424687bb25cd350641d8915099a14241f7860f1dea1f9c14f936f11fa4b9a41dc4d303851eee06288f08a13070c42084d307de120431885090386210426980390116021c274849520b11426284844f107514263dd82b30a1243e21f7c1c307de217c4208cd789a613d21f7c3ef129b24bc9d0890f006e005400480cf092a036c0628e7087df183c0e18003010e01e400c80150012005c27a92ef1a8218f43208915129a033c4829321033e130c66b8821228a0fbc878514580760ebc1f59544929b25340e149158386134c26889149a8318b401c80150012134c478931f019e12240628ec8929b134c460494789a624ba4a1d14526f52506730891b806e07dc73a48c5a71a070410182508387070c04580890bb91666296803b007235020e1c8c5038625342cc89430b2213d4462803b006e246c4a085a31ee64d3486d491b918a16644a19327265e2512358c5230b861efc3e087c30ec21dbc34b941a8b3300ec01c85a10b01070e2cd81c31f021e8c3b893271286159429389468387231401d80390b02167c4a0891b128e166c31a879b21fe1e743ba87610b86149433c86770b324c9492c85b325aa05b426c81c30d614e8647e890f08f625329cec4c527e91476034851ca0df131483745038b7a140a5c6c4c317194e362de943ca6f31a0c9ce53438ba64f72768c5bd1da1272e26189caa4cf174493353358c4e517a6c7c2eb1b1d100e0f793348803100c3378400851f0a3c146809290972134150884a819700c48ad80caa5ff456c7b252f1818e48e293ec26f24f9301e2dd85c5180d3b9677280e91e954b9612c8257051a087a96ec4d10cf54b4602e93fca587011c0268406a577012402684ba817b183c30880bc8a930b9c040808306121522954c70b10f9346617581991a3149fe6d8817302f20552933c531039e155a92ad441043d48f603e93faa46b05bc182520d82b20554905c0ad2389481e0f79038a3df009c087953ea3db134c598510fa21e50328f4c48d17a908b6102822c9e873d0c2d9506b854247a2832c049009645427fbc66702b118de83286371fed2c360268b0c9c7b060416e4e339c6641ac71e8227200538ce8f68223045238ca8f6ce1d044a3fea8f4c2f3059946f668284b8939704444e5518184d2086a8bcc4e90971459e1779102a29306bc10e513d840a44326a4c0211a912c361a68026960f2c342438b06a27332bc13d920aa23b447474e80eb1ce144860f08c20a23b03a40778f12a09b41344fd46958d2a0aaa1aec61d0c360d7288dc62727a9446613b81e48217042c0a98171017944461798312a1eb130c22e811121e231ac25d50f18986335c25b83cb02224522834d0691dd921fe17a887ea1d7173411950e9838e46027d1cfa325fe3f9a86fc1c7040126960e389a4a14f2dbc1798b22a11702dc30f504d950a08145794c8d805a32327d1c1f91f453f8684581f3209921fe17c8b0490eb50447f0486f85e619ec92582ce886f21bc43f847b10e90f0621b83c0a14b42140f99046a12b01a49744d898c4e3622834c0e91ea93f8660584d718293e96244911c9f474bfc8154f658062033a7adc2f915ed3a0e37687c09cb7131ca284e41815e02c430f4d618576192a6a0c59d0c5a160a676c1ff03ee40aa28ec4c90a39335e26184b4999321fc2698874972b41a431a4b9383c245725b9c28b262d299632390a494730bcc33c4a298b8a195a509c05d02a9272e22e84b68b0b16143c148f78b8a47ba46ac5c51ff11e1e0c083088e7710c45c944a585161e1a248c28b153110fe17e8cd687830f045b7443789161292117c45b0795058e0b1822f000e131c23c868303321464544851f086e10fc17384eb022612440aa860900ca0fec7f044e5884e0eca1f9c48b07e512962428b62878311fc5bb4231880a34d41e0913c845f08bc0b18a6b0462122c2428a408463122c118852507e712146084231890a2af40e692e4845f29ac0b1822f08f2001c173865504620fcc3318661094a139490385ff8c3a) (ReplayFast.packedGroup 6 0xa5ca1980d105c2186c40d93f681a3020403b80470036002c02488010ac6068c06887cb101e031c744429781f61d4404080770b12069402380490016006c067814f0442020c040801300ee007c14b8301061254fa180c221010a020400f801b0016007433886670f6234ec06880df259a20940ed8eb1060222de11382251d4d1fce4f587f28ea303ec042801f0ea20e345ad83949123188c7cb48138ba6448a3a8c7510102006c2c4893101be204c45b893f11b60bbca2682f91121236e1a488630c4e51c245bc0850106007425f92bb0bba183c30c877f0afd204e0428083010222dc2ee830905ea036c7ab475181f6021400f83948827184430d857c869316ec4b142cb8b8e496a162c2e905c60b2a07dc2c501f50c060258e8f01d6398a168d2d71cf504a67038f7502523a2a162c2d1058a0aea168c0130102021403b808310160b142c4808300ee081a162c589058a1f642f682d0858b004c040808500ee020c2c4880b0016012c00e8049289a40bc30885e1063a03f40e9820983ee07fc0fe8fe481fb011c005804b003a093c46d81d881f702140418081002601dc02580490b1203ec10488e901fa224400382e1101620e440940fd92c607f42dd885310c503ee0fb81fd01f6224407e8209810a020c040801300ee162440582bd040f0a6448a40fd90c65134177829f18e903ee4b181fd03ee020c00e877f058a1ff40418081007a012474280fd0ea2104c1a48e1f040e08243ec8301116e0bc407d8f8c9c3f011c00d804b00923e2470f8fe302522bec75c4751809a011c00d80491fda389c7c8812915f63b1207ec047003601247128f8f1fd604a457d8ec281f703ec07e87509d0b013401e804b009240fc7c5903d205203ec07e84130692081c1048750919f173c467836f258538260948e089bff37fc74248db808e012c2e888da9d5f07048f248db85ca095241cc61127251f7e005801b0192020406f80470092236c3ef883901b64b4a3f9c0470092053c0268eaf1dde14f43f98dd893d7011c93089ea9d63011c0258dcd1b92088c6e749eb809a011c200804b1d623b4c6ed89eb1de1481617c9204a8a7021404084e8a89b012c0249440a893012c02482e505bd510617182dea87b165c4ac5433810a020c2ee4dbb8b9e36eaa12c5cf0aa9508e2df875ca5c716f497153ff84ae09649ff8c90a8371024202835f076e249aa0cc2e52832084cab15419804e0464a9f4b378caa194c59b541184ae503e04b806ca7fb16eca8450c985e6432488853fb95920d8455d52a3a54652ba9facaed039227ea9f2cae1039227ca531c1cb038e298a9f0c5fb05554f7e31586290b554ed60cc85188e1f47042a0468d8d1a1c3a1fbc3b107664ed41fb8d36a7bb170c2e28be2a7ab16f4a7753b9938203144c253b581320eca86fd0471e9e0acc84f46cf8d9e437a9d5c7530db93a5674a91f8918b09fc46250cb84e2161a532ca6521954e869ac8586a6df084c170535984ee1a9a93ec5d10aad40d6215927c9c7b05ec71e4ff39fe607cc0f790049fe73fcc0fc9034831b13cc0c6534d8cde19c40aa5339804a007400b800f05ce558a52bca570cf54cbe227923709a611ec52b53278cde19cc12a5323805647aa504ca0903962792990c42b24494c562e7855ca627162c8af4df9825604946fc4b0185f22c024f5c22707b227aa984c275043d4bbe2dd93df0ee616c433c85f50d393a7620d83929d334c4c43e4e859d0a375a743d2ef1b95049e6ee8e87024e3a72742ce99024e3a12977ce7d024e3a3240fc59b103d4b9e0e381c915d9207e2cb859118dd1fce3f9881f044e382a405c80b012538a60f98e28a5b303d40758f4a89eb03d427a52d5a282349a900c2eb02a9085e0dd8216a337099c38651738b8e170c515517180f6023c222516782fe48528a2c043008237ea84cd03d0566426238ac7150d510d761ae82daa20319fc28f50f18a5a16742ab4271836a09c43bf4cfd90aa07a405b8cfca1c718b4863c1e9011a4852210c42106a60e52818c67905164c524ccc4d30316061c4cc4a3b84f207a251bc0c5206128d617184b70976108c1a6843f2a7d27ae4f5859b147d27ae51a8a3b146e28ccab089ea9477288c2c4891b0c5a164451d50c18cc64d92852c4812201426e061846ca097113c23e935908cd3eae30c84b709760d6c6354f7b970e4c92789c2f916753a561ea85e899db1dc43e14cd78c422c0a462c5250eca1dcc4628542929b459c19e827f24b1251ea1285b0924700cc58643ed87da480248dc67f091e192248acced214902ce01b953f0166009a487cf7b0cf523f617382dd0c120b7c025911f0ba645c242fc211000d05260a5814890ab466c0f3483b872a00940f347bb88320fb4036801107950c6e193831b0ce915c607780eb1cc913d60758f1e89e348e4960895a8387033c88e41a789e2069c3188494834f3f0c2b888410f7615c44978841034e070c01c88c110be13d475e90e30bc113d62b884f1125e13d448a883b0c8e215242fc29f113a43c47d5485590820a7c001808700f20aec42a9321033e130c41085b922fd21560759308907715c449784f1007200dc7308e670c8e246a2b8c1c319ae036c045808709d2070c01b894705823d3229fcf7b246d13c60d381c3006e3f0c278853f0ae2120c7724571925e193434088548a7f))) (q (ReplayFast.packedGroup 6 0x42521cdc41102da1c32131c0cd1d250416175833c80ab0f5c24f81050d7a1a9402a420f8cca3fda0d5c3f12535057e0d58dcf02be339c4b18dc2835707e40f981ab1b9206b46e541ab82be01f40f98c7482bf057c67289eb11b6057e0d58dd11b9e057c01d85071bc609bc03a80930fb20c74a2641ab9b9e057c2148de282bf27f40d5815e83bb174c781415f83ba375c4a885071bb6083c6ec82631b9a012c64889871b9615ec01b8dc302be029c133891282bf057c0b48c9684c7375c4a88ddb041e3764480880b1b96098c20580a70736370a405c1dd0a0e00e4135880a920301d46f1420f83ba3404283804d130e372c107829904da374c15989008af7141c9878c908817374418e8968841f34042838dd1065e24fc6e341dd9bae02440ee8299081625444fe820f1b96378c21584250af6377c6ec91f1008a4a14489c9131ba506ae0d58de28af706ac212857b1bb5083e10786730cde31f61388b2d04ad0776048829518fa09146e481ef1b9607745024c7d81220a6463f8c7d0662374264bcc971ba525464a8855f273127f60fb81fd13fa372a64bc3231b8d2bfe1348afe9603103c64b41ab9baa2c046e78de119ca01f40d54dd59602373c6f0841f0a0e339413c856f1e6d0e3e1a5838e9603378420f8c7f18fa027c1378b01088a37546e8809f19e60cc42e9829496030ea46ee8dd1225a2c026eac445098a11223dcc09f0f71236e12f88da9a0334046e5802113d61dfa680cce71a02370a2bdd1c71bb102e605c80bb0af534066e882b31ba6141c6ea81f31a02373a6eac26d26c1371694883cb098212da673c507242915ee2bb857b0c3d32fe1cf8cc2960303d46e3491f8ada10823dcc26f2451141e6738dcb123e141c6eb8de30ada374458083a10f7125460f08dca923f07dc6f045078a0e376c6738dcb02b6103c4a88dc302fa05dc0bf8dd31b8a377c133804123ea47c448f8cbf08de37740f0838503ee0d146f083a71ba932fe6738dcb12a2370c0be8dd304ce056c0bb8dc50082141c6ed840f23ea47c46f28cbf1bd6378a65fc38503de07dc1a28dc91ba2378465f8dd49bd7023c0469212923f339c6e589511b8605f46e9826702b605dc6e280410a0e376c20791f523e2023c046891e9bcb141c6ed89511b8605c46e3817f1bbe13cc6ee851708de2eba48fc3870abe247a4a8c95119ce372c0b9896899cb07cc6e5450799ce372c6f28de118fe31f45808de31ba24d841d49171011e01ec224808d268233942e985069bcb339c0fb8dca843f06ec10f4ce7811a1dfc0d68de31b9207f493c8de098eb1dfc6e54b019bba491407a81711b8d2bfe11a829493fb2cb46e441e38136078a1dfc40d068e0efa4f5c2791bc525a61598dd292cb02d48454963813625460758dc6927f03ac4804931808609948fa491f8bbe378a0eecde3036a06b41278dc903ba07f46f04913863a3742480c0df1b85236e0fc8dc88737056c90a438f87360e3a45fc48b299d228617a82f915fd226e17a8b00911b0bd417c89fc91033f440768f0c90f303b407980f51cb921ce4398227044637aa439cde5044a3c6a433cb6f133a031c54c485d90ba25a4062896490bb030406189ec909f49847784845908a3bdc1ec8dda908b0f6c1ea8dd882bb18ac0ae4495892a360241fc00f00d90df6019837c906310a41ca482b9036405c0f79046903707dc0fe8fe6901f26f40628980900320040fb81ff1c4120067148e3e8fe707f40fb8fae89cf139c0988092803b4c1c00e81f31d991fae05c811a841308247f947e583164db427c47df85d603323e9c0c1280d1f4601892628f97031ca45917e8ea30bcc89245ad8b7e53222b1c3970aa90c0621884fa8593113c23e8466852f031c8bf412788a2030c23340fd9c06049a009c59b002503ee74c8ce68027004c3a880fb009a012448980fd05920a5c49f84c109710a5e00989130602004c07d8085003e0e3414b943c8603004c3a889510c4a10bc498834908f6133c59842c992c6021400f839511de16fc4a8808500ee013400f8049088e10c4164893f097a12e41c68931089a19bc23d92a506be0d844128958859301341dc90dd099e24c207ec0fb010a007c07e8394852f0134023836f080103f600989130ea203ec14b84cd12a218941a480fd284224c4477847b117d0a5e009943c82630214040804d009245e2009c0fb010a007c009839481fb021400f838c81a3011c02586630cce095a00ec1f703fe3aea009c085003e03ec1c680fb010a004c0268047003e006c005804b003a01242c480d10d0217b416287b10fb24544a9f839d1a76033c30d831f063a10040a787df01fa4b340e985590fe503460688751010201dc0d280470092002c00d80cf029e4b3402687cb052e04c42b182a10b5a2204180888c852f1f2c0408077034a002c00d80cf008e01240a792cd052e1f4c150884f0fa2062470582c91cf11f4e4158879297621ca3e5c8311142226c42588668263011c024800b0036033c0a792cd0ac60ab437286df0d8e1c0c2d6813111022404425891e8b5b1fac3f2884b0fa504c602681891c1604c474d83130b5a0b1c4464563808e01240a7804d109e1f4442e83018312382c2d68e9a852f020403b81a5008e0124005801b019e053c966917f108a213c41f895b0c4a477a068c62d0ea2021400f804b0092) (q (ReplayFast.packedGroup 6 0xcfe7ed86471f9d05d60ba833e8a7f0be4151853e81f7062407d43118b8a2d7206ec52d25ee469c2be400595a603744c18005099a4b1c56340dd81ba2bcc1888f9715dd0c4635884c701ba2bcc188842f1f124402188c005099a19dc3e186970b221ac406e8af30cfe457c2f8831104fe0a2c4898105152d1ac60cc85f39d0a2a5a2f1c6b10ced1216151917c871351549484311898e0374579867f0c5216e42e3867505da27e2054c683098e0bac054895081bb166c06e4231898e45da06ec621000a133431a93490f3a0bbc1888a8305e62a5c34180dd0332041458182eb0332131c00288590b72171c2e2848513f22ae4329828d00d208c41c4815481bb188406e84850eb90c4600284cd26920c4417a8a968b1f02fca7643118c4219542428b02800b0c4455c85c5000a19fc7fc8af28623001433f8af31ff20c442f180050cfe2bcc3418a9705ea440a188d33f000a19fc5798683152e2aa4a10858f05164d8c7c040ff85160c42002cad3000a3cbc57980030b8e27e499f862b0b72171455c84c51b3a2a0c2429123152e33444c140059e662bac07f8f91000a11e47978af30c661e8c34b85f304fe1e747d78a9711fe27e41748fb9157213142e98f371f6206647d24fb988f2538c5634fb193063cbc56380cd01860b046554f339f223cbc5798faf152e3ec406e8f329f633ec42e88faf152e0ba431584c726a13cde174827f098a19d406e819900d2475c79b4fb19e5e2bcc07f800508f223fc4fc4f919e5e3e427d7cf2f15e603fc002847921e53e96034920d04b131fe3128c7e9e5f3e240024eff8ba6000ca3144858b8a3cbc2628ab8800b001454b8f8f130612145798ac7019a030c77f847f15a53bfe77f8f9796b62aa26d6c0db08fe39c2242c005152e3e3c6d680dd1e66121499f8d869e6718ac3108f9713f2174478184c51e662c0a7cbc5c719ad36b66d68f918b362bca7c7c4c7276936b62c486490c5a16445774005861a00142c4859b15e60aec32840059f2203fc0028af30c6a1e8c3d386970e1643dc88889f915060b9432a8dad0b72171499f8ab90c5644226d6c00515e618d43d1869701fe36b2002c0051f2203fc7c740059f2203fc5778f97000a2bca7cbc63521921e8c541869725d643dc2dc85c5267e27e455c862b1f2d001631490c9150600142dc85c70b8a27e455c8f97898a36727c8c183030a146426389829f1f18b4324859d267e001614580049eb32aa42c7859528422baa79bc27f050e0cf417489f881ff03fc56343158ba6367207fc42f0c4a03fc28a84c7098a260c55c80c30b8a477c18a4eff8bae3bfa2f2c52327090c569648ad281ff3d6455c8ad3085e131428d818308f2189422780ff1306030c23387390e661c2c7c689f90ba60c5479b8af2862b3e344fc80dd0c52518c6ce8a9715061e5417985e506293e362e3879481ff10bc262851b030611e40cc8a9701fe2bcc7c4c48f15513dd62e98003224503fe87e879d0f4e1cc43859111249a2a0c4fc85d324de529c1af80fe9eb311e42e28aa9091e54245794f578c563fba79bc0c30b36412a799c5c515713cbe2dc85c7267e4dc44fc4485890a2b4a07fd37515b903764c186550ca6037454180ff15b933460c290fd19a24442236c0c708d93c667428a869def13042e783c506da101a778c41f08913b9629385649da3014488582329c07188c3128ba4970f170c5c38ed098833e946208ba286f700c41bd48739c0621cc6f44ed381360692761c67919da159275cc1e11d63036c15c460181b61802744ce891d621b8c3b8876513d228bca0e8a2b1d7228b475dc59127613ae6878852b0b9e4bfa744c9e90b123ae42ce8e8922e639ea75cc5891d621b8c3b88a2d276228ba758d50b13d12576a66895c9d3753346774e999f7603ac7924e8f818254f26d9c6251b653a2e8c482b49d1316742d08a2a9d0b0bd481848f7886223da73dc1cb1cb939e63c28e638ede4e1272ec6270f2e195c3b286e727c2150a71fc0c5148d38a6307944e9c4b11ec2324e2185e648da185c4eb02260c2a70fc56f1475382e1b793149c0f37bc7ac4e03809e21cc78c82291e6537ae79791c69bcb013c112863686af0d5c1c64c8f801e323a6f1ca9b06c22a72407c80f018603045624de1812a01c26efc67724063b426eec6831e69376e28983ad08320f226ecc08f2515375e0aa802902a53756017802b02ad374e0808caf05b537460149488823b02b40b7811c9b9f00a40364601818203dc9e692de83bb180430581dc9b9b37340fc81ef1f7137367d881f31f5d372e010800d03ad21262e38849273537266d385589b8f17242de8bf09b87189c8924d019a02418c0f790269a0307dc0fe8ff499cf0d849bd4ce58a5a167ca164c9785da054a63fc0c31b6531d606180c512f927ae4f589b701822afa4f5c0c3018a25ea246d37d13d6122c2468c0a9887198c338833893d74df44f58c4293fb10ec89a49eba6fa122460949879e9203a47714969986e134c62849639dca03b40798e6692a31a0c1759114927f174c22244a78772445c2534913a64246ba2c7c58f15dd220696c8880920308ac36c82aa91b716ecaaa480b8ba2156a35ec1cb14fd1a9615b84710cf516a61af83b70a3915ee17a85a888cb113c1b08464817b063c09e92150179141e0c084e88817174c00343f18ba6) (ReplayFast.packedGroup 6 0x242348ee70532350215fc08726060afc19192f4916700ec01c80371e4a40f482280d701d211a620b8468913b021c004803712c6005414c8880905b036c14f88e2901322ec460808700f200ec01b80150012033c41981a7120a258c06281990d1620b223ecfbf08fa23c23edc03926563b2223ec087007200dc00a800901b63cb4995892105330664064408788fa0a649208086840f234c46b8c5b0fb5021e04382068bb73cf476c4207840e07cc987889c840f4cec0448207010e484444e81f303f24c6a0ebc0f301da3992043c017010e00240ec829903ae11f2103c087053211f400b85db040e22ca2edd30f00720a4607a8dcc840f349c0ebc5a30585021e0d3930f03ae11f40018015002e021c10380e9268a227476c8afb1a4e225c1614207807200dc9a5408783ae081c14580ed01ea03cc23e8037002e22747328f0b1a4e021c16141d783ae081c404828500f2022414880170bb61e8444ec039113a03b480181ef2065227601c803710e73c6c0f78f2283af081c404828500f2022414880370012005c0eb88c703923c6c07690028fe738cc07688728bb711f4044808b006e0b0c2cc85db1ced0a6600b8009053200e403c8089052222722b8c7f31f6e07bc7e242998072022403c829908fa081c01b828b12860b0c0438fc91f8615c2043c003010e01e40d288970339250e01c808900f20a6497982088e9f07bc81b4469a59e136c3a791f119aa0e0c2298468916700dc43c48ad853e50a2454c2ed00d2174c12c489d83a6082244bc2ed0ba2396a449c5c90a46250a416ce671dc211d477342bf807600e401b82be902f18b43264793891e069a23ec08900f20a641038087007200dc184828b102d0afe84c8f52840f224c23e808900f200e40048017040e22cc15f8793034d081e10388ad08fa022403c803905324e8c7d1879d03821b7ca57882c840f225c23e808900f200e41034897811201e400480170b3e0a640ec847d1c2120de2918623106e534c3af447d834e11f444b8ff51165225e449808b011200ec01c803716b6123c45685df113a435c7b7905d08ea158445490ec88fb224c0458089007600dc44e847d11662d6c50985df08de11c47af447d913a11f444b4a13913a224c045808916b622b42ef8591007600dc45490db08e63dca454c5a30bc622a22a0c5230b1615023f8c1951425104e01887f08643186c30886170c3a160c19084129f5f09cc7d751a383be0ae28cbc36f2849424e75d91590bd537de324860d0ab1316e06182c8939f316c15c49c58a6206b42ab42d194c64f92092c12505a104ae4e784d7138904a62f39092824b04a409581251bed447eaa5911f15ad464636d822c9f63165c9c4422384463862236c46d018e3ec2346c3db068a2c0434683649c0300fc0228e00a3130b9416d5179881a0f5c21991fd00ad42362398471211945de2378f469ec3194c30f8e0788ba116c0134def9bde381c6f883db1ec127f62e989fca2e30d341b783caa28b00ac0ec513581da3f02896c627018e4d52892c4250795348e7978d231a29232602588c898f3010463c47eb82f20b543f5512380f6023c224511f89ae2b3288bc2e305b522de45b815ea22b010c12e91f49c5f010c01f8e2e8de305ec21186f100464a4a888c6110c3615fa881c0690ba651ba638d3a514da17046384e7b8b8639ea880c5c50f593a2e1ab85869cf7165c73d43139d160c4a87ed2c1259d43de31193d4a1eb0a2ca7950dd8a424372879c59f263143761af880aa1930d7c0e0880a9cd303b4734430784f60c1a862c5bb000942562e19186a11716ec66d504b8b7645fa7fbc5c31cf526fe93389be8ac70e7c2b14ff58c620af27f9d305259d3fbe9dc80c301822b227f6cf4f1e3a14f47a24feb818231fc2fe917e9d233a7c0ff8e909e2b3a7c0748f149fcb18943138a8a9fc716ec5ed4fdb891647a27e8c24f03d60822132c26704ca40a27dcc12522213ec696082ae9f5f184430486170c3a087a7d2c0b524413e5e17c92369f230be433d494b8b8e252a7c7c2eb28713e262dd85b2845b17041164f598b864c4a3ddc0990f752bae0108aea9e6f0bac96841638a72058a000c16500013cd60f99286877f0f541df4f338d063e3a0eec4c503b93cbe2078cd49a6f011c94f43ed88320fb200fc4252501002e00f800a99a319fc9ce411d8272047264fc03f22892ee60bb91b296bb0b9c8f74af385d24b9242bc5bd10ad2bbe2de90c495d7003487a4ae58b824cf22a4c6272a1d002e005854895bb16f497c405b80b64fb2569cbad09a62ee2563c2e32a7d2ae60ea81d9035e4c9a554c0951a6d2a5e310862715bd2a0e017919084eb09d46b84a57898a173c21d836f07fd260e13b81e88fcb0bc424245f3824e001a225c28b0fc903ee26980fa824f174c88f40058be600145728ad3090600145728ad309a6049c579844b15723d648d1412795a6001457284d3024e2ae421884f70eb21cfc554412795a62a0c56e845514ae0ef4264873d13062b1c3988126950713045698a9714af2b4c06d86810c52001457284d314ae459417c873f15061d6479a91970816260a554d165152f113c56349f98a721692489c6210eb923fe269920490b3036c29f420d8c5a50ac97b820d26311ac636882328be30ed464f83b28afb16842f6444b800a2b94218859b0895)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5840c64f7b8b863dea059d53b0165164e2c98cd6928751244a14b5d8c1e2d721e0c63126ae0f027e6c35120cd017e02f9376825304a48724fcb8332131c68c80ad24013dde17c8a7a8f270d7c3c94f539d0619e2786c6630cce094214dc2430535383690a921702e20cea164c0c7059100667e98fcf1c1a3f2c7e680191e193a1e30e86110d4e4442704d4671ea524be0878026822b0b94011800d125e23ac1088115012518261e584bc864318241904df99d0e37e47048f7692d325a4268940aa1b710841d750d7802201aa434d39110d142ce06394d69a2f18c468b5099819a057a65cc5bb197141760cc8006a06f0bb47ab5035815a4d32819c36d28493f8e2e28fe2a04314b497b834b18311a7634e94d4996b131c341916294df174478143ab8b76171c537439786de10ec52b91550755037629580dd07464c6433786630a56147c65a851a81bb4c6433786630a56147c28c839701b926fe2e889be9feb09ac6844fd780fa02442234cb590b6037218cc31919693f26944917b088d3bc68ee8ef09f8701fc2f840fda39603f27dfc0130b12220c4a085549f6301f40364f6f88421002183c179060d068e03f808f034521a643483b49ec316fc1dc94ac9ebf12fc33a4f55988a31844ad8c269ea753846274931a3e224c27a3d1cd0f7d38963988e249e8b0f3c1b8806728dd3c2e274817b09753bce4c584d713193b460758f489d1709448a282549cff106c1ab4e798b9a3b4207ec0ab01f91206269848126e50fbe1f78b8e9c2309fc70849d9853e2762719c4311731345e7d88d1719ad38461778dba9c0f114473f923895a72b4c26884d7175d37b61768dc980d213240aa490f81b6135c4874dbb8d06066408240a9833223a40548f328f2713243c94da79eaa03ac7eb41bb837608726cdc623256d18060c384830c01352e06d8f4e9a4f1d7c3b5938c9a2f170c3ed4d0780fe023c0ce4ce78b8a170c5cb4cd589ea3ed40768f06999f071c0e48aa49923345c19d4c5b8582254201cc03902ad2f1ea5792df038202fc6be94b7115111f6176847c879b0f341284b5d8c3218747454b0d80d61002563c44f18fd2a0e14f893a80e3025c03848c985de370a004c009119128d60048f60943f00247034a1380122a0a4fec009158d26fe00489be81530024054496580123722299c0090a65248e00489228f7300243dc4943801250624a0c0091b4d139e00484e6925f0024ab1435d80120d72147c009051d24960048a349243002481a490980122d72482c009161910fe004843e85f7002417d4435801210d2478c0092a3123ae004953e91c700246dd48838012220a46bc0091921234e004922291a3002494148cd8012352a463c0091b3523160048cce8127002404948c180124412013c009004d22ee3ba876c91731e548b694af25be070405f88a91afa09fc50f489d8b8a4fe2420c31502c520ce29291c12649047e08f84b8901316542e18cd68fb716ec5e347d78ba6518a3e6c6eb22f91e4e17680690a3a055c1db89088f17165c9714769853e0a5a232c465264916663b185f90a8511f62e9806904ad11b634b85c3118a17aa232d1910ed10fbe2188ba287b30ba41a042078b8636220d3c2e707de2e32064c61d1719022e17391608113339ca238464810f39e418840798f160c4201dc009274e3bd41098e06807348d40ac403782de04e40ce401988ea348a00bc09b279100564b280de801300e400c8089034e005400480cf002e4cac01b847f08fa168445d4037834e02244608b5b263d005e0048087002a033c00c81a7002e00dc88e88c703321f349ae40398032021c04481a70d02005400486490c5a033c23e803910824c7c06287da8073006400b8039002a002423f80cf118e082200cc019011200e401b801500121e4c32388bb1066230406780c501b6250200cc019113a069a00cc0890f26202200bc1a7002e002404481d303b2166406480030072225c7e187cd003223343c985a3118e007200cc0890006005c00481d903a6225c3e68fc3019200ec01c80190f26168c7798ec90ac23bf200cc0090006005c043808903b2074c44b80790d02081c262806d1f861f340af808b003212fc1e480c9038200e441987d7117622e414f81e108da0f6476240c9834e022400180150012005c0e981d9112e0324044859926563efc23f931e86c70d141b148c7810e00dc4b1832f223922ce2278db283870b040e14497899a50220e1c68305d647ea044c08911a2022445d848b010e125c46090f90f3a1cc462d87d7038606640d341c3806e005400481c28fcf40840f790588d6f07cc798446985f2249215fc1e10b224dfa14ccd0703e63432103c009002e081c0e940898112069a103c08705d2000c00480171a3e42ca044c2c10111035e0618e608113022403c8039006e227414c80d7125e036c79281f303de07dc79c8f1d1e9e0a5412183a9074e27f46f68f491e8a0f6c47540d788f200e401b90f901ae081c06d81f71e490a6600a800909fe43ba103c47921f21e743988087011201e401c803701ae036c7928f4f03e607bc1d483a71e723c749bc8f491e8a0a5412189fd1bda0f6c10340d78f4a1adc3ce873109da00ec01b88f1116611a406b82991e8e0acc15f40d781ae3d340b080f688d3021c01b80bf01863a4c0cc87e6853313b40438037002a) (ReplayFast.packedGroup 6 0x401209bd16f026d4b4661780c713c1443e52680c712e12e1e93783f106be0edc8874947839607244f445a9970e16a44a3516b86222d624fbc95b0dc24b424ccc1cb13ed13de27d899909ed101e2038442916f057c45b82291d9d005600a916b01bd4cc633186710681224e3118892a65b135c59a4f479e8e5352995cae709122b22993cb9906c22e9a98fc04b008e095298dc21326710b3636f86f505990196264806527e14c2e03482ed099235f49858154a0f3132403293eaa01341e40fc9008a62b043c8a85313a8d20c12988c00319694c3e1c68cc3084e4de2985c0ad1ec94c1ea2a8f6528dd4abe0498435255d4c163059400a6070094a0142cda472163c16645ff8bfe332297fd1cb01be0a9c284424b8496483297cc1d5238d1a9687f86e90d494bd61b0846aa2bb07b48ae4bff8d322ffa979c5c30b8a2ad22f2c58d0bc93a562e28e94929b16ec4a64f4580223d1296cc12313d54a961019112a5170a1c73c51c78b3603447bf8cd69c7b353c9a644e99c7a13a2119c2870465469e17582c106713cde0f0880e992f003c0f34b1985d648a2090c12127152c1e17691a69423171c2e28a1092a7471c28f49258b76496246aceb703f23b72309c62b0aae184c33a40dd8b3e0372098c37306d62422068c33309164bdc098880b0a5a14842cd86330f461dc43ce87750ba24bd417680d11fc64b64101949524b103462cd86330f3a1884979829f25ee04c440585210f2214b4068845111aa2fc42c98bee826304c4199cfe31ff104c61af80d10b3618cc3ce873112a64dd446a8bde81a34bdc2e892f505da4bcc2cd86310986469c31a879d0dbe1bd497c80ff01a204c41998925247202fc64b80f9245d249658390f3254a121c9454333a5e6166c97a92f709860bb48d392f90ba203fc31880d1026218d43ce86f5266602fc64b80f9245e3fe49fe85c5163104c6176833504a24f1419940d18986174479b82ed234e0344089813126220de42098a1f12490cce19a83331f454be697a84c30ca617443158f0301fd4bde51e8ff88263130c575813102263eac405837306d6220c01d894311e2084c0c082fd205d4bd62cd92f51fc6335a97ac59b0c6a1e7436f92f32a6a3fe44d8c5bb0b8a26c2979d0ef0009361e6c38004a5d7167c29546b18d621b8a809d01303f24202972c67304b1259e4b3953513d14b667f185b3270a30b296bcf3307524de27afc6831ebd4b4e25f84b6a5a3120ca964ebf9d7e07bc7555207a40e4022966ccf309660fc2961c59726494b066f093910a3d4a0e14592829a4f349c9924537a28214da597cb41164611ec59752bb8b2231a295bd39902094a9659e8593167d0a6e015829aa53f17145fa529d984610c45ed528b963e164c590478f85461e3a943cbfb29222f72942c3b911754a0e1438a20a4f349e44da8455136d22ee8fc88bb1d7549e6228844f1385498e39786e90571224e1b088929927324c2584fb79f6e03ac79040d783c2036c06b407980f20c02881c4c9220511662e38458a4c316ec9db44e589ca17c2902cc491856256c6324dd1985612246324dcf9b9e374403f9204a4b703ac72f4ea5916e3a9266fd45719be12da3a9c7530f59159629185649a8b10bc6a2524d85ea2de2457c8af259d3c3e23f8ac69bdf03d40768f0e908b21140748deea48b02440f241a3834650c2203d473080d4906048946aa46b162c23652298ca64c2a51ac011004a013451a825a95f30be417a8af8a44750441284f5b85ea3d6a910c4bf2909487e2e285c318013d7e3298f5ea40b0e541d65203899a4f6a8fecfd70759190e32184b69e9f3f540758f4e900b20145d150eb8a3e146404f841d088941662eb8d009e2b09ac3534eef80a243aa73ad33703de4cc26fccf15109f03bc0758e74908b21144278eee978b2e742188bc4940b07fc0fb9091140a4162092c12503de37e28d2d1a5253a0ce240bc681102d47ee82180ed1e493f7e8248561215d3db67ef80eb1ed9478e50291e3067947be99681ef03e6400a2edd1ef03e6176a8f7cec901d23cb28f4d09d1e9a0acc82251d780fa02340cf427b84f6487a8e3c41d0a31344e04f8d12825304a487651c188ea42ba8d9c4d30bc544de018913706f516662e1862503923e342cc8c7ea34f194c2618f56a32304440134fb99152221c93783f1035e012c019834d124624244e5945a949741ac7dc9238837f499c0e782130ae606fa4b7c96f018e292a8bdc5f908d51e4e9679375017e1e4a8b1ca3d19ad435e86b84008e1f149438751618b761d721e0c883101503fe2cd80ff0c6a1e6c87f83c081ff45842cd86330f4e1c2c07f5161a7fa166c319879d0dbe00143698b6ca2ab18843ca4d878b76361a888c55124dd28561438a14a20b22a400b847ca1f30ea42d550ef8b763fe2872c25728ba0962819c0e91dd13f4e937890507e1279e0e581c913cd045606180c512e9042e0709215016a042a00dc01b022937ce3139422807737cc01d4841899221023f8c2e90fe1164e2dd859291c73ebc47142318d0608c22a0c5c30a81022e261808a95d7008c5754faf8a5e40ca700c0411c010b4e1698fae9bd7051c06640bd828e02f2492d2bb1249358633f8d6086bb54ec1ae49478b76251a106c59d0419178e2cb85e29bcb09fc6f24ceb87ae37aa0b3c16119d501560b38054831b)) (q (ReplayFast.packedGroup 6 0x111e7a18ea5168e331c17485d7171a01ec047810d031e1ac46348dc9180a111c2188f68971b3d0c6398c5b20ae18745e68c691ffe0edc5c65057979a3d0c7528b47198e0ba44af82db05ba3324109810f18ba10d460283b920ae1a0c7ff44358ba610d483c8fd2a0af3d0c7528b471992317466382e905ba03e45e6895f0772129c7ff84cd033223047364f69998e3a945a38f43021a51040f586b118d24a8430e905721860acc7b4817f1dea439c2688c5c9fff3d0c7528b4718d2264462e8cc9022618749b94f4385de31cc2dd8f42971b3a945a38cc712be2e3462e94a5180a10d41f84f4395e2189c8ce46cd830e1b3279dc5bb18e53a96578862718e616ec66c413781824b840c381368467171c1194dbd8c4e2bc2670c2af292e1b942a2873722f508ce6b681c70dc61b441194cd985f24672663ca7118e617040e28af0978f0a5c61746b19b762bc40cc84c705d6054c05f8155012e013c6eb827f0d062f1c538806f0b8e306463781cd0d620ac260cc00310892f1e6dd8199098e0bac0aa8683048609245e38003206d2f1e637881f0b4a000c0e58d1b19692ede85e91c11ea12ed6001824b849607525d9c7e110123fba5d8c55106ed2e6e2dd85c5173521ce43991ee975f2aec0e38a3e975b188c8b74b9f830e13ea45bc8b71d492e4624d84e0969b1ee4215851a9613443c4fd4a27a032421c1148e4293b3065404949cf939e2762256c4ad09c127669738a6c939f072c9fa49a38302234a4b2c62d290524a62e3892885f70844109925d05f63f4a4a2c4d30171230e316936c8d9f0ad4741867a8d9b12248ed458f853e07844e78d6c84f314b42ce862d1832097c0488279071a50aa05cc0b9153d12962c8828703c21b3c6b640b992ca268c4ec8a2701722ed400386cc8173131c2528b4d0332289c34082eb01722ecc4618bb10c4e2ed4293858f16124f645c88f61175a435405f8f3a8b1f0a844a2858f257127664d189650172230c5d889d9112e19542eb8b0905f2331a4ecc4a5169a268c34088c3176225945838bad017218ac5d78ad309c227645c894a51769276634088130bae36f24d1c0b917662edc2c98bb492cb2e7c4d180b91766031c79d8bb4928b17041028f4324711f4e0c287d2894b2ed42dd80b91766189c2c884a49187072c05c8bb30f9707844a240b981722ec473d8a9e8d9b2c24116c28704590806165913f221902e605c8a270b8e071454f40b9840216745db8f810f3a1b7c05c81c1295e2a7a05cc2010b3a2edc7c087a70e161e7436f85d10172034454f8b9f2a6a268c5e388a900d22d341468ce123764ba2100c5d10a5a02e493e855524ce070454f8fff176e18b41059020817333645a68bb5153e02e4100827f050e289c36692e317611b363668bb70a5a16ec54f86350f3a1cc44ec80d1101622a41af8b9f0f96268a366c5d10a5a1a04316942b0b3a45249b286490afe097c0488d3a840302e45da85bb153e080436c85eb176e1e0c3168761283a2ec42969248840302e466c8b4d153e077c138829f176a16ec36c8f530bd62edc17782f90f061e1458487610dbe1b3488b941d1ada080430d8bb1144e07048a440b999b22d3454f88c30b12166c2cb8bb7176218a4340862d0a5a50ac324857f053e077c13880031ea60bbc17c8b0905c6510488b80b9036e3a1c8f1807d01224afc1c68d3b1eae00448cf89649ea73d4c15a4cd9976a16ec1458a9f0c4e540a36cc5bb0b364962116c1c7045a1b644d24a7394e6336250dc28b050e286a525c70b0dce1bf45254fd983a2073c0134fbd9fb207dc7de5051a0a211c4794502da07207dc84f4fe19fc207fc0fb902ca5fb0254a4d527b8a964e5a4fcc6a30e2647c41a28b0106ca157c4fc47cd946e1f324f3c9e71526071c50d41058d020412776c0f501de3bb28f9c6670cc60a4c92188d704ad45262ce927ca283291c0e38ac2a23b001c10d4405808e01342025091800e4522846c6270b764bbc3ae87ad0f7e483c33e849f20d52d7e0e38852843311ec269844f29aa2d7c3df87c50e621d6c10c92c8a003173c9f94f3f8d06211631588449e773aec9d592de9873103461c92fc9e2f15b493d440d881a0f542194e7fa99645021f4ce7f21210f461f483d09cff423479f846f1e7521ce439900103f207cc78b440381e6100c6f7c0ed1cc121e643c911c90e7400423988729b4f37bc6d34291852247ba1abc3571cfe4d8a50ac28b142941a604891f29cd339a48345025a04a07bc82f4e6981e639a29a5c1592696055a9c2ced3011a48429bec01d26f703cc2ed537784e24e641275109a0da0f224cfc26d231121162e7910881af21144cf8b8f1732035c5c8537583c2036c73053738986190a072c42b01c94dc681e841720894db62ce864aa6c7109c28d5361a39649b49a6448d88f202a4246535d84ae005c12c53558ba243929a8d267004e074447152cf8ba214c40e7855aa30b13448c292cea68b194c26087d6a3b74d148ed534b82de3b4a9a4c4cd22bd4d1637092ce972f10c45cb50dba84210ec52b836f21b54d062e389faa67f149c95a4e2b899a38aa953c5c70b224a9a6a2c35f1a894cf62e392a7a54e24a2592c4d316494cee31286271539241e4838676a66f13445dd533389921c6a8b7c6250c4e2b0a477c013062217ac477827f0ba64c7a802c81f0b4a) (q (ReplayFast.packedGroup 6 0x1fc1e983db03c5029e0c1861280c3059c81e904500c24124822903f012a3eec0b0809720560274820807f00fa05ac814825d2426029a0b5c09700fa3e8c11d8d7080c302547dd8161012e40ac04e9041082201fc69480610866179c1e9904720920d1c8149115047e47c40b54347a01e44949c7856b146908fe03f834503c752fc81d416b813a410482487a90abe45d2030c095013a4104208872b0e4e47c40f1809720560274820807f04ba41248148061079635740128343047e4c243d4855f1ba5018604b902b04ba40a4824806104ea3e8a0b3d04502ce0d1c81f816b2056026c4244347813a4104208807b081a1cac394871319761a841a3902b012e026c7118fbb07ae4dac358434784ba09fc48a9049013a41042c4838f20760f541a383bf06ca07e4693440d813a410421983d707aa388c81d8097119e40aa0b3c09d208241140b38e23012e025481584db0bce05ac8249047207e0e3c206903a89b7027482084110e4e078e63c88e31d3105ae04e90410bce412448f904682cf02748209045082201fc01f81671e4a05ac38686b30e4e1bfc21983d307b60f5c81d903f0a26126c26d84711a76410a0b3c09d20824114208807f00fa01dc0b38fbb03c640ac4648c7911c7472c7c548cf8bce41241c7904691930274820872708663cd41ed9049071e40ea3c4d02b007e0274820841100fa0f5c8bc8433044208943938fa3205231e41cd8d571f160b5c81c4167807e027482090450822059c04e904100fe1c9c21983db207634ec3c448b984ea40a2309c07b0c25221674c80ef24e23af204ec09d109301ec321478981ea410a358c6051d3119667c591cb1e49190e7dd86139d3203bc302c7171d79082e4e2820a8b53188c442455d8a4a01a4a0d842f0b5111963159332888f0a1c4244437850e07242cb8464880b1a042d1860487e3055c1018d7687cb191c62091ee86374b3c93385a306f10c262bf858308524a0217dc28929f1087e0718114836b18b43244115822a26840608a9c832f0bcc84640e38c563dd40718d7d05da37240568197238a11f20cbc1970cb2038c6be82ed1b9202b402480690c5606d47ec836d1dee147483682d9287e486a0dac0e31afa0bb46e480ad009202c445481b524ba2504405836d004e084c18441b5915209a417680e31b92065c32c80b10c56044c966821e832f038c6be82ed1b9202b402480b10c1a4d0c0cb82fb11c6202c31c836d004e084c0da8d4f01fe21fc15e92068613490c18242fb832e038c6be82ed1b9202b402480691fb20db477b851d05f650fc18242fb81c635f41768dc9015a01247ec8faf0c7201a477b81970162043417d8684832f18349a1861101c635f41768dc9015a0124058806908fa221c0e78fd924863f4c77b8cf3133e0c12071c06909920bb42e8862b01c6065c012802300223bdc7e985010caa0f920cbc0e305da17443158197000614020cbc0690ba24ba407193cf099210140cb842301220644058906906123ee20cbc19703220bb42e8862b1a6a48a428289cb00763f649ff40e3816247dc18d84c900d20bb431580e30d0a17cc4098b072526497401183e5819e00e2071c0b123ee0c6c21b8faf01c50c6e1f8809d0635038e26488cf07ca02c48fb80e3252110de05885a32862444488243e581623f6488240e3816247dc32f89ca816301a426482ed086e038c1f281d1039e154428e926f0832111c0ca818f051e024c44382110aba055c0588023019d02c617684c900d210dc1f281d1039e038c2a8851d24de1064223818f051e221c0ca8093042215740ab8199004e440c05886428abb4c4c77b9190888f0f941768d7d241637221f2c4c911520f946be82ed1b9202b403484c90ba24c2c98392cf02264d521f2c5d10c560f92071c43700d2132417685d124ce3ebc9a880e3001a2bcc2ae861312120c9c9854437809a01dc04288e90635038e7d782ed26a2038c6be80ad1b91038e264862b0ba2038c44383e5800633d2071c18f032a01a47d793511f96074493384c90ba208d4071809106364a4450f811126e50c6e1f8851d06de1122071c62b01c6495418d8908809f3cec0278af125a254f2027cea5168e29c40038af10f1231bc2e1862314e231a47528b47088e301445c843118e60f9421b804f07723174617808b017e1ac245cc789270e31ba3c4ca7118d222e4602843111923a945a380070f12084c1018dbd18e616ec4af8b8b18ba130c0898fab15d6202c4418bcc97171ecc39283b907be437489548b99d4a2d1c5388007088f36f463985bb088e2e2c45c8af091932bc40e08dbd18e616ec8f247899d4a2d1c53880071b7a31cc2dd8af10f123abc23e4789888e2bc45e38c730b762e2c4648788978f111c1458b8a8f1329c46028ea5168e001c6de8c730b7631a417382db05be2bc430d81132562195c62e87250dce52bc1dc90c90f1129c65388af096bf084c0b14a7194e2111c17a8b8a94e3111c5c58627098e3a945a382e7178e317408982cb14e22d7c60285c5190e060c6eb803b0c4e53d25e3cb5f180a31cc5c6c3b925dd2d7e313844717160b2c5388f3b0c4e321c6e18657030609fc3738d7d277e22a24f0c5c716bd1ac631293d2888f2bc422389e1053e3cec5e344479e86331c223828d1b7631a47528b470422221c60282e905be044c62e94a518e5) (ReplayFast.packedGroup 6 0xefe1188f33085e4d220dac59d03690e3e2628314870f179449b9300870b17a466d87850bea398a1c1c6af242e0cf21bdd0d9082a434a1b1d2c901710d36297855a868f421c0fc9018868707bc828433585fe4c32196cfdf217d0c5e33b8ced1dc90c2e4e7901685070b9412c8f0d00ce084c01340c982264e342818203076e03248a842818992174c2ae410b8e8a332c08541a98352213213acfef2131012e0aa8dd70132012a0c0c181061509be259871e84cb18ac537426185c6084417e82de84bb173c329862b01c6001c65a80fe847f16ec9b4422583c2002210dceb503de3b2a106c4510f25078e26482ed00d20fc423e41d3898a51420b9c1f3210d05ae5608c23181605ac610829f2242036c15c86ef0ee23aea0b8c5d102df4d94878820d006649da0b5cba302e205bc560829f0c4e05ac5228c0b02e650849a28c1f182a165c0e584551066308a0b9cc23158205ac52281730ba21e2c60f417397aa17140b9817102de16843408c0b0c5a192423c816b148a0ba43149229198230520cfd365033b0e64106417395823a3c4dc417182e2307c0b58a450ba205bc61185bb1582189c3ae87950eda45b475d94af18420704878417196ce0bd45b390f5158105be0b78ff9184905be2dd8c2282d72b040b4c5c70389059e145909282cb036c2c74161a396459c66584b682b707244f7415182b620241498a1b02a205841618fc701da03cc79c926d1da9058607a81519436058414981510b4a0af484241519436056c0b086330f4e1c2c0a889e7062e0a4c2af82c3210a42042d583a707420ea483d907d20fe1a3471c80ef01d63b543db8f3882a3286c0ea829302a105862cd815b85264a0c0ea89cf02a30af47fe414581fe4a0a069cd1b016f07e46ba40af84123e8c2d083e4814f3c740758fb2814b3aa40fc8ed4814302840ff81f9204d028684b81fd200d0276338866319224cc2030ceed1f79015675d8b7e80970fec49f91ea80933c2c27040378836491a00bd5492655002604e8fbb0096005c711803f0012410404e8fbb00c2143c01b819f0d16056c0b98171208a40e4792804907520e741d19047207a4dc481d8475068a0e0c8f891f504c209948158aff1035012604e8fbb00c20024820850f006e448c0cf4037813a3eec00490410a1e018401b8449083e412201bc00920820ea48238013013a3eec2878f3520564e140c787b9209100260048017813a3eec00b86911d79005e04e8fbb01d2029a004c09d1f7600240b78f8b016e3c940748ebd014a05cc81c80a1010202bc0668123031e33dc00b9028801302dc8fd80492076028405b8f251c4602747dd80611a5234ac0748ebd0062338c81c8009033a3b4c01b8123028a051c27f85111f1619d482280a50822015467b903f20520d34134823911d6086a004c09d1f76012481d80a1016e3c940748ebd19c600c4004895101a50026050809d1f760cd405b8f251a520184024903b01d23af467190391a56067c09181391b1e3e2c0528009208a104467b902904d208e488e400980c2216c81e840f19ee40a40049048816f02743578fba814302747dd804b013a3eec05080a78d5e3c92050c0a10246012481d80e91d7a2454053838f2091029e1d38e23207a02dc1bd85a7069a157c675903e8143012481d902b0bce411c05083a7014e3c940748ebd226e02de2a88fa2814f0e9c3e881151d79028682191fb01e63af40558b0a8097410c8fd80f324da3af2024ce2307b60d7c217809d1f760284025808319c60124908404b813a3eec05783db007e34a46958ce32072012c1108d150d521a84396843309da4e1419a832d014e1aac0ad8171239e3c9413280e904723af46f58674814f02747dd832d066a088468a869f207202bc6948d2b031e0a3c05382650472412433a8d8f1242109409e8ebd208a40fc8a78f8a814f40e401f870d02d2059432c404b80c20a541379048809340e4024804b009a51347c5902908020b1c43640a19c4640ac05387132056388c05080a787b61a8c02b93670442029a050d02b07b602747dd91f11e6a07fc7d180a11d7a02dc81e926d23f60e8478b9048816f0d14207838506c63cbc1b28c9d0eda1592050c09d1f7634a469580f301d2410c7928161207a0e840508151004602dc2b3839082c30d141b28539272e0542057c41120922484822409d830603bc75e87451d31018603d8643013a3af403080e901423c9204ec07b00fa01fc4668e2301360184308861d013a410403b8d291a5602bc0b081670362284c1a1891503b2074c29c8551044240ec1ed8d150e2a0d920b3c09b1f45058604d802f1f45028605a815080c30184821807b23f603cc302406180c201fc05086891f7502860c188851f75018604e904100fe34a4695904500c213cc2778fbb2086026c81580a1207a05841d08f1707262d742b34161813a41042f39046814302748209045086201ec03e807f013a41042798fbb119a388c04d902b0142088411480a7844a3f9c81482752091028603d807d00fe027482084f31f762334711809b205613bc821841100ae1a8c8f88f351f460a0c05084d51e5e0e1c81d855f0aa20e9c2d34061813a410482280611c46029c7dd809b2056058481f8789050245e20b0c09b2056412404e90410822058421987291f461a8402b8221044a22e20b0c09d2082)))) (q (q (ReplayFast.packedGroup 6 0x32e17481dd0d02193430588170c521e9c065855128aa419c9a2881309c225a45859397106515460658551077621222a8c1dd08c6205c9a2881a81971a0489882e9102e1e9c0ee84630b461544065885b268a13844b4821a90b7456c424c0e112c5032e06584e112d220ca065c681160e4d140654833801207bc80a481b89c225a477341dd902e1a04898864d103617142e385c3106607745fe85a3173107763e688170d0219340ee88ad14a920ce5ec81dd1491206e3e684632a791f6e1438eee8f9b1f3440b8ac48f9b205c3e68ad08fa30d8450c92f48f9b1a0440b864d0c1e118c3e68981019a036c963847f1ce2133426984d7239602249698ada8f9b113c23180a90112134c965895a88c7205c23187cd0fa22b143ed80a90e811f6e2318817101d1f463e684630d02205c314880f01521f442f980c501b605ac29f8b1e8fa3118c40b87d1018a2f623e8c463102e203c05487cd018a05ac21884d3090642c494690b68f9b118c40b8c0f102e118c0628ad088c7118c340864d0c2244c440b82251c3e07ac4c1939503ce4e643d39117001e0cdc1748c952142289c17c8a008f7308943d3c98327320ce2231c6810c9a118c23f80db044a438c7a54463818a118c05480c312f1118e34087a7018a07848988589153e168c56785c300120e1c70f846321711e9e062874184320222258c47b0d0218a43c484b10f7236d440987a68963113c31292bd22ca27d43a084b08f7313b43dbd34509c11ea606d8e708f13113c95e878915691e9e06687e11df51e4e0e38a5287e743bc1f944a1a52e0fc42508c928b2b165402741d783ae176a3c8d35f26b514ce042853301c91e3e0fc900c8f1310c43874755827203323a8c0ef1d911cae89a8f088e533c440748e968d9f0a7c8c182f5262e07b4367471f9cf6001238ac089090610c438785f70b8a2cc2387c4830ea90506176866f02811c367d793028e1718b49c146ff891e19fc2d182bb22611b3623d8f4682cf16ec2c881668d7b05c487846b38a5a1812358c2f90cf113567b180e909a90ef63ca86ed077a540a355c4c7206d1aa63069196841f198c9ae820e8c2b43f496f45bd8c4616f2303c6070c29082e70f820a8d1b030c366468ba72a4dda0dfc2a5037d1a1e05a80e08cb314b48a446438caa52aa043c591010d16f62de870e8c2b18545ae43df8b7e0f7a319cfdb250d184e2e38d948a6b22fc6e841bf8a6a06fa2aed2a90e7114ee2ce852a84f31de43df853b239905c62ce82791f5e05c48cf451185ce419449795148a1f171c2e28a3101c62e7214bc6271f1a071ca0a424b890a02e20f1c1e3174a2a9414f87cd0171078e5d281e3099a345c5e4850f16a62a9414f88cb05de0be45878511052e269c4a28bbf12a236ec1258f3326f23fd494c81d50c8e1ee468045118a1e2d4c171865503c6345c5e4917319ce14449a29337177d078e552829f03c6269c5d287db052d078e0f18bbf0a1e2d4c1758d1717922a945d2855d05f22c3c32a85112795092e32a850f16a6345c5e486810c520664263895105d6092c6ee8dbb024e092411c90eb1a32445c99c864728aa478c82c930f064115765d281e3177e131c2878b5303320bac552867b0f7e1b7c34982cd161e542c86a8153177603e493441e3954a380c2ae8b0f1f221efc36f86f525be52bc05f81c10eba45cc0f18ce68abb13b42878b531a2e2f2434086290be6339c5cb86130aba2e92309ce031661157623d80b88a1f143c5df894516e5143e68b8bc905ea143c32a8e03059628ac17291870a2316e40e98ce68a1f2c3c15182f3174a02e43e68aa4877b0a7c8ae9504833b195489c91ae8113001404490ef15cd0226287808915c217442ae8681077a1444309862d26ca05bc0ce86488c272b8c288808915c2143c1de831b156605ac2ae8681117607842c881e707722b5c58380cd18ea3b32288c08915c2168c55143bd82d618942ae808915c2143c9a28ad708a214442c4859d077a2b8c3b6852703c21e3c3ba8791081a236c14e8203222e0bbc76145118a1e022457085d124ce184c9b28ae303ce07842c885108c270224570836f154514462eb9062877b0224570859d0a2102264048ae70b2e2b340448ab3159a05ac2ae850f268a2b5c23f86130e7a0ef2309c16b0a1e1cc410684e312f902260b5852508fe02222aec55d1521179e0748f66841b1cc4349820c8b1f16fc962456ba5324852287c56b15ce27cc00285c10aba2a4434085e70c5a143c2c4864908f22b340b58625089e467463f82f90b1e25f2302c62d0b3a40842ac450f93e60a1c00285c10a1d179e5718591000a27cc75d876f0f0a24a22c7c007081915ae4f9859b000a170466b456786d620922b2c89119b60f546cd455d82d600142a3c5bb29e2509a288cebb15c5143e2f5878329e205aa281c5c3253d12c62e387b288933d040748edc882b3ebc9a8440d94fe0a7c22440b1882a29fc0588b41081a12c227fc0b114fd136e2e18597039652642a344b189622cf226acee30c8e3be2058c0ff1f021e7436f8d6d140e4b844c780b101a2070415880c502d512c60f0829f164e036c15c86eb146e05aa224cb27285205aa20acb3b15fa2cfc35e8a50881b2bf4296859d26ae4fbc3df8a070dbe49f40e094af14fd10066a48fa287e31a1c25843e5a2b217a21ebc28b0ea1) (ReplayFast.packedGroup 6 0x1ae62138cd30b421ec2354c0cd02961a7c05f8a6b2a791a7e34086291ee913c60e381cb14c628242788a468273071c744400181961d1478f812301d63ed418f832f028604e480d91ef200638747c2827100023fea2abc601115a05aa27ac2eb098e042c0cc887887f31d447e0424d849a05220a5c2eb0d02000c23240bda3ae07a2039c28713d100b601686810c5a19242d080b8805b032c05e814b005a4e5c07093950f5e01cc43c832f26f501ce03980bd029600b40f0939701c24e543d78def1d9101ce0a580bd00e627245688be5188a030414f8403181d0fde0e5858d12b903d607a84f4805b02f4066802c81eb07e407a91ef077f0cbc73a40f581da03d4784832f1e4500b606580bd005a01cc1fb832f06560efc4bc8aaf07f214260618abc87f325e40af80510d5a27ba1dfc0cb017a00b4039814b077e0fdc18f83f906560cbc89789c717c603040f092e102be1b8c028877114a61a2c12c8ca50cde14221fcc9c915a22f9462280c10396057c72f8eab00a20acc52a868b1d450fde05e802d029621e41dfd21723961d1407086af0042003401181e713fa04944c589791392271c0f081cb05f23fa20a5c0b90d02168c324860d029649f42ab8671077e485494c8382877f02e42d1814b0bae032c1df832f01410efe05e81d7819a21e20a5c0cb029635240709395017a02e406685a303ae0c6e197887883af03349be414b81964e5405e80b9019a168c0a5832f0d5e4df20a5c0b90d02168c324860d0ba215541b5835f03a201cc18d82e9272a183c05e80cd10f2485c8e5921522ce02cc046808f0bbe45c425e814b0367203c2c881e120c5052e3c881e115a2303c61b8e07165501ce05c868100e603c62d186a90c9101ce05e80f10f5e4e5c0708879019603c49cb80e1017a1ebc0e0802d00e60cbc3e581d681e3032c0168073017a03c417485d3268a0964197814b23961d1409289791392271c93c883681e300b403980f10ad60efa078c02d00e6052c3a286af01e1052e01683bf00e707ac0f3939527321a2c01080e10fe629540a589ee805b02e405e868100e600b40f581e7272a07a49cc800f00fa01b435c806a80e7168c32483f70c1a465c43485d124fa158c7e1949a805b02f401687af03aa4e5c9818d030056076407081b1036601cc97e887880e7032c0708629268a117c9be863f0006187a016c0b9017a00b403983bf817a032c148c0cd048f0efc43c40738d0218a40709215001a008c03d808f00d60e5400182e90ba61f5c1c1824707f20eb2016c0bd0d0200b40708833001a0ba4039402d817a1a7c554802d281e0a4234fc0cb017202f434f8849077f0cbc1df48498d3e21e2419c0e107060034a07481b81c221e234fc7b51b9d014e029879123361a7a3c8cec901ea3a320ebc1d70bb603b4674458583ae07cc2c246ad8f2207ac0f381e90d161ab40078fb0902f07ac9c08983222d1f6617c82be8f97203c3e587e081e303c46e6479385c645447d282de8b930be44f2454f8a9e169a2c2cec11d923b1c7628ecb01da13bc7308c392396127c73e45098d023d5c75d8c468807072c2e4836119c103c68f780f10f210efe20191ee83a74a6419a4127833241ba05ec0bd0d0202e4093870b15a1049e05c80bd03a6049c2c485a30b4231140e583bf17ca0a04625412783a602f434086290c92182c316881317ca049c622859703960efe62585c51ef60efc2188c3e824f18a44098be5112e2c1c6078c3f186e031409341d3817a1a040e986490c5a05a452a41d3817202f42c485a30b42311452a829f15ca312a0adc19d02b62b3a0cec1cb0f2504fe00181d2827701f40c040bd817a02e2082c983256d02f60ce80bd020a168c252814a820b02f40ce86810c92184408284a50b220afc17782f91406142408692ff027604fc6fc414ba25e294a082c0cb017a157c0a58585020a0cbc1048a3b0141052e065855f02960cbc357937d14764e54050414b829e472c43c4105817a157c3a28585020a157c05e922b2252052a082c209130604123e6d45504a6419c7b290350aad16166a491c488c7096471e824e888f54ec3ec4127891210c48c240bd833a02f42c485a3225e049c2938c46824f06743408629057e44bc17c8b29024e4f745f183bf010e30f205ec55f05d602f4337810b0bae052e2c88f7301da43b205ec55f019602f419793990b2207847e280f520b502f634086490c160bac3148821102618342af8383263e052c7e88387137e02f408282ef057d0e1e981837d04a5052e0a6814b10f106760ce86810c9218440f0855f0b220afc17782f914f6445c2848cc903d604348318c831e66447c82f419d83c2157c2c4819d03d64e044c191171eee4dfa0cec1e10abe02e42d18acf070e19540ce8f771a5d0e1e2c4844713de1a043148813155e170c2c4838706c22af2065c0cb08c6205c34082250f4e079c2c282eb191d16169ca9399014915469cb91c489b7161449441dd87220e4c012924481971a04898881703ba136c2d18bc10d0244c440b84630196136c2d1864d0c1a184405c87cd05de0be42a88b108f9b23945d3455185c6445c19c833b04d2026c14a8aff1015136e26d8e7b0f99136e3e681dd08c6205c9f38f548197032c3e684630d0244c440b85510b460d7c14b8a69053e136a2a8c81701961f3423182971459)) (q (ReplayFast.packedGroup 6 0x323c0f340f18d0200e40018265056603c46a4811fa38a21e2078c0350d0200e428f8441000609942d180f116b6094c94d86490c1a0acc43c87cd019902866809399014103c601c945501cf1a04159887880e71a0401c82b301ce008c00880cf10f100e65ad80cb0d020cbc19580390b4619243058f5700e6039c024919f041101ce34080cb00720cac2d18649260a0cbc5ad83b106d6175c2d182530aa6028201cc0730071039e5ad868101cd01ce0cc80cb065e1a0401682b316b61ed464787af03ce21cc10486b9197e44ea01cc68105662d6c01c804900e6039e35c8395087244ea039c0cb2606091a024c1e9012220ea01cc19b0332032c1978681005a0acc5ad80350072526c0368c9710e500e65ad80cb00721a2c340832f005a0acc43980cb06560c7c2238193065e2d6c01a930306fa000c1d69463118208f42eb827c80730664065832f0d0200b41598b5b006a4b040ea803900923ab442e8165101d01261aa83fd01b61ea42378e6a8073075401c8ead01b603cc78f403981b603c40af87a91cca11fc11489ec806b047c34080cb0092131415988790656306408f80cb006a1a040168049098a0acc43c831f1cd2066c1978039043e091c13884f500e62d6c40b81e70b92003c03587f280e7039c039411f823e0332039c0db00e63c6a08fc681009213141598039043e00d417581270332180c66a8f3f01cf333c4f440498092459c07388790cbe10ac73b40e781ce052c06640e78d0218a406685f3006a022402491670271012601680350112120c3408629009213040b080e70be6052c08f8139807200d4016813910b2279209cc03903aa00b401a8483027233540e480db0a7e2a0209cc03901960cbc8dc91ef04e21fca08fc0cb007200d401688790f520c7c1978f3d1cd20a1c2e440e78092130401681610ca600d404484830072033407388791042475c8a685cf0bba07543d4902301e321740e487e081cf00b406584830656134c0734049805a00d4044848300921324175810b01b6447c7b540e79df63dac0738fdc809300b401a8089090600e409c80e1242a00846a4808d223e1dfc3f34039806a00b49a280390112120c02484c9019a03c408f81390d5e4ef488f80ef1fb904e6066802d0112120c88f87bc823f00e43db40f18092132401c9345006a1384217802d019a0224241911f1df61d443874049805a00d401c808909064d143eb911f09c236d201cc5d305d204fa01ac039098a3bfc340802d00721314159821f01e204e401a8b5b19a241bc21d84cd03360ff4024842119a600441b48b0c809303341d98ead0b12012201ac31b027203c401c821f0d02032c01684c5056618a427880030ad614649a7831f065e0cac0c986bb07ea0fac4398271019a00d41ae811f07d2045475688b70396135c52e43e9819a39cc27d83e88ad700e427881390d021314159879903ad13c618d813901e200e410f8681005a1314159913b099a03341fe81151d590ff60e5896d258e450218dc13900721314340871d063644ec28f8427199a066c65890d68637032c09c8039043e1a0426282b31d3a330c31687b50c9216bc12341398d0200e426282b3043e049c0cc82310c52000c65a83fb1a3204e466a40f18d0200e426282b30c52173c0018cb501e10ace35791670a3103c60658039019a000c078421f8c5207546a485cf000632d40658afb01c203c679f832b10f100e6340821f063600e407881d480731a0418d870b043e00e427883fd01964e6418e802d0b1a4a6490a86e320363fc41598f1e87fb1a0418d870b043e00e4354802d0dc60ff2278c5cf0b46479a1fec02d0ad6071c42e8ed903f607b477e8ec90b46205c278431b843e00e43548c4106360ff430081151d6518060e3885d03f23b622c6c96d0c02298a2b5ceb3200613ee143885c87fb1aa410f80cb065e15ac43c431b81963524070831b0d0207540da93951882352407085da843f1aa434082e90b1a0ff427d86490c5a4e5410f838326f9087e9a286810c92138430680cb0e1a3104197876729ce087c5698efa8ecf50942a5d397103513ee1fe86a91dfe163432e82e901961a04314863f09f606d42a593950ece0cbc43c883799961a1c30f476798821a041c185da89f71aa42c685d31dfe0ff4065865d268a18a431f8e7f03b200ac9cb80e118820ba418d825504e2176a1fec3fd0b42163477f865d268a18a4065863f1cfe168c9cb921903b200ac3b380e10d52070401c84fa8ecf0e7c7b744fb805a13841d6842f10f2060c41b8e0912d233bc3b387370eb621340b5848309f520de73987e11eb2203a1fec6a91dfe163406586810c921c34306862d232e094c9cb83fd06e2038418d8ab88b1b174c9a280390d52138417486810b1a06d48f385a318821e443d8c271273209423c8cad30fcd1d4622a92d924f116363c8862d0ea21f84024858d101d1d4631682e90ea21ab40e593991c12086a3c8c6810c92162402487510396382477d821b188207e42d093991db51d460168eb30dc711fc241816a80931f849718cb680731aa406586810c520bac26485f3029601246be934500d20cbc01c9397115101260a58681005a1aa426486290be60bac085804906aa0754062816b0906036c78f4355838e072c71f404983aa13c47598ead1cbe31042388eb5084e1ae41aa83530091) (q (ReplayFast.packedGroup 6 0xa42b48e1f000200d401b870b088606d40168c410c52000c0f1883709aa0fbc1bb90d104322012029c1ad228900a6340804b036a00a49cb80e10e16000401b8c41014100a60148001005a032c01b868100961c2c6208035015e0cbc0308ccb2396038490a9167029e0494011808f0fce182402940618196000412340298002032c01480e1048d00a601b804b015e00d4340870b188218a4006940f20ea2c642708790800300dc340804b0e1631040da80350fbe033400185510002050c0a68d0b00522084010907523c647ba000c0610d02012c0da85510e1600dc62080cd000618b4324862904e215a472081e30002033c4a3800f049e0a343bf406181961a0402581b50aa21c2c3a2803718820efc057404b806e00d4016804b00c2168c06b80e702d6213439786e917820a7c75c40e7805a00d401b804b00c2168c06b8c41053e110c06d80e703c20ae437586ef146e1dc475d8ba881cf38cc5d38f63018a1d1477c40d798820224aa88b2480c3032c025863f0b1200dc01a802d0c52018407380f10dc6000c08280d715d203f455a4105958a03f455640d781e200b401a80370096162407380d7156e134c38a40d7805a032c07880370dc600d4979804b0b12039c2d386810a46078407a875f0e5e15042a192c906be070405f80d723de0cbc1fc40f5a1fe5352078c0f1225e03c4065802d006a00dc025858901ce018431f86290dc6000c07a8bd701fb036c0f084311ec633f482940f5805a00dc01a804b0b12039c26984b081e300b401a80370096162407380f1184e134c3c440f1805a00d401b804b0b12039c2e181cb10a6018437180f117b22c7c06d8431102e3d8c847901d239648543c98235253103c60628a8281cf02240b58503089e039c6308bf7039603143e840e7909a0a7c06d81e124c501860258589006e00d40168fd703d2376490a8061011205ac371884d0e6a1d948cc8c6117ee072c1b0925080c300b42418061272e471401a80371bb248547eb81e90143032c43c832f0bb5018601680cb006a00dc6ec92151fae07a402585a7073e21cc19786e31ce9012e01b8035005a032c3408061009602841c38209065203d4073928908360ec41dd8f65048d039e34080cb005a00d401b8061009602841c38209065203d41d983b50696419c12340a198820ddc0f18597219e20148d9932680974e6451d804b03d23f5c1d98c41025101863408037006a0184050804b03d23f5c1d940a1806a00dc03080a101e2039c10440f1a45603c2050c0610d021924306860b05d2174493e926728c64e5405080f5806e00d434092150706023c078d2890be1028601680370dc602840668147098613847b68a050b2225a2030c6810c92183401a8061272a039c2e8855522b63d9407080a080c3032c01a86811bee456c1bc8f6501c20182073d3951a9203848e280a081af012c8fe81e88143032c43c832f26f9014e269812a8097012431685750c9100de01b8053098e1a040cc895305d608c479980350c52000c65a90eb088a012c09d833c80a700dc01a8053242a1abc8b3807b011e111428b4053806e0454016803700a61a040da862d0c92162406681e31fee36b454e4053806e00d4029871d072607748d083911d3a01fc008806d019a035a029c037005a014c039caa7115a2e9a029c0cb006e014c00180cd0c5221e4197832b0a0201cc2a7939526f901ce06580cd006e014c43c819b006a091c68881e880c3079c12340538196033401b803500a6045443c832f06564bf43568de080a7033401b803500a60de40f380cb006a21e4123832f17624df2029c061019a00b49ca805280c3032c0668037005a091c08a827127321a2c45b89e9115a2892029d375101e078406d8f2d1e523c9c6f38daf1e5500e621f82dc806f00e426380cd00e600dc8b38878806f01cc0308039097e131c339865d16b600d401680cb0a2e10e42208053063a485c4c18873006e0822029c0350d020cf48948053006e0282029c681067a44a40508681067a44a40659399085e03342c4863f0b46014c3f0880f0b860f942f240538d020cf401a802d0c523afc10d816d01ce472c343921510660494884929902be38041108053082e0dea073cead068611d42378e7080e7018401c84bf098e19745ad80cb0c52142c03981e7270201240dc94cb076618fc30f407381961abc1484061819600e426380cd097e2d6c01a8681272a039c030832f0a1601cc1da83b3070e00741b58831036501ce9ca81c1019a168c981939706fa03846ed87cb0b090186340802d006a00e4073867300e6018419e40e796b613f427285a326060df435c83ac80c312fc090829b098e0334339866f16b6145c21c8aff2252152c28b8b5b272a03342d186490c22183416d856303ae472c070806101e2039c17c8ef281e30334830880f1e023b2a073c0fd08de37fa039c039098e033490b887880731a04159803901e201cc9cb811e80e701cc34080390a32147c016895301960acc5ad8105024e21cc194831d088e039c07a828f02f6480406640f581960c74194929924ca03340aa8113027200b406580f51b4e39d40f082f908fe2c7a09cccd503de1caa093c681024e039a082c6810072147c2208b5b006a04e4082883f03cd04e606580f100e61a040168003056600d43148873066209242ea4127820a) (ReplayFast.packedGroup 6 0x11d457c40ad8062447410e81bd00fa42440228043048206ac2ad813b278e0772045c03101160424018808b212246043c680411f263e7c0f68f86811700c4020803f0086327c7ce83ed1f3202bc0568f9b09de022a057c0310c52028464f8cdd0082010c2798f7907c20522056c041008619147ca40a1808200fc021808b914e02c440c8121236d0196874882e80630114050803f0272395c09c803f008a02840188e01060e3914056808b177237c40328e53036a11d42388e4b1ca234ec7248101015e38242e89364820300fc0228043020238c2057c03f008a010c71885790ada389c72a853d1c3649d40fa8e3a815b022c018813901423804022803f008638c4048808f020d0286018808b015a1094050810e815b0194018808b027202bc0878c9f023a00fc02183071c5a06cc4439243015906ce021803f193e2ee46f48e350a2638bc23a81b4815b0c1401180ad242235f41e4411d811a4c4a087c03f027206ca057c0310116510c050c13f0272010401f8e0480cb022c2704031811604e408e803105da06e4264808f021a0e240ab4031827204740dc8041007e010c01880fd1bf500c608e803105ae33fc4434031a636043c09c808b023a06e407184c9081600c403e885f08fa248c0ec8f45015d00c608781390116047417686290be6102c050926f1fa60194018820e814300f408784350caa06e426486290be600fc1f380a1110e0b64881906d0c5a18e40f588008373102c022803f00864ba47188211245a395a0a5c16b018a022208ec1390116052c63b803f023a057c12d84251cb221d4062911e8367010c71b414b827200fc08e808b05da0114700814b23ee056470981b3095a394a0d9c041008a00fc0218e57083e393c27988e1126606e44a4414b827206ca08ec14b023906ce01f8045008638c49408e56823b04e4700808b021e0434022803f1c02047470980df01d637c20a5c08b28aa0f3a045c13905da130c0a5811302aa47dc01e81131c02081c01e808b022638041f0945518d606ca103c4c305da044c0aa840b0786197c0d9c4c305da044c0aa808b139612dc8e2861d04b22344950414b8296038c5d6814b01c606cc0eec041008625544458207000906ce02280431b19052e261813905da010401f8043043607740d98dfb24fe37f40a582348367086c0d981dd8082010c47080b102d617148db86251965075e176825704aa47149a541b5913e0bcc43b416590ca46d44174139827201a40b2893303ae135c48e4165808a06d446e899111cd04e609c80690986059410f84c300c601a402080450086077410d8229047a3ea47cc8fa704e636c466f808f045d08f60208043086221ac8db86fd0f8e388446c422980d208a4218823585e621aa114c041008a010c7d48f99003e3eb210fc3ed1bb246f210dc0410086225443285c51b1220ba0eec03b099a077444a80f111610776022804303ba058447341dda352501439041d7808223844a484a7126504e60348165027206cc0da41b98b8a4eb20dac045007e36ac07887210e864ea20d9c1390226052a0b2c0450086229c4a48161a3861dcc3e1935682970104022803f008636ac390920f01e2222c8db88b0827301040228043112a239c8e189910efa237437e8113236e21aa073c13901cd050e48c948108b64b4a09cc00305da04e209fd43f28b60c12073c67f008a00fc02180e719ba48cc6448d55246246fc3788e6c81cf028c073882f0ffe04ac41e413b808a00fc021881d1156255430991272385039e0738138825f00fc0218612824f0d9c43240e785ce049c17380e6824f049c41787ff0257189401f80430c26171c8854127808a00fc02180c5024e200c43286130daa1dac8e1888a82431be4368861281cf0104021880d21d221c2051c0a301ce010401f8121107a04ec41187e28243000423c86290256048441a93110f9d0486090812e82770bac001813987c2396a097c001018a123c1b1412b82561b0c8b68733025e031c9dd412f89c6210a095c041007e030c09a40e78256039c3fd412b92c204ac177804500864f8a095c8610146131c021812b111e1954097826512ae165c0e58d2712c104be095888f014636ec13f81990d060104022803f0086209c0e3822b12021b542fe829d0e86445c6648269127a342424e84aa825746d437c81258ee6010c02291c312c1047e6a88910820b46d443040a3823e041409280a3008a0fc4479412989260002051c0a3008a0fc442140a3808a01046a887470e66028a092c125122d049e37b91b4824b211c45688f882431ce437386d2823f04144a78933123a000423c80411b15041608286810c52047c1f08b19024204943e795610fd10496020803f030e030c09786c30e66256c09b88428243010401f808910461fba08fc16b0d0218a401f883d07c204dc58c87e2820b0114021886112c2041444791b51b321be2082c96101ce1fec175894f000e044c0208045007e010c07893e311da0bbc03481a705be03f600f8e0481e3011401f80431b5643ec8e140e790c22444020803f23fe16ec4b040d792ae47644b040cb8c4e51b2057c069080e49ba050c09f0886174c203406185624312013c02711e24dba025c65722fe1b9c15082b1038e283201bd31b000d00d69308c0701c65272016ccab195a19d2014c2c10003012c340862d0c92))))) (q (q (q (ReplayFast.packedGroup 6 0x2b420fac2e728a1049e0e6812683db187422b41d983b22d2a0eec59d0c5a35820ecc0ff16de07645b181dd0cfe05aca6a87c10ede07b45b5942116b217147f2869c83bb03fc5b781d90b462d8c0ee8b5b091e246c5b5860d0b22465c5ac85c503ea1f0c33b84cd09ae2d9425f8515085e0e120fac77103db3aec5b641dd81fe2dbc0ec8b6302d6134ca6a87c30f8a1a5c3ad81dd08f21a6427c8b59030e21644cb93d915ed07762d186490e1618345b591970b2245aa0eccb691cf62a2a0dec4cf0e1d06ee8bf85fd1b6506e60f08ad0836f16ec4b741b585d6000c79f41b3898a000c13241a385f229da018c0310735010e2e286270862010a0b2d3950f6105860f281eb036e40ba0a4c27704d60cda09fc1e1062d04ee37984a282734904283413385f20a8c311844f09a648dc23d827911fd04be1af86cc825b071c3ed412b9186198c87841278b963972092cc1713a2031c8ca412198a62754a4f8c1a823f1644494411d98b2165c9718c5e821f26dc2ab8c0882130314a1a41078b8e062475041058c6e37941138ffc82031fe406640fd86a60d6c2c340e781ce17b417486810f4e07dc00440f18f4e20aa073c0e705d21a042f687a71c1a3d3c19190de81cf0ba434085ed0f4e245206bc4c10e3502c60f08c60815f400406840ada176158485640a3831605aa050ce7b182d01960b5843117a5016e175808d05fe043419a815302aa23f411b9440808b10c4592404390a6540466d878303f617ba020c6250cad00fe1068b870eae368a01ec8fb1af6455c34b852880772aec4c2805113f500c60188f810f3a00f4018880912aa00ec3ce803d000a1e7402286c1008200fc2e280430e461fda022c79f22aa00c2021c0e311cd00f62dd8913006100ee020803110121e7434986f50d82011401f803b103a00f406887ff101a46d46c98d5110061f2412e8814807b1e7436f81c1295e1ffa01dc5c70f3a1b5c6cf40318062028c417803d100e00fc1194031807a00ec3ff8031008200fc0c280c1025a1b1c384887c807700ec02181c1038e0724022883510a243c43fa88bb0009010e142803f008608ac36887070af500c601e803101461f243ea812b0fc500f602d80a100ca00f40b589330082011401f8d510e9a1b246c98088814300f403280a10efa1b2405180af015a228a057c03d01421dec3a580af0ed6010402284a90bee16ec3d640a1807a011402180a1238602be02080451272474c49540a1808a010c3a180a1238616a44aa40a18e9a1bf43a1803b0cfe000c051804100864e7c45891b711160b9442288e7015e242a032c031008a010c03287490ee6470c3fb4065807a00c43f68041008a474c3f4405b807a00c4051805b0faa01943f6405b807a0104022805b1ab61afc3a18db9108e23e406394da80b700f40518041008a00fc41788a31b721d343648d93113100f601e805b008a010c8e1877d0dfa02c4051816480b7028c01e8031008200fc02187f7111622c48db86fb0d8e1c8c002403d807600c400182e5007a016c05080b1129212fc1f09450816301140218160815b010401f81850265028605685bb01e202843ee40ad8fee239c6ad8d4d2351028602280431ab61b1436487730159016e01e82e5014622c444a80a30b7e00ec0018045007e010c8e180f10ef6229c392867f097e36a41f18f57085e22f445585150a4a38aa01ec0a3008a010c01e88b10b76470c3b9837f105d00f601d84c10062000c17285d328a200f430c845b0142252449584d300b50286022804323861dac2dd92ef278e1eb4177862512864d0c481403d807a133401d84c100060b942e994510062016e02280430142383c8e1403d80761304018800305ca174ca2884b5096e045c02d803d01431fdc4a48d5b0d7e43fc33b405b898212dc08b84b50076000c17285d328a200f44a484d3125500f61e284c105ca174c01e8045008616ec8e193e30eea1dac17787831286019c050837100b61024957842f0422523c2f740a1807600c400182e50ba6514403380a3007e02842048375175a1eb2050c42f03463bc42f7830f1c2d00ee4b08045008616ec8a9862710c100c605086d1006200ec41385c71af62442050c0310076209c051812f116900ee020803f008602c40508113007637ec07e8e00807700c405880a3014225849cf87730f8622d40318bf900750286018893d014204943a440b18062223c08286f90ee602c447680e301ad02c60188105241e2444057c625220102860188041008a047a018c0a301ce00c2045c5cd0389019617a8041008a36e437992dc806300c4003808b0062011401f804306060284032880305ea41c47228289211209a492b40a180822194453922f0dfa1f1c7cb889e8117010404584cd01422194917924b1f210286018808b099a028408081268143010402180ae8117010c04580a100ca219418182f520e5019601880a1008602c4020886f00c904061798100816301040218807015f21bc40140a18062028440c84d310210286050840d09a621da050c0a10082010c16786f90ee61b4437e80af016104060208043059e1be4368803f0c2502c601f80430c2622c2057c04500861704056c5b70bea195a050c031036a134c050408b811600c4314803f24660424a2c911d027e023408884b3037618b406f8421015a39647238e4d1bea) (ReplayFast.packedGroup 6 0x5dc0fa815d034618ac0ea81e30ade04520f1c62b03aa078a0fac1770aea15e46df415d82ee05746d0856f1b4905760d18177005a07d42b78051075e057408a41f58442068c2af802d0c5607d41138d9716021c643508d1503f2326c0298d1c844f18a41608d7e83eb05740f1c1f91a39068e03a81e31abd05de03a81ff005a01442c48d790af20ebc03a817702bb00cc0ae40b78b161652016c02d016e01d40ff817783fa3432069c075053201d40fc81ef1a4902de069807502ee068c1d480b6834705dc9ef81f482ef034c016862b0c5243e468d40d3805a068c028807501a60e9405b40d381a605dc02883b100ea07e40f78d250ade35e20bbc02d02ee18ac314839f0b5507d603a80b681a700b403a80d30c5618a42d2417780ea034a08ac1f91a35040674581d4819335d40f98d42805b078c03a862b0c52357c0808d830b560ea46c0802d03e60022016c66b0cda198433480c901e600b2080c07503fe357a064c02f02b902ae07f887e80eb02ac03a8101065e0322080c09b19f501d60558101013618a416180751b090406314832f03e902ae31482c10156045206bc2c11d2502ae67c866b0cda198433480d701de05dc01680ab020107d60cc848d0929078e31482c0822b045467c41a38c520b0468740d781ae331208ac66b0cda198433480ef01d600b438b8cc4819319ac315866d0cc218a433480cd0191035e0758cf881932ecc016403f891200fa05cc0c313ed01ce17a829f089e0ab436e86e50d4a1cdc233405181ae01cc02882330d7a078c73d80b9153a032408a84bf098e2a844ba84d7258d045608a80c900a208cc54381a303ea29dc3f2869b0f8e4d5a0d1ca8712ea06142ae84e2822b08cc064867f00a218a432181a314ee0a8c242890f0dd62a843988b1902290596269844a807f134401f4133831604249a340c9846604a47428b510192078c05c84d30c46170c59a40c980a208cc0b290f103823a14064899503b22a1c89685bb16ad032674281d91d0a2a1c5a8813304a6078c2e18259053e03248b682688193096c17386270e8e1ddc0648b4f08a2089ca0692ab0d1e0bbc1db80f90ebe0b7c0e5820316ae15142c7835f0a3a2d22064c2e701922d5a134c25b0ec615240e584610561096e2928b5684b3189c50791432961094e7428a870c4e0594028823321e2070412991e482673a14543816500a208cc57a813303c643c40e0885304a7171c2e28a0f01c62d22099ce8515ea2d4409980b8844f1894268825a841f1d74381950682cb094c06b8aa701ae02e45e0820f16a90456271897481af4cec06b9161044d035e134816501ae2e6c08a40d784661c7c0f18269000a05944d4800108f2096417486810c52000c0d980d717862ef45d484d1018e22bc33b42699e320a7c13486eb0eda2e4c75d8b5684d3189c15f9161286d059612c82ed0abe01440b2826904f250dc15f427983c2157c2eb85bb1d76351c3a9426980a2096411986290d022c6413480051542000c409933b1ec22a6a134c627046618a4028868116320964001881304d22e6c9e5426997522e3c7b08ba084bb157c3dc425b88a21de212cce852676096495389e884b309642c8825b0c4e4cf212dca250466000402886290172124c426884b0e7227fc3738655196a259a12cca87094a283a12ac1e1044a191c7664253825208ca0fac65503e901461298051150e19c433786630cb609540f18f5727de27a212ac25300a2504c31185b92339094e02882551cf6078c33886630cb619bc7ab8253141d09562dc823484a716e40e2424b9472292c3e341718a4a1592038c0db26ae3a0c899405180a2174412581e280a30144038824b03c628bc252829f1ada2f2c36e86e9046602e40b880db23461aca125ce7b00e30014028c0510d620be43e086ed0495014602880710b2201ce03980b880e301442c482330ce219bc331865b0b72165c0f18f570b9e14b41298071033205c430291e306f214aa038c00700e1094e2dc81158466000423c80b9022a22cca9e8a9c80e329dc0e289fe80a3094c0f185cf0ce2198c32d866f1eae08cc12a89e914ee2a6c14389290f0a1e043b790ff1d7619dc33c8aa7099a0bbc2ce825912ea4cf40288d7300e2326212cc5cf0ce2198c32d866f1eae4174003851b1a260cf212ac25303c6173c33886630cb619bc7ab82550dbe35b46f98a2284ab094c0f186710cc6196c3378f570b721e0c49493cb1449094e12985d3128e4c943b0878312524b8c4f442538466000423c82530bfa0a7c54d88571539094e33785b925c62a6c12a8253099a457c1ea8dde84ab378c493425395360edc1dc8aa1096a11346f185bc846708cc2cd8cd70466094c404825503c62e6c0d980fe84a708cc12982558b3632e466b425384a6078c11990ef1786166c66b8b9b01c626a41178ba884a72024119c233155508d631383bc846708cc4d58bab046a52ec05c42478eee1f04a5a938c846708cc3b48baa84831a0c11ec0030d5508de17c82cd29a108d62e1850f03c508ce2dd8bce845f166c243949f1b0d076e6ea81da8457171c2dd8a0a8453131c97642278eda3aea111c01d01d21adc22441058c6e04141118e38843f0754185421d8b3629ac66b421b82d6212c206420f89a61b3a059c5d90165081e2d1891a83f7312c0fd8ad1181e031482541fb853e)) (q (ReplayFast.packedGroup 6 0x17149e58aca80cb00cc0008479014208640328b24814305ac5f585c527960222038c07116e20764050821916f10286038803300e600bc103860b112e285c0388169151d01ce01980a1091e00040388a8f16b62df48978072814300b40398033005e0404000868108f202845658089223e2afc42c80db089e29f423b88410e7a389455840a180660404000847900e60a7c0508c09018a24ea050c02d053e00cc340802f0142134c43a80c5043621042018bea814300cc0008479014205ac06d81a881435584050410180e601c4547807116e22de4269807103962bbc5bf407380e200cc5bd8c350002123c6278c172ac22b62038c05100e201cc56c8033157e0bd41868acb01b64cbc37f808880e7170ca59407180e2071c17d8071820201c4527807105ea0a7c8be86eb146e290a038c073005a00cc33f802f1eea01c46e3823480e301c461a4073806600bc080867f047a290c0628073149d040608082f5231a01d4380410182d61b4c03a86dc8193071c1428627040100ce06480ff006503260198809019200cc2cd86350f3e040431094a10f290406019802f01c603440e0859b02122e5408041098066166c31a879b21fe1e8c34b802f000a2ac418889250cf2384404441018066166c2e8802f020200b41758683033232d44a68b36820300cc2cd86350f3643fc3d18697005e038c06881d1039e17440808beb162a237c5f885930b7619e42f48bef05de042439d41018066166c31a879b21fe00bc07180d103a2073c2e88101126a314c27f85930cf2314417780510213159c48441018066166c31a87a30d2e0c42064c033005e0bac06486830332166c4a68c568193032452e80331f021e7436f8d6d15b1032662780331f02166c3d1879b0d2e43fc019802f18ae16ec18889250cf217a433b8bed00af09fc177842f099a3ee2019cadf023a00b402b802f019200cc5f985d10caa040465a8c55086200d408485e90f0243fca6a8c3a821300b402b802f0192174432a8101196a31542c8804f00a2209461d812f183904067428b80819300cc5f985c5005a2ce456f8a9700ae1744017803317e60f5c5c0804318aa131c0018f0280af29840b48ade806700cc62c805706de014202bcc5f005e00cc62c925d01c629842e380570a42186c29785310a22307459c8625040a4ad202bc02d006631642e785550b1200bc0718a6100ae19540038cb51702252c3c08075a1fe4d5a02bcb39005e00cc62c80e314c2317c1168ade8067165c017803314c2049c56f405585ce063ca2540338502317a017c0750c42040402b8033238e070408182b1005e2f4a019c0c900ea0154028803313a226dc52b942109160edc4e98d6713a900ce080942f00650406019807512f62afc0c2848b0e0903264048074806700cc03a90ef16fd01d602880550066040424780750212043c547811516f6168c1cb8a11019104560848033021e2a3c0608075142e014402a810116b62df40e68e9a821f043c084c07512d600cc9f7899a80eb014402a810100661bfc08489d11336170c311807507ae263203ac101021200cc02a805116b6274c37f89d10b1619fc03a89af112626da084c03302122a3c087c18518f50426019805500a21bfc33f8e7b02122dec12585c5166601d45f64109a85e0322080c03313ae2e04a178ade81eb16ec0dd405582120154044803316f203d4627924d21e903d60198b79011203d4a578d6d0382296c32c8c5302ce314207ac03316f21b7c381924d247d015608081090066043c31381151cf605a45bd8a1701ea2df402a8b7f22c21db207ac0330cb207045b894af01ea1b7208ac29f03120bd418981ef0d29043e0198a8f223e2dca084c033152e040407f8c5f170231542dd820e820300cc742899a81a711e40dd40c980661da40ec4075805a0e3a02bc0c1018a26da019c057006601d462c8e7b15bd01d6019805715be275c03a8a610b8e1da460e40758066015c56f89d700ea00cc02b80c917e61714a9e8ade819300cc02b8adf13ae01d40d98c55183a531461d4075818e307202bc05700ea034c4bd8abf019206cc117808881a7034c064c59b0191034e03a80570366166c66b85bb024103268e381c119ae17149518ab080eb166c03a85c700662a5c581407593e2040c52140579012166c56c829f024900ce0288001091e00cc08788ad00ea0884000848f0066043c4f584791866270c14f81371fd64b8485986e507ba1cdc02b84670d46114c38985c306c901d6000848f006611e408789eb00ea0324227882c806700cc4bd40c9959630cc4e18c090212519203ad11f10ea22b40b48a4e806700042478abf011202e4565402f8dce28a2016c02f0192040401680d3034618ac9cb855f0c5207fc0f98d391a86002469085ab0aa20b0c65180f301de03a469e8cf1197a0e9c1d0831f229634c46998d2d1a7e103c580816d126100be080802d00ea18ac314811503aa06bc92f82211a3e00cc017815d1ad634946458d63195207dc68a83db1aea27e40288d6501e60e846b7415d822a06bc68f802f006618ac0ea822124be0324080802d0c5207fc0f98d39190a34c46518d431a2a0f6c2d589f91a6603cc2b683a11b6d045608080d28193040403a862b0c52169440f80c8820301d4315862902ba169440f81eb1aea045403a862b0cda19a40d6810082bb) (q (ReplayFast.packedGroup 6 0x116c017435d88ba00ba1aac4c3005d0d4625f802e866b194c017416184ee058201cc2e30071016e0c7805a858b0b14223431185ce0d42182c5970b310bfe188833483c7189499641b38c2e078a0b8c1b3007e040c99a90c505fe0b0c6ac817085ff06cc01f8103218a4cd43cb8d590ba622441db90f7211635142364207973e1b8484d41b383660bfc08182e50586174416d8355040e463c0174207840e0a6c18293e885ff0bfc3298299218a446c1b184bf04ca0d721b1c1b305860d5688d8291218a0224218835505b50bfe148911b03660b0c0178299218a35ec3d987730e960bfa1aec3d705350bfe8628103171a015c163911283670cdc0d982fe868748ec16d42ff805e431488d932d05b506ce0d9829b218a0bfc88d875d0f06467459a82f3099a0a6491084150b120c142f543378522022486294f10f7e535416d403d8686040c19b829922360a441438437007a00fc16185cf221a4cf499f81c10b124c64027435b8206446c26885bb16690d5ea5a8f8886ab11ec8f643538ae237e407781fd24b50d461539314838713442344069807e349c0348adc82230444017401f803e070a01fc01f007d087e00f821e8077007c01d404b803e012a13ac01f04e90d3600f8b08809f007c027434b803e273a1a4c01f175d0d0e00f904c866f007c9a04335803e23ba199c01f25750cc600f8b2e8653007c5e2431b803e523218cc01f243d0c5e00f8fee862b007c4334311803e0d22187c01f25cd0c2e00f90a6860f007c52f4305803e1242181c01f2a350bfe00f886285f7007c3fe42ed803e304a16dc01f15a90b3e00f8b04859b007c5ee42c9803e28fa161c01f15750ae600f8be88567007c5b042b1803e2fea156c01f13650a8600f89da853b007c4b8429b803e2a6214cc01f15090a4600f8ac8850b007c5264281803e299a13ec01f144109e600f882884d3007c506425b803e2c8a12cc01f1339094e00f8992847f007c52c422b803e27ea10ec01f1309083600f89cc836f007c4e041b5803e301a0d3c0c52559058e00f816327b200fa081c01f000a0a7c6269429186100d600f803481ff49cc5a685dc81a3173c1b6834c815f272c017407184e2079c4c1933880c30a1c1458a1c806f43cc028401f803e00dc87780510a5a02bc1f981c125b6001201bc59b0c6a1e7401b862122c2040c00240378b36188431a879d00e2166c01b86350f461a5c3b8816b003e0184071831117b24ec45ed40618b3618d43d187710bae166c31880cd05823bac40793b1196d00de01b80fe80af0ee488385f90b6100de02b80370b3618d43ce86df00c2335c11590c5134a06dca22406180ae007c2cd865505c63cfc8b14057806e166c31a879d0dbe007c07f81b301a207041998cd700c2431406389b0806f00dc01980fe806f4bdc00f81b501fd007e00f859b0c6a1e74877880913ba202461480050e6220241648c46803f03fc2cd863100a2007c01992f908760b049bc849712a1007e10e88090b3618d43d2875b0f3a00dc631801f005e13446148809090e08345ff401f901200dc07f8c6304a62d0c02b82ef1992007c30e8c6d24063bd202bc809214a311a01bc59b0c6a1e6c87f8259005e015c12d401f8226098466481a7006e510430e86110c36007c3bf8ef501ca03f432f8ded18d5015e2cd86350f3643fc3d186970cee1b642dd85e90cf2015c11f425b901219dc33c84cd05de17fc78942598b3618d43cd90ff0f461a5c3ce877501fe0bac404863104b219dc2dd86d90bd219e4266827f085e0bbc78991a71f7200dc3318bf5254a3a2a12cc59b0c6a2e143cd423f901208fa129c59b0c6a1e6c87f88091f2e311a126c2e71baa329a106c4870419083e107802e848312d40174237a45648746214033848200ca0e1cb23255a2b22019c051006607c40e140338006014426381150492346412281f100664d8411b8d191f9606647b280a700d23df211bc051058207c624780008243166c2cb803e80d307048e3803f03964fea01fc03f13be30ac9308f0f189100fe01f8e85171100fe1298069024200fc0f88aec807f048401f8c6480d30484632853500d107c65a2824d247209643724121898e06640198c070d0608dc090805b18b62bb414f82ef1ea619e43e1869703861a0c4ac827f051e0c741228b4d0bd607c480c4237968a0bac0cc8aed098e08da12cc737240901a66008431164a312201fc4ed035213244ac803f00d200bc02a811304c21fc46f68093064e0f0c0d3403f98561a3401f89de84a72bb463881c514d909360628c2a847f166c24083f317c610c411f424b8ba6131408a423d8ad215cc0504233a152428c24f8fa0845f19bc972422d96ea16ec54693cb03b1089e7fc8b76805b00b4126421b805a2ed210cc02d06ad085e01683d0802b00b400a420f805a2c62103c02d1ebd0806016853683eb00b47e641eb805a3c520f1c02d1d0d07360168318835f00b465a41a9805a17ca0d1c02d062906160168ddc82ef00b49d0416d805a4b520b3c02d042d05760169358826f00b442a4127805a494a092c02d252904860168d9c823b00b41984115805a3c0a087c02d0d4d04260168350820300b433a40a1805a187a039ca79131203144b940719c2a1d72032c4c1005d00ce01686831ee900be0288033005e01cc03884050002123c0328c0917be) (ReplayFast.packedGroup 6 0x446c03a910080b7149c9eb91f8809b094c063825a806b002c08180570076004c88d804d01f2044c01a85ad08a2022a026c00b0cde004c126804d00b60a4c0a282e7000e08a402b805d020616e415e84571ffa186c15382a507220d244418d7b0ab24bac83d87730d2e162474a804e809b004c005800700ae01740cc804d01524d32026c013000e00a401d80f902260a5c1a1403582d20b0a005c04d001600d432a8013000e06bc31287ad21fe4d5c8a38226802f022416d801728f9016e02d80ae80bb01ec0c8810d1259016e02d80570026175202dc655035e017202bc6630026058a01dc013007609f40a293e88077015c057823108f2004c34181630592040c01d8cc1047d015e0098279015e131c341805b00ae0bf4460805080af10bc00980af0d06058c16481030caa06bc2dc819905ce0cf413f809f125a03e408985ef0f061a4c3ba805680ab11540de400b80260a14026800b009e047c3c090ff0cee135c176400b80a2195405781af03b2004c14285c700160b9c0a88567104a0dcc47880c905210136089804c8017195400581af000d013632a835500aa013403b8081010602140058115035e139a02ac01305ce015430c861b0c1a049202ac0af017e195417383550202004c02a811506ea141430e815505ba45443d589a3012e4c8400988890caa06bc00981450e9e401a02ac0af017e19540d782e706aa04040098131005e2a2428281551bae04d48a8805511e201f41b5806e826b0b9c9d9916906d6234c4754131815e02fc1aa801305ce18741b191510f5654541e5821516be45a4463803f02aa06ac2ad40bf8caa06bc1738355011e0da40f6802e815f004c0034063831e276202ec1510027040c0b880130f1600fa013d3af06e9004e01380130206038c01a82e702e2174405f83b90c4e1e543d987ad22da1d2c3b585b1222617e42fd8203220e0aac07c81c105be493c1e6405585ce1e1c16f40278026002c081803505ce19540898355015e3d5c266868506ce0da42828dd702aa017404982110622454416f80270c3a1844990827706ea0edc07e88f5009d004e17386550066004c0898355015e3d5ca29805508460dd430e836306ba0b747ec8027064e0c94031846280ab02bc0198355022609843f8945305ce024c01c843f0cbe015430e861b054e0a9416f8dd704760dd4482880a802700cc5c8803301c605c408182e7002618448328051026a0d7c09f81bf060e050c09883b905de0c0c09d867a827f040c0278527250a189c158843d059904d602885d1104a18ba009c0130066040c0719285056204862688591027d004e019810301c617440278135039e07440908329104a159c2cf835f06f2050c1dc801306064382009c59f104a14b40098fbf02620c448d5830882870ac416686cd0571048601980e302061744090882506be050c1588633164a0ae20a1c30707720f7c39087430606128a090c03301c6110c0904135809e00cc07185d121e6110c194812185824f0424c90b0815f0d5408982e7022a02bc017804d0c320d6409a40dda71a00fc01a85b30a4e013c2da83b70a420b9c089835502420dd430e836306ba419406e81358ba2009c7ec84130ab5037617381130c3a454416e827320ca183c00387ab11120da446385dd01ba181a090c115076e00d42da4111847209fc2dd81110bd61e0ca808170822b044c1aa83768223162498c812081af0cd41a88114817f0b340f182b8813302fc2d2881f0132092c2eb8dc0817f00fc18c8099009e00a41fb8170813300a401f804f069616940ea8e9b04560a1c802805103e2207c94c80290696087c75b832f0e2e3eda01dc099007602fc14e8169043902fe17183510332044c054815481331a0c0c981d28077048c1718335005200ec79f82c103aa0d2c0668ea88077048c04c803b0132048c1a881850b7200a434180d7017e03e409a86c92236195a06bc4cd05b64b1c14840998052026205fc35106ee09d40a18de10a35026618d953c805300a402881f1062d00ae73d803e8053000c05f802900661a0c0cc84c705d6346428d80991e6606bc04e83fb00de4c8c007802b03e2191c68991e3041100ae34184c7033200a428d80bf1a3200cc0d783fb2646026403782eb191a054c02892d7239637e4015803f19ca164402740a985d606642638683058225448e4809c805702fc07780e90e5214f47834029817e066426382eb02a63464341802900fa01fc04b81811f1d00a605f8199098e0bac0a980a90052472c06b402985d6066468c84c70d0600a4001809c805307c42638029033223a446280331a321a0c18e86470c82000c0d7802b0412260c0ae82770366186410c94168057075401585cf00dd02a605f80290332131c175815302f600cc3418951067a472c9158295000609ac0d78c5b0c8e19040548383095e04440d883530a9a07520d8c0bf0332028415481b106a50e4614881c7050902a60bd8383022500a601480a8813b0d040808097049202721c7c03f039605c41a5438989060592045c291050a022c166438782e208ac17a82ca870b126c2654383893613aa1bdc49b08bd0de624d83ce805f12dc0174377897200ba1bac4bb005d0dc625e802e86df0f0c0174117822e00ba1b6c3c7005d0dae1e2802e86d31374017436789be00ba08cc119005d044e089802e86c7)))) (q (q (ReplayFast.packedGroup 6 0x4d941cc85830416505a018c16b018a07ec37180f518cd00ae005862d0b3a230c81090c0804f42e485e847122ed007e85590b5176e42bc6918e42802f028c0ec4013811a464a005c013003e002c01e822a801700d4009829100160b0c00f82db089e08ac143911b002e01a48d88027254e070418787330052013c235805106be4baa005c01305b60a4404f800b1e1e0872013c013066d007e0b88013802600cc01d8027009a007a013c03b0026189c04f86570dce009c0b595350541009e313809f0cae1b9c3ae87bf0f06005c01882e3007600ac14f94d505fe0bb459a80c709a20abc0e08026806300fc01d8627013e0a048ef8030807f027c0e2403b802e00a404f953c8067004c04f8317255900c60098285069a256c11f4013806600ec0188013018a096a019c017007600c4019809f10a60e3c07180c502d6010c166403b802e00c40198013003f027c9568067003d00c60188035806a0142018c031002e00a401d816904d100ee313809f13c20a0447f823e8063446c04f804a802f00fc00b803b04b20a6c18a8625013e195c373829725e209f404282ce802f027c01d8041007e005c0188625070d00c631281030cae1bf48b087bf0ed2040c12982ad05e641ac0cb92ef0cfa03e403283b70105005e0428145007e189404f8103007645843df8783008217ac2c4805100ae005c10682ad29aa508486d8332802f00fc3128103010a45843c187bf013e015c0a285ef0bd601442c487030082005c15c94d5247e0bdc0184057810a054200bc03b013e436c70581c1225a005a01fc041020600ec0ec81b7059a015c042828528ea00fc88d8459020e162402890db02d5010602081d900ae02141428289007606dc88d83911cf1015e0ec830b2061010602085470205010602b809f00760b3c12c808504fa010436d812d0535015e04f803b0c4a1e548b6805704b24bc414d4057813e0f5a018c67709b200c439384328017015c005403b80ee00ec02e809f00fa00ec31393ef0206002c02b82e7056608b46bd918f233a1dcc089920901b901f69f781d880ef02ac02e8627013e467202ec07705320a6c005805700ba0b0a03bc1710536446c17882cb0455005e044911b013e08740c4801680eb02ec1bd406f85d60d540804069845639e410e4067866206ea031c5d10c320d744df834e80bf3c740748ea880b301fc03e807705d6018c02f40399d1606b4786403789ae07ea015c0130542040c028820d29aa1efc3b0802b007e0d6c00982fb004e0704961402ba9aa1f043b785d11d76013c412812f036d009e042802700f6023c08b80390c3a00ac1a88367005d00ae0428027022e01ec047803902e201bc0154027810a0b94013828d05fa084401b8250804f009c02c806706a2021434180d7006e01a4049837504820b5c1b4824f119a01d2049c08506a200a43418013076e024c170824f023214343dd851b063e1a440524093810a19541a88265020600fc01481710406354c9e8877680d3009c02c80850caa0d44132809905ca092c009860f0c3201a48dd826f28f6432c8a84069810a009c06b805900ce00dc1a88683005201a48ee9225118a107c1bb851b063e1d54052406981ae00dc32a835104ca0264341824b00d2024c0cd807585820f62034c6190c1e0d44009807f06d20ddc16b824f00da003c3bf85870afe0e2c2d54067810a19541a8826501321a0c06b828f04720da488b8ce30a3603fc21c841b083216ac714824080b3021432a835104ca0264125861d0c22186c02c828f03d60da412091bb28f6161a02cc6110c3a021432a835104ca026406b824b0026043c01b87eb00d20dd48dd80fc806f0b04621402782e202141728037004e019c0da806f015e0164337809480b31954172808502e200dc01380670c3601bc05488f10c2218740878075015e19bc117825100b20b6404980e506e102be0428171006e009c03381b500de187403a80ae815300fc0da81030c22187414781eb00ea02bc337809501521624236837e8153186c308857f085220e204ac03f0206013c91a837e80eb00fc08183b7112101a61ba8c6b005d009e013806900ea06d2013c011006e18740428013016e01d4013809300da0db4054824e804f02148ee81030c36184430e801305ca19540da806f007e009c786824f012a0cf43f58375005e0edca3d84cd11ea05dc02740278c3a080c16c8026816f0b94337866500ca08bc911806d05a6025498640698022021401b817100de01d401f81030c3a004c172828f06da02bc33792230406044405b8068815f189c6c8824080eb00dc15386110c3a021417286550ba60194033801106d60dd412082d904a2047414781eb00ea0894027406780ca068c2e982a70c3a0b94478828300ce0a3c12b836f01530b641ba406f8c3601bc068934311e101be081861b054a0a9c1e0832924fa16240b88627211500de0b8806f0056174401b406f8206004c172804f0a4e02a4057803f00de1744172858900a2499c70592fb06e6220c911811904060b74a1d88da80df174408185bb0c4e17ac13f8251040601ba057c04f0a4e507c12340a98f061e043ba90ff06ad022e3968432810b05c4081808b010a027e2dd8102811707642dd8234810b004c0b88769046a0962041c4cd06ed020614f831280eb0244087853280df013c99f810280bb) (q (ReplayFast.packedGroup 6 0x11600580e7000600540008681008a01bc02690bd046e1a22026c00b06aa00542f086af0c1e17b4266824108420cb45db81fa808b00540cc8b91217a0114268840c808b134401bc00b000a000423c814b1fe605aa00cc00b05d600540cc8681006e3f2400080190752039c2f08045027a4c1482e8236806f002c000801907520054022813d0eaa1784307818f033234143578003073a15f41758681042e175c12087a7263a0cb401b40458016000400c83a30752178430680450cde155426482eb002a06643408fc90832107c7bf8fd7028e0d540c78d050d5e0e742be842f030608cc026832d251e4c7402f80591fda14f4819405980160014313800108f2489ca70404d8016006400a819906aa051c0c78d050d5e15f401b931c808b002c00080190752178400a81990afa0bac3409305008a3f24027840507f6055c4f181db01e10116005800100320ea42f0860f002a063c0cc8d05005e0bac34093050c221abc1ce857d0122107c02682dd008a055c4f181e5065a00dc8f4404d8016000400c83a90afa00540c78ce302c22452022c00b05d61a0490e8339049208da00cc00b002a0664094401580a2002c00a804505d615f4340833b068209b414a8097029e278c93587a100b90056005804505d61a040018015013a480200ac00b05d61a0407385a3000218f4001857d06760064749817d0029006600581f106aa2e4400082eb0d02039c1d483a70742088419d812324d6053400c800b03e22e4400083a70b460c340268d411efa13cc0c6841102d65384365836101150116005857d05d61a0419d800100b2195408982d505ae019c073863d0b4601140a0930300ea0802022c00b0002019c17586810682039c1d483a1067605e47c1828f03e201640898b910caa15f4022809d0bae0564216945506f1019e005805903e2001a02cc00b0d020bac19d91d106810116005868105d60cec1a0826d0992013c028857d080a01148e58295043601644f1805da23200240f780a6808b002c175868106760d04136804f231501060058681041d00160058041008a2ab4002805d00a101362c483a900990116005800500a207c4044803f800211e4022400580160104557805103e20224002803f03f6015e2938086807f002c01f835f00a22af40208aaf06c22b3c00281f10b8a1894412853b0ba207044f78287251625e4003913d14f500fe005805103e202240208aaf0862171455e800108f2019c01f839d0746376403b9215159e165c8ea8f5d0eae03ac180403f8016000402881f101120104557843100ce015c2be862d000601cc1cc8321021201dc1dd81f5159e0df40708e6f0b2e179c01f40778016000402881f101120104557843100ce015c190862d00062af423c85c50a5a550c05040738016000402881f101120104557843100ce015c55e8479040e25e48668597159e209429d85d12122001400389ef20ee081453d4067801611e41d383a914c9015e00581fb0b2201440f8808900822abc21880010372015c40b87d914f5015e82a83a3209d0106028800b03e2022402b8041080a2eb400291610f7e535202bc00b00821a040f881a9080a013c0028acf14f610dc4f7404f8d3e002a020c00b0002010402880cd00ae013c2d18e0b272a019c55e897903f6030c034c59104a9019e00581f10112019c4bb8ac5030e164406d81e11f8a1abc7984067801601760f88740809f002c0f8804f0111015e005805103e202240209421009f2b3c56180b912fd01060058051019a07c4044800108f2170c027804100ae030c6568305158e27bc3eb868d00c9015e005857d03e202244bc91b31301010600580010c8e07c404480cd0a7211e42cb804112f2113c02b84cd22ce459439f8759109e13e202bc00b0002191c0668057030637e400589790002191c001864103e20224070921519964e5c046810f09a6409202bc00b0002191c001864100ae038490a8ccb0d5e4e5c046810f0ae1015e005897901b6000432381f10112134c7b8404181860102027c05100162af44bb800103e202240c385c30c4611e4a3e404d80160cfc768864701d63d9a025c00b0002191c00e8e9103ee2cb4746401d80160004323832f23ae097c00e4041801613b406680010c8e165c02081871d3e0cbc8eb86af04be088a020c187007f002c00086471d3e0cbc46a403d8016000c00081cd023a190ca3188210656124c066803d007e010420681871d21010601f82c5019a0074020804b03fe2352025d39503aa35240d688831049010600e82711dba3b5c76781fd058e3a9c7408d49235a046a01fc03d00e6217415182f91fc2077c15a86eb0d361b7c3e389a5011248dc284403d807a01cc42e82a305f23f840ef82b50dd61a6c36f87c7134a524c044403d807a02244b9885912f100f6066829f25be1b74374803d136a3ac40ef801c807b002c96f86e50e6e1b74374829f019a000423c8467089e262c00e81df05f20ad201dc00b01b60a7c00084790d02031451b86b50dd603dc64082b6806b0cd42dc806e80631644018803b03f6120c01a8165152900d61c480348077002c2c480510b2e21ec019847900762a4c1c48ace8077165c01d822d0266303201dc165006b55840ec40318016162404485910b2e01440b580c5006221ec23c803301ea318a019c00b0c5a192c331887b0a5a) (ReplayFast.packedGroup 6 0x41403a90a08063189431380048003000401840178002005a057c001114902ae00083cc80c3000403040a9800202ca005c12b0015029e00081d6814b000450a40a3800248f204fc00123e502760008a1a813300049c24097800241a204ac0012485024e4b2800a8117230c0054087800213da042c0012481020e0008af880fb000468340798002228203bc001113501d6000888c80e700044f3406f80023d6a034d42b0015019e9b2800a80cb1944005406390f6002a02fc48f00150176898800a80b719fc00540598c7a002a02bc63b00150156316800a809f00045c1404d80020762025c0010349011600081a08087000454a40418b42002a01fc001052500f62d1800a8077192c00540378c9e002a01ac64d001500b60008a7480530004539402580020aea00fc00102710076000822c800b00144bb401986a2145200ac001003a3f3c00a923d270a006483f401d81de3b443a28ee2803354440fc825f202100560058015091e014200ad0b101e63b8c3a280ed1e91001e01288f104264622002c00103b2001400380fb02d5001e00380010c46076417a9094800f002c00081d905ea001c56181dd057e2b12003c001285e0762002c00103b20a2c3e98abc8003002c0018001005a1a0417584650052001400385d1003240dc1aa801f02d600545ed812117b100560058003000200b434082eb08ca00a400280070ba2006481b8355003e05ac2188055003a3042002c00b00060004016868105d6119400f802902d6001400a8b13164205a42188a01206e17441aa801900aa007694281fa802b002c002801f00060004016868105d611947f1885303820dfc3b88169002a2f6c5198ebb0cb22f6200ac01f005205ac02180048003002c01480010926002c01a801f000a007406089ad005200b42e7803d00ca0a7c0b580150002191c3139197006e00ea00ec00b000a0a7c01a8015005a007c014816b0002191c313801d135a173c01e806500a2465c4da80378a42128200ec00b006a0054066802d003e00a40b580010c8e00140c3855700a22f44705801d00963a7a01ac5c5000a00dc01a953c806f0f4c01685d1003200fc005802905d2000400a864700061a040168f57070a174400c80cd003e0014650890d185a018c01b403f8016007c014816b08621714002800108f2032c02b89bc805b00b4005803f003e00a40b580050d02303442c8557163a06a44dd403f803e00fc002802917ae05ac0e58bd10082134c577929c807f00b401f801f181900fe005801f005200fc0b5404181b6002c2cb8005039600a400a80010c8e01042a8939701c23d9c7eb8df904be0cbc1114041801600a400a80010c8e407c7908dd9242900f60058001002a191c01e40378016000400a80030c82157c2c8813704a9007e00280c5003d00d6002816910b9007e00f8029006a002c2dc8001002a191c001800508f21a0430a806f147a019401e4035801600540008647000616e4a318479000a16ec2e2861506aa033403288ad27ba499c00c81e700d2300a014c00b03e2014200fc00b0002034c0024019801605bc005819f0001005600f8015006a203c0148019044900d6020800b002a033401b8ee100a207c401a80d508ea3b9c0ba82628083002c00a80cd00a207c400c80090d02399c70680e103de0ba46a48ea88033007c00a80bd003100de0058001003e0054066805107423ba40ff81f71daa4e640044035806e0ba401a4037806e007c0fd8041000a29040e3859109b5010601b80150077001406089b4806f0014062800b003e01440fd8015019a00dc2d185911dd100de005800500a207c400a80cd0c4e000401b822105d2039c2c483a907420e9c7718ee11dbe3cbc69183450e32057c388803b1d52072c0fc91e111ee0d9201dc00b002a033400f8681234a340c00481f31da900de00a80cd000a07540ce8ea8806b002c00f868104ba07ea016ce7b0009007e005857d00a100660a481e8802b002c00a81990002124c00c801f005a171400a819902d64f2c002402d801600540cc816b0d0206a4175800500762f8200fc00b0afa00643408015033206a40c180050c4e000423c829f003e133426984d103f60d54089802f022a113430783b70c96016c2c4807917cd007e0c1890709f1006600580150332060c0028627000211e400c889d0b8a33642064019803200540cc818300160014340801f02d6103401b8035034d007e00f800b000a189c00084790d022c4c17c81c3006a467200fc00b000a000423c8681018a476c01a81ba8033002c00c8015032a0bac340804f04f63c1200cc00b008a1a0417580510afa1e9c00480150d5e013400c801f265215444c3401f8016011402680150002014434082eb0afa1e9c02c822100ba002435783a70742017c00f8ce302e5007e0058003002a1a040168221003206641758339048a01045c8801e80bf002c34082eb0f4e002400a80051f460c8c903826700ce072c805900d1e3a017c06c86911c31019e005801503320bac34080b10862097417c8b1680b30bac02c800480bb0bac022804d000a013c02cc1d5203206740e5803b2281013600585a300a10116005800305d600140738045009a4f2c2dc8821099228f2026c0050c4e2c6c70a8cd8808b002c02281df01ce0014313804d1c2a1d74375829f1d610136175803b0009))) (q (ReplayFast.packedGroup 5 0x22406980068003003c00c800900aa000400a8041006600ec3338665003a009c48a882b0132090c90640278cce198c138803904d62cb4055401f9a7601a200ec03f03aa0b440578ffc8003001c00780010925006e005825f0055000600780090082006c00e809900023d3a00ec18b00023f540518915210a07e412f901680370024007800100a201046a5801c80130064007801f0036002400e804d257a010c112885900e200b2004c00f0032006c004838903f5007e0078019003e006e0b58027003605ac4568088804f022400e804f10960894038840c803f134c00e801b83f600260f082f50012260c9cc939520110066007804504c5005600780138926001a007c00700be0142003c0510026019401e800f175a001c21d92b30b1210bc66d401380a200540038013007a075400c8e1f068d00660038051002600f40ea80151f45004e05b805100c6003c02e80370cce184400c801b070211bc00980090052107400f8d05016213a40bf8026805300540318007015a01848414013803202dc00d846f08e6018c0f490c700263d3200dc0630036012451d90ae8037005448a4019802a018c00381fb014a421400c907d0092245200cc01500c615840048a3b210d0056003803e801f018c028800f00ca00f400c80150051006600381d5007e056c0528ffc802b016c26684d70031003e00a801b001e00f41d9400f8036003c014c00703aa00fc014809d1ffa2dcc0394029800e00fc2f180611ffa07244cc401b800e00fc024801b072a467c7d1401b8852109c0428049000e00fc00d803d1229006e05b800703aa406403982d105ea13bc84e400f800e075405b803f09de0b4480680b91ff9001e0038051001e006c047809701be3e8c48a803d272d006e007800700c6485404680950023177c05e400f80c6001c0078085195e00a405e400f801e018c00d8035072a008c00880cf12c500d600d807f011e00d40258880806b109c20d805b0a2e1454263807c8037006c00380bc8037001c0318051004e002404a8097006a235c8c48611006e07bc01e90190486006a01ac09b1101006e04b80950006001c004806311ae006c8c4861d0c2200d4331866500b6027c0b68eeb014e3cda013d0a1010601dc1968027007a13342f18078801f018c2eb4007818209c4061800700aa024c01a80531e19001e06080c3008e079c4c19395009228ec863800f000e02ec05990a1017e3d42061c095012e34da060c2710d16015404980350cc6199c63e8038817f11cc04140bd82e6002205dc78f20f902e623780a4816f02dc031c0630082014205bc5d7217102ce9a99395202502c60098d6880eb) (q (ReplayFast.packedGroup 4 0x466580b500060164050809524f63e8a002c00101c2008c90a808f001a01ec046800722ce332c8e5800f0cc61994333810b002217746e2801300da00142c0838d1a764f0c1ff400580a2004400080e1016a008c90a8003000e332c0078057014215dc0ef86670cca042c0068021011a02a48b391cb005e016c0058479006200243ae8757010e10bc1d7835f29ca0134002806f002e0202009c00101c2008c0068021242a0234003800f0cce02a405a9217011e000c665805701420044332810b0a5a17740098663272e4392009c023001a0004010808d0152000c03d8ccb253201ac0b38dcb00e9004600080e1004600340109215011a001c00786670152015c90b808f000602d40f285df024e0cb403b902c801f000490a80e100760154046802103ca025448a400b800203840109215011a002c9cb80950efe3e8a005c00f0002002c01e921524ce023404a877f1229002e2dc800b00ce001c015801b0416024400f400b8016004c9ca8001242a023404780108027004c000400b8002002c009c0952429002e00580130001003e000800f00b6038490a8021011a4a64535808b03ca1002007c001001e0144020803d007e0754009d0c71f45003e0098a6b147a000490a808f011a03840118021284207941ca85df065a0eaa004c16b0296) (ReplayFast.packedGroup 1 0x12800119964854070808d004202d40018005000e08f40f24007800248540708005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36079 : (runProg 6 (evenMask 217) (s36079,get4 s36079 0) p36079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h27 h28 h30 h46 h55 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36079 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4192 u90 90),Z7515,(R u1 Z15 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5225 u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1972,Z5741,Z1972,Z1972⟩,⟨(R u121 Z2949 121),Z6926,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4396,(R Z7693 u28 28),(R u71 Z324 71)⟩,⟨(R u20 Z1183 20),(R Z5334 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2248,Z6037,Z2248,Z2248⟩,⟨(R u126 Z3303 126),Z7057,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,(R Z4564 u106 106),Z615,Z615⟩,⟨(R Z1600 u91 91),Z5516,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2488,Z6328,Z2488,Z2488⟩,⟨Z3614,Z7170,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R Z4947 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨Z2662,(R Z6554 u28 28),Z2662,Z2662⟩,⟨Z3826,Z7308,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4235,Z7561,(R u65 Z31 65)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5769 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6960,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4436 u107 107),(R (R Z7740 u28 28) u55 55),Z387⟩,⟨(R u57 Z1242 57),(R (R Z5355 u36 36) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,Z6108,Z2313,Z2313⟩,⟨Z3373,(R Z7081 u55 55),Z3373,Z3373⟩⟩,⟨⟨Z651,(R Z4598 u107 107),Z651,Z651⟩,⟨Z1639,(R (R Z5547 u106 106) u117 117),Z1639,Z1639⟩,⟨Z2507,Z6402,Z2507,Z2507⟩,⟨Z3671,Z7213,Z3671,Z3671⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4992 u36 36) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1852,(R (R Z5664 u36 36) u106 106),Z1852,Z1852⟩,⟨Z2700,Z6646,Z2700,Z2700⟩,⟨Z3861,(R Z7354 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4278 u90 90) u107 107),(R Z7592 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5268 u106 106) u107 107),Z1112,Z1112⟩,⟨Z2074,(R (R Z5798 u107 107) u117 117),Z2074,Z2074⟩,⟨Z3107,(R Z6997 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4478 u36 36) u107 107),Z7778,(R u12 Z452 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5375 u90 90) u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),Z6188,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,Z7099,Z3452,Z3452⟩⟩,⟨⟨Z687,Z4650,Z687,Z687⟩,⟨Z1658,Z5570,Z1658,Z1658⟩,⟨Z2581,Z6440,Z2581,Z2581⟩,⟨Z3722,Z7246,Z3722,Z3722⟩⟩,⟨⟨Z864,(R Z5019 u106 106),Z864,Z864⟩,⟨Z1898,(R Z5688 u36 36),Z1898,Z1898⟩,⟨(R u62 Z2781 62),(R Z6712 u55 55),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3883,Z7419,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z289,(R Z4307 u90 90),(R Z7631 u55 55),Z289⟩,⟨(R u7 Z1137 7),Z5290,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z5838,Z2145,Z2145⟩,⟨(R u126 Z3200 126),Z7040,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4527,Z7840,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1498,(R Z5397 u90 90),Z1498,Z1498⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6256 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3566,(R Z7130 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),(R Z4715 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨Z2623,Z6500,Z2623,Z2623⟩,⟨Z3776,Z7278,Z3776,Z3776⟩⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z5049,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1948 u46 46),(R Z5718 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6899,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4082 u106 106),Z7486,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4206 u36 36),(R Z7522 u28 28),(R u65 Z19 65)⟩,⟨Z1041,Z5229,Z1041,Z1041⟩,⟨Z1976,(R (R Z5753 u106 106) u107 107),Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z6933,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4406 u117 117),Z7699,(R u71 Z328 71)⟩,⟨(R u56 Z1197 56),(R Z5341 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u12 Z2255 12),Z6056,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3318,(R Z7067 u55 55),Z3318,Z3318⟩⟩,⟨⟨Z625,(R (R Z4574 u106 106) u117 117),Z625,Z625⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5523 u36 36) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2493,Z6352,Z2493,Z2493⟩,⟨Z3618,Z7189,Z3618,Z3618⟩⟩,⟨⟨Z774,(R Z4969 u106 106),Z774,Z774⟩,⟨(R Z1791 u3 3),Z5641,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2666,Z6576,Z2666,Z2666⟩,⟨Z3830,Z7320,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨Z1088,(R Z5250 u36 36),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R (R Z5775 u106 106) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6969,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4446,(R Z7745 u28 28),(R u1 Z405 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5359 u36 36) u90 90) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6126,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z657,(R (R Z4606 u107 107) u117 117),Z657,Z657⟩,⟨Z1643,(R Z5553 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2524 57),(R Z6410 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3690,Z7220,Z3690,Z3690⟩⟩,⟨⟨Z811,(R (R Z4998 u36 36) u117 117),Z811,Z811⟩,⟨Z1861,(R (R (R Z5668 u36 36) u106 106) u117 117),Z1861,Z1861⟩,⟨(R (R Z2717 u84 84) u120 120),Z6656,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3866,Z7383,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4284 u90 90),(R (R Z7596 u28 28) u55 55),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5272 u106 106),Z1118,Z1118⟩,⟨(R Z2081 u120 120),(R Z5805 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3118,Z7010,Z3118,Z3118⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4491 u36 36),(R Z7793 u55 55),(R (R Z487 u76 76) u90 90)⟩,⟨Z1464,(R (R Z5380 u90 90) u106 106),Z1464,Z1464⟩,⟨(R u126 Z2394 126),Z6200,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩,⟨⟨Z692,(R Z4659 u117 117),Z692,Z692⟩,⟨(R u1 Z1672 1),(R Z5587 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,(R Z6448 u55 55),Z2589,Z2589⟩,⟨Z3738,(R Z7252 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u20 Z877 20),(R Z5024 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1919,(R Z5696 u36 36),Z1919,Z1919⟩,⟨(R u62 Z2789 62),Z6887,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z4055,Z7442,Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z293,(R Z4376 u36 36),Z7638,Z293⟩,⟨(R u71 Z1158 71),Z5298,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2160,Z5845,Z2160,Z2160⟩,⟨(R u126 Z3204 126),Z7044,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4540 u117 117),Z7849,(R u12 (R u4 Z548 4) 12)⟩,⟨(R u126 Z1541 126),(R Z5403 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6276,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3572,(R Z7135 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R Z4927 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R Z5611 u106 106),Z1739,Z1739⟩,⟨Z2643,Z6512,Z2643,Z2643⟩,⟨Z3783,(R Z7286 u55 55),Z3783,Z3783⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5196 u36 36) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1952,(R Z5723 u107 107),Z1952,Z1952⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6905,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,⟨(R Z4087 u107 107),Z7492,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4219 u107 107),(R Z7526 u28 28),(R u65 Z23 65)⟩,⟨Z1051,Z5236,Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6939,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4416,Z7727,(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5345 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6076,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3328,Z7071,Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4583 u106 106),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5527 u36 36),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z6368,Z2499,Z2499⟩,⟨Z3633,Z7194,Z3633,Z3633⟩⟩,⟨⟨Z788,(R Z4975 u117 117),Z788,Z788⟩,⟨(R Z1815 u107 107),(R (R Z5654 u36 36) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6596,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3835,Z7326,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4264 u90 90),Z7583,(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),(R Z5256 u36 36),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2044 56),(R (R Z5784 u106 106) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4455 u117 117),(R Z7759 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5365 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z6148,Z2336,Z2336⟩,⟨Z3388,Z7090,Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4616 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1650,Z5559,Z1650,Z1650⟩,⟨(R u121 Z2542 121),Z6418,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7225,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R Z5008 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u68 68),(R (R Z5674 u36 36) u107 107),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2740 u55 55) u61 61),Z6684,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3875,Z7400,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z267,(R Z4291 u90 90),Z7614,Z267⟩,⟨Z1124,(R Z5278 u107 107),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3123,Z7023,Z3123,Z3123⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4506 u36 36),(R Z7814 u55 55),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5385 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z6220,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,(R Z7108 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z700,Z4668,Z700,Z700⟩,⟨(R u65 Z1695 65),(R Z5591 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z6464,Z2602,Z2602⟩,⟨Z3756,(R (R Z7256 u28 28) u55 55),Z3756,Z3756⟩⟩,⟨⟨Z909,Z5030,Z909,Z909⟩,⟨(R Z1923 u117 117),(R (R Z5708 u106 106) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6891 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4060 u90 90),(R Z7449 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨Z297,(R Z4383 u106 106),Z7654,Z297⟩,⟨(R u71 Z1167 71),Z5305,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z5858 u117 117),Z2196,Z2196⟩,⟨(R u126 Z3208 126),Z7049,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4554 u106 106) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u27 Z1554 27),(R Z5410 u90 90),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2461,Z6298,Z2461,Z2461⟩,⟨Z3579,Z7147,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z736 71),Z4935,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,(R Z5617 u107 107),Z1751,Z1751⟩,⟨Z2647,Z6524,Z2647,Z2647⟩,⟨Z3789,Z7290,Z3789,Z3789⟩⟩,⟨⟨(R u20 Z974 20),(R Z5200 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1957,(R Z5728 u117 117),Z1957,Z1957⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),Z6911,(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,⟨Z4096,Z7497,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4227,(R (R Z7530 u28 28) u55 55),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),Z5240,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5763 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6949 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4431 u106 106),(R Z7734 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5350 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6093,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3337,Z7075,Z3337,Z3337⟩⟩,⟨⟨Z644,(R Z4592 u107 107),Z644,Z644⟩,⟨Z1633,(R Z5538 u117 117),Z1633,Z1633⟩,⟨Z2503,Z6392,Z2503,Z2503⟩,⟨Z3644,Z7203,Z3644,Z3644⟩⟩,⟨⟨Z800,(R Z4982 u107 107),Z800,Z800⟩,⟨Z1846,(R Z5658 u36 36),Z1846,Z1846⟩,⟨(R u20 Z2681 20),(R Z6628 u55 55),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3854,Z7338,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4272 u90 90),(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5262,Z1106,Z1106⟩,⟨Z2061,(R (R Z5792 u107 107) u117 117),Z2061,Z2061⟩,⟨Z3102,(R Z6982 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z430 65),(R Z4470 u36 36),(R (R Z7765 u28 28) u55 55),(R u65 Z430 65)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z5369 u90 90) u117 117),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2345,Z6176,Z2345,Z2345⟩,⟨Z3441,Z7095,Z3441,Z3441⟩⟩,⟨⟨Z679,(R Z4635 u117 117),Z679,Z679⟩,⟨Z1654,Z5564,Z1654,Z1654⟩,⟨Z2560,Z6430,Z2560,Z2560⟩,⟨Z3715,(R Z7238 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R Z5014 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z5680 u36 36),Z1879,Z1879⟩,⟨Z2772,(R Z6700 u55 55),Z2772,Z2772⟩,⟨Z3879,Z7412,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z285,(R (R Z4298 u90 90) u117 117),Z7627,Z285⟩,⟨Z1128,(R Z5283 u107 107),Z1128,Z1128⟩,⟨(R u57 Z2102 57),Z5826,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3195 126),(R Z7035 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4519 u107 107),(R Z7831 u55 55),(R u12 Z500 12)⟩,⟨Z1490,(R Z5391 u90 90),Z1490,Z1490⟩,⟨(R u63 Z2418 63),Z6244,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3531,Z7124,Z3531,Z3531⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨(R u65 Z1703 65),(R Z5598 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z6484,Z2610,Z2610⟩,⟨Z3760,Z7266,Z3760,Z3760⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5038 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z5712 u106 106),Z1931,Z1931⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6895,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4076 u36 36),Z7459,(R Z4076 u36 36),(R Z4076 u36 36)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4388 u107 107),(R Z7688 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5330 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z5934,Z2242,Z2242⟩,⟨(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z7053,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4559 u106 106),Z599,Z599⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5512 u107 107),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6310 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3594,Z7163,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4943 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u106 106),Z5625,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,(R Z6530 u55 55),Z2658,Z2658⟩,⟨Z3806,Z7295,Z3806,Z3806⟩⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R (R Z5204 u90 90) u117 117),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1965,(R Z5734 u117 117),Z1965,Z1965⟩,⟨(R u57 Z2945 57),Z6919,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4108 u117 117),Z7503,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4199,Z7518,(R u1 Z16 1)⟩,⟨Z1023,(R Z5226 u107 107),Z1023,Z1023⟩,⟨Z1973,(R Z5743 u117 117),Z1973,Z1973⟩,⟨(R u121 Z2950 121),Z6928,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4400,(R Z7694 u28 28),(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5336 u90 90) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u12 Z2249 12),Z6048,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3306 126),Z7059,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R Z4567 u106 106),Z620,Z620⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5517 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2489,Z6336,Z2489,Z2489⟩,⟨Z3615,(R Z7178 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z758,(R (R Z4948 u90 90) u117 117),Z758,Z758⟩,⟨(R (R Z1787 u3 3) u36 36),Z5633,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2663,(R Z6562 u28 28),Z2663,Z2663⟩,⟨Z3827,Z7309,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4239 u117 117),(R Z7563 u55 55),(R u65 Z32 65)⟩,⟨Z1077,(R Z5247 u36 36),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5770 u106 106) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4439,(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5356 u36 36) u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6118,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4602 u107 107),Z652,Z652⟩,⟨Z1640,(R Z5549 u106 106),Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z6404,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z7216,Z3675,Z3675⟩⟩,⟨⟨Z808,(R (R Z4993 u36 36) u107 107),Z808,Z808⟩,⟨Z1855,(R (R Z5665 u36 36) u106 106),Z1855,Z1855⟩,⟨Z2706,Z6648,Z2706,Z2706⟩,⟨Z3862,(R Z7358 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4279 u90 90) u107 107),(R Z7593 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5269 u106 106),Z1114,Z1114⟩,⟨(R Z2077 u120 120),(R Z5800 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,(R (R Z7000 u28 28) u55 55),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4480 u36 36) u107 107),(R Z7790 u55 55),(R u12 Z453 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5376 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6192,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,Z7100,Z3454,Z3454⟩⟩,⟨⟨Z689,Z4654,Z689,Z689⟩,⟨Z1659,(R Z5573 u117 117),Z1659,Z1659⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,⟨Z3733,(R Z7248 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z868 20),(R Z5021 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1899,(R (R Z5689 u36 36) u117 117),Z1899,Z1899⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6884,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3884,Z7420,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z290,(R Z4308 u90 90),(R Z7632 u55 55),Z290⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5839 u117 117),Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z7041,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4528,Z7843,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1530 126),(R Z5398 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u107 107),Z6260,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3568,(R Z7132 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),(R Z4716 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1734 u2 2) u36 36),(R (R Z5608 u106 106) u107 107),(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨Z2629,Z6502,Z2629,Z2629⟩,⟨Z3778,Z7283,Z3778,Z3778⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5052 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1949 u46 46),(R Z5719 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2890 56),(R Z6900 u55 55),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨(R Z4083 u106 106),Z7489,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4212,(R Z7523 u28 28),(R u65 Z20 65)⟩,⟨Z1044,(R Z5231 u117 117),Z1044,Z1044⟩,⟨Z1977,(R (R Z5754 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6934,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4407 u117 117),Z7703,(R u71 Z329 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5342 u90 90) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u12 Z2258 12),Z6058,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z7068,Z3319,Z3319⟩⟩,⟨⟨Z626,(R (R Z4575 u106 106) u117 117),Z626,Z626⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5524 u36 36),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2495,Z6356,Z2495,Z2495⟩,⟨Z3619,Z7191,Z3619,Z3619⟩⟩,⟨⟨(R u12 Z777 12),(R Z4970 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1797,Z5645,Z1797,Z1797⟩,⟨(R u56 Z2667 56),Z6580,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3831,(R Z7322 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4260 u90 90),(R Z7578 u28 28),(R u65 Z67 65)⟩,⟨(R Z1097 u30 30),(R Z5252 u36 36),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5777 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4447,(R (R Z7747 u28 28) u55 55),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5361 u36 36) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2321 u61 61),(R Z6130 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,Z7086,Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R Z4607 u107 107) u117 117),Z663,Z663⟩,⟨Z1644,(R Z5554 u107 107),Z1644,Z1644⟩,⟨(R u57 Z2525 57),(R Z6412 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3691,Z7222,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z5000 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1865,(R (R Z5670 u36 36) u106 106),Z1865,Z1865⟩,⟨(R (R Z2718 u84 84) u120 120),Z6664,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3868,(R Z7387 u55 55),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4286 u90 90),Z7601,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5273 u106 106) u117 117),Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R (R Z5807 u107 107) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3119,Z7016,Z3119,Z3119⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4492 u36 36),Z7808,(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5382 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2396 u106 106),Z6208,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3475,Z7104,Z3475,Z3475⟩⟩,⟨⟨Z693,(R Z4660 u117 117),Z693,Z693⟩,⟨(R u65 Z1689 65),(R (R Z5588 u36 36) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,Z6452,Z2590,Z2590⟩,⟨Z3739,(R Z7253 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5025 u107 107) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1920 u117 117),(R (R Z5698 u36 36) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2790 62),Z6888,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4056,(R Z7445 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z294,Z4379,Z7639,Z294⟩,⟨(R u71 Z1161 71),(R Z5299 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),(R Z5848 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3205 126),Z7046,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4546,(R Z7850 u55 55),(R u12 (R u4 Z551 4) 12)⟩,⟨(R u126 Z1542 126),(R (R Z5404 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6284,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3574,(R (R Z7136 u28 28) u55 55),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z5612 u106 106),Z1741,Z1741⟩,⟨Z2644,Z6514,Z2644,Z2644⟩,⟨Z3784,Z7287,Z3784,Z3784⟩⟩,⟨⟨(R Z969 u91 91),(R Z5197 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1953,Z5725,Z1953,Z1953⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z6906,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,⟨(R Z4088 u107 107),Z7494,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4220 u107 107),(R Z7527 u28 28),(R u65 Z24 65)⟩,⟨Z1054,(R Z5237 u106 106),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6940,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4422 u36 36),(R Z7729 u55 55),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5346 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6080,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3331,(R Z7072 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z635,(R Z4584 u106 106),Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5532 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6376,Z2500,Z2500⟩,⟨Z3635,Z7198,Z3635,Z3635⟩⟩,⟨⟨Z794,Z4977,Z794,Z794⟩,⟨(R Z1816 u107 107),(R Z5655 u36 36),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2675 20),(R Z6600 u55 55),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3837,(R Z7331 u55 55),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4266 u36 36) u90 90),Z7584,(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R Z5258 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5789 u107 107),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R Z3092 u59 59) u64 64),Z6978,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4462,(R Z7760 u28 28),(R u65 Z424 65)⟩,⟨(R u27 Z1358 27),(R Z5366 u90 90),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2339,Z6152,Z2339,Z2339⟩,⟨Z3390,Z7091,Z3390,Z3390⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4623,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1651,Z5560,Z1651,Z1651⟩,⟨(R u121 Z2547 121),Z6422,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z7227,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),Z5010,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1869 u68 68),(R (R Z5675 u36 36) u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6688 u55 55),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3876,(R Z7401 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R Z4292 u90 90),Z7623,(R (R Z268 u2 2) u8 8)⟩,⟨Z1125,(R Z5279 u107 107),Z1125,Z1125⟩,⟨(R u57 Z2091 57),(R Z5819 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7024,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4514 u106 106),(R Z7822 u55 55),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1484,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1484,Z1484⟩,⟨(R u63 Z2407 63),Z6224,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3524,Z7113,Z3524,Z3524⟩⟩,⟨⟨Z701,Z4674,Z701,Z701⟩,⟨(R u65 Z1698 65),(R Z5592 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6468,Z2605,Z2605⟩,⟨Z3757,Z7258,Z3757,Z3757⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5031,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R Z5709 u106 106),Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6892,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4068,(R Z7450 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z298,(R Z4384 u106 106),Z7657,Z298⟩,⟨(R u71 Z1169 71),(R Z5308 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z5864 u117 117),Z2198,Z2198⟩,⟨(R u126 Z3209 126),Z7050,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z4555 u106 106) u107 107),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u63 Z1557 63),(R (R Z5413 u90 90) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2463,Z6300,Z2463,Z2463⟩,⟨Z3589,Z7154,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),(R Z4938 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R Z5620 u107 107),Z1754,Z1754⟩,⟨Z2648,Z6525,Z2648,Z2648⟩,⟨Z3801,(R Z7292 u55 55),Z3801,Z3801⟩⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R Z5201 u90 90),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1960,Z5730,Z1960,Z1960⟩,⟨(R (R u56 Z2904 56) u64 64),Z6912,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z4100,Z7499,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4228,Z7535,(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),Z5241,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2010 71),(R (R Z5764 u106 106) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z6953,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4432 u106 106),(R Z7737 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5352 u36 36) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,(R Z6098 u55 55),Z2295,Z2295⟩,⟨Z3339,Z7076,Z3339,Z3339⟩⟩,⟨⟨Z646,(R Z4594 u107 107),Z646,Z646⟩,⟨Z1635,(R (R Z5542 u106 106) u107 107),Z1635,Z1635⟩,⟨Z2504,Z6394,Z2504,Z2504⟩,⟨Z3645,Z7204,Z3645,Z3645⟩⟩,⟨⟨Z804,Z4983,Z804,Z804⟩,⟨Z1847,(R (R Z5659 u36 36) u117 117),Z1847,Z1847⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6632,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3858,Z7339,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4274 u90 90) u106 106),(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨Z2067,(R Z5794 u107 107),Z2067,Z2067⟩,⟨Z3103,Z6986,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4474 u36 36) u106 106),(R Z7766 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5371 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2346,Z6180,Z2346,Z2346⟩,⟨Z3443,Z7096,Z3443,Z3443⟩⟩,⟨⟨Z680,(R Z4636 u117 117),Z680,Z680⟩,⟨Z1655,Z5566,Z1655,Z1655⟩,⟨Z2566,Z6432,Z2566,Z2566⟩,⟨Z3716,Z7241,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z5015 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5681 u36 36),Z1888,Z1888⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6704,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3880,(R Z7413 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z286,(R (R Z4299 u90 90) u117 117),Z7628,Z286⟩,⟨Z1129,Z5285,Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z5828 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z7037,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z4520 u107 107),(R Z7832 u55 55),(R u27 (R u12 Z503 12) 27)⟩,⟨Z1495,(R Z5392 u90 90),Z1495,Z1495⟩,⟨Z2423,Z6245,Z2423,Z2423⟩,⟨Z3534,Z7125,Z3534,Z3534⟩⟩,⟨⟨Z705,(R Z4695 u117 117),Z705,Z705⟩,⟨(R u65 Z1704 65),Z5600,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6488,Z2611,Z2611⟩,⟨Z3762,Z7267,Z3762,Z3762⟩⟩,⟨⟨(R Z915 u90 90),Z5040,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R (R Z5713 u106 106) u117 117),Z1937,Z1937⟩,⟨(R (R Z2874 u117 117) u120 120),Z6896,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4078,Z7481,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4390,(R Z7689 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,(R Z5950 u55 55),Z2243,Z2243⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7054,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z602,(R Z4560 u106 106),Z602,Z602⟩,⟨(R u63 Z1568 63),Z5513,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6312 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3595,Z7167,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z746 71),(R Z4944 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u106 106),Z5626,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,(R Z6532 u55 55),Z2659,Z2659⟩,⟨Z3808,Z7298,Z3808,Z3808⟩⟩,⟨⟨(R u20 Z983 20),(R Z5206 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4115,Z7508,Z4115,Z4115⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4200,Z7520,(R u1 Z17 1)⟩,⟨Z1032,Z5227,Z1032,Z1032⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨(R u121 Z2951 121),(R Z6931 u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4403,(R Z7695 u28 28),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),(R Z5338 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u12 Z2252 12),Z6050,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7061,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z621,(R Z4570 u106 106),Z621,Z621⟩,⟨(R (R Z1602 u91 91) u127 127),Z5519,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2490,(R Z6348 u55 55),Z2490,Z2490⟩,⟨Z3616,Z7185,Z3616,Z3616⟩⟩,⟨⟨(R u12 Z770 12),(R Z4950 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5634 u117 117),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2664,(R (R Z6566 u28 28) u55 55),Z2664,Z2664⟩,⟨Z3828,Z7316,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u117 117),Z7564,(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5248 u36 36) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5772 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6964,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4442,(R Z7743 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5357 u36 36) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6120,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨Z653,(R Z4603 u107 107),Z653,Z653⟩,⟨Z1641,(R Z5551 u107 107),Z1641,Z1641⟩,⟨(R u57 Z2512 57),Z6406,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,(R Z7217 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z809 u76 76),(R Z4994 u36 36),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1856,(R (R Z5666 u36 36) u106 106),Z1856,Z1856⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6650 u55 55),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3863,(R Z7359 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4280 u90 90) u107 107),(R Z7594 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R Z5270 u106 106),Z1115,Z1115⟩,⟨(R Z2079 u120 120),(R Z5802 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3116,Z7003,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z456 12),(R Z4486 u36 36),Z7791,(R u12 Z456 12)⟩,⟨Z1447,(R (R Z5377 u90 90) u106 106),Z1447,Z1447⟩,⟨(R u126 Z2388 126),(R Z6194 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,Z7101,Z3455,Z3455⟩⟩,⟨⟨Z690,Z4655,Z690,Z690⟩,⟨(R u1 Z1663 1),Z5575,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6444,Z2585,Z2585⟩,⟨Z3735,(R Z7249 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z869,(R Z5022 u107 107),Z869,Z869⟩,⟨Z1902,(R Z5691 u36 36),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6885,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3885,Z7421,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z291,Z4371,(R Z7633 u28 28),Z291⟩,⟨(R u7 Z1143 7),(R Z5294 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),Z5841,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3202 126),Z7042,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4535,(R Z7845 u55 55),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1535 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6268,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3569,(R Z7133 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R Z4921 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1735 u2 2) u36 36),(R Z5609 u106 106),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨(R (R Z2635 u55 55) u59 59),Z6506,(R (R Z2635 u55 55) u59 59),(R (R Z2635 u55 55) u59 59)⟩,⟨Z3780,Z7284,Z3780,Z3780⟩⟩,⟨⟨(R Z966 u84 84),(R Z5194 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u46 46),(R Z5720 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2894 56),Z6903,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨(R Z4084 u106 106),Z7490,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4215 u106 106),(R Z7524 u28 28),(R u65 Z21 65)⟩,⟨Z1047,Z5233,Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z6936 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4408 u117 117),Z7715,(R u71 Z330 71)⟩,⟨Z1210,(R (R Z5343 u90 90) u107 107),Z1210,Z1210⟩,⟨(R u12 Z2261 12),Z6060,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3322,Z7069,Z3322,Z3322⟩⟩,⟨⟨Z628,(R (R Z4576 u106 106) u117 117),Z628,Z628⟩,⟨Z1606,(R Z5525 u36 36),Z1606,Z1606⟩,⟨Z2497,Z6358,Z2497,Z2497⟩,⟨Z3620,(R Z7192 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z782 u8 8),Z4971,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1813 u107 107),(R Z5648 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2670 20),Z6584,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3832,Z7323,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4262 u90 90),Z7579,(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R Z5253 u36 36),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,(R (R Z5779 u106 106) u117 117),Z2024,Z2024⟩,⟨(R u121 Z3046 121),Z6973,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R Z7751 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5363 u90 90) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2325,(R Z6132 u28 28),Z2325,Z2325⟩,⟨Z3384,Z7088,Z3384,Z3384⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4608 u107 107) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1646,(R (R Z5555 u107 107) u117 117),Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z6414,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7223,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R Z5002 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u68 68),(R (R Z5672 u36 36) u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2729,(R Z6672 u55 55),Z2729,Z2729⟩,⟨Z3873,(R Z7391 u55 55),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4287 u90 90),Z7603,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5275 u106 106),Z1121,Z1121⟩,⟨Z2083,(R (R Z5812 u107 107) u117 117),Z2083,Z2083⟩,⟨Z3120,(R Z7021 u55 55),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4494 u36 36),Z7810,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5383 u90 90) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3510,Z7105,Z3510,Z3510⟩⟩,⟨⟨Z696,Z4666,Z696,Z696⟩,⟨(R u65 Z1692 65),(R (R Z5589 u36 36) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2593,(R Z6456 u28 28),Z2593,Z2593⟩,⟨Z3741,(R Z7254 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z882,(R Z5027 u107 107),Z882,Z882⟩,⟨(R Z1921 u117 117),(R Z5700 u36 36),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2792 62),Z6889,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4058 u90 90),(R Z7446 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z295,Z4380,(R Z7643 u28 28),Z295⟩,⟨(R u71 Z1163 71),Z5301,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u46 46),(R Z5853 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3206 126),Z7047,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4547,(R Z7851 u55 55),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u126 Z1546 126),(R Z5406 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z6289 u55 55),Z2454,Z2454⟩,⟨Z3575,Z7141,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),Z4931,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R (R Z5613 u106 106) u117 117),Z1744,Z1744⟩,⟨Z2645,Z6516,Z2645,Z2645⟩,⟨Z3786,Z7288,Z3786,Z3786⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5198 u90 90) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1954,Z5726,Z1954,Z1954⟩,⟨(R u56 (R Z2901 u55 55) 56),(R Z6907 u28 28),(R u56 (R Z2901 u55 55) 56),(R u56 (R Z2901 u55 55) 56)⟩,⟨Z4091,Z7495,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4223,(R Z7528 u28 28),(R u65 Z25 65)⟩,⟨Z1060,(R Z5238 u107 107),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R Z5761 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6942,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4427,(R Z7731 u55 55),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5347 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6084,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3333,Z7073,Z3333,Z3333⟩⟩,⟨⟨Z637,(R Z4590 u107 107),Z637,Z637⟩,⟨(R (R Z1630 u30 30) u64 64),Z5534,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2501,Z6380,Z2501,Z2501⟩,⟨Z3641,Z7200,Z3641,Z3641⟩⟩,⟨⟨Z798,(R Z4979 u36 36),Z798,Z798⟩,⟨(R Z1817 u107 107),(R Z5656 u36 36),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2677 56),Z6604,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3839,(R Z7333 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4267 u36 36) u90 90),Z7586,(R Z87 u68 68)⟩,⟨Z1103,(R Z5259 u107 107),Z1103,Z1103⟩,⟨Z2057,(R Z5790 u107 107),Z2057,Z2057⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z6979,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4463,(R (R Z7762 u28 28) u55 55),(R u65 Z427 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5367 u90 90),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2342,(R Z6168 u55 55),Z2342,Z2342⟩,⟨Z3433,Z7092,Z3433,Z3433⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4624,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1652,Z5561,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6424,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7228 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5012 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1870 u68 68),(R (R (R Z5676 u36 36) u107 107) u117 117),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2743 u55 55) u61 61),Z6692,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3877,Z7407,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z4294 u90 90),Z7625,(R (R Z269 u2 2) u8 8)⟩,⟨Z1126,(R Z5280 u107 107),Z1126,Z1126⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7025,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4516 u106 106),Z7824,Z493⟩,⟨Z1485,(R (R Z5388 u90 90) u107 107),Z1485,Z1485⟩,⟨Z2408,(R Z6232 u55 55),Z2408,Z2408⟩,⟨Z3527,(R Z7118 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z702,(R Z4679 u117 117),Z702,Z702⟩,⟨(R u65 Z1700 65),(R Z5593 u36 36),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6472,Z2607,Z2607⟩,⟨Z3758,Z7261,Z3758,Z3758⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5032 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,(R Z5710 u106 106),Z1925,Z1925⟩,⟨(R (R Z2821 u117 117) u120 120),Z6893,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4071,(R Z7451 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z4386 u107 107),(R Z7659 u55 55),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R u71 Z1171 71),(R Z5327 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z5918,Z2207,Z2207⟩,⟨(R u126 Z3210 126),Z7051,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z4556 u106 106) u107 107),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5509 u36 36),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2472,Z6304,Z2472,Z2472⟩,⟨Z3591,Z7155,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4940 u36 36) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R (R Z5621 u107 107) u117 117),Z1757,Z1757⟩,⟨Z2649,Z6526,Z2649,Z2649⟩,⟨Z3803,Z7293,Z3803,Z3803⟩⟩,⟨⟨(R u20 Z977 20),(R Z5202 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1962,Z5732,Z1962,Z1962⟩,⟨(R u57 Z2935 57),(R Z6916 u55 55),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4103,(R Z7500 u55 55),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4231,Z7557,(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z5242,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2012 71),(R Z5766 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6955,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4434 u107 107),(R Z7738 u28 28),(R u71 Z369 71)⟩,⟨Z1235,(R (R (R Z5353 u36 36) u90 90) u106 106),Z1235,Z1235⟩,⟨Z2306,(R Z6100 u55 55),Z2306,Z2306⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩,⟨⟨Z647,(R Z4595 u107 107),Z647,Z647⟩,⟨Z1637,(R Z5545 u106 106),Z1637,Z1637⟩,⟨Z2505,(R Z6398 u55 55),Z2505,Z2505⟩,⟨Z3651,(R Z7205 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z805 u76 76),Z4989,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1849,(R Z5661 u36 36),Z1849,Z1849⟩,⟨Z2694,Z6636,Z2694,Z2694⟩,⟨Z3859,Z7340,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4275 u90 90) u106 106),(R Z7590 u28 28),Z194⟩,⟨Z1109,(R Z5264 u117 117),Z1109,Z1109⟩,⟨Z2069,(R Z5796 u107 107),Z2069,Z2069⟩,⟨Z3105,Z6988,Z3105,Z3105⟩⟩,⟨⟨Z436,(R (R Z4475 u36 36) u106 106),(R (R Z7767 u28 28) u55 55),Z436⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z682,Z4643,Z682,Z682⟩,⟨Z1656,Z5567,Z1656,Z1656⟩,⟨Z2576,Z6434,Z2576,Z2576⟩,⟨Z3718,Z7244,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),(R Z5016 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R (R Z5683 u36 36) u117 117),Z1893,Z1893⟩,⟨(R u62 Z2777 62),(R Z6708 u55 55),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3881,Z7414,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4300 u90 90) u117 117),(R Z7629 u55 55),Z287⟩,⟨(R u7 Z1132 7),Z5286,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z7038,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4523,Z7834,(R (R Z540 u76 76) u91 91)⟩,⟨Z1496,(R (R Z5393 u90 90) u117 117),Z1496,Z1496⟩,⟨Z2429,Z6248,Z2429,Z2429⟩,⟨Z3563,Z7126,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z4703,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z5601,Z1706,Z1706⟩,⟨Z2612,(R Z6492 u55 55),Z2612,Z2612⟩,⟨Z3763,Z7270,Z3763,Z3763⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5043 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1943,(R Z5715 u106 106),Z1943,Z1943⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6897,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4079,Z7483,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4392,(R Z7690 u28 28),(R u71 Z321 71)⟩,⟨Z1177,(R Z5332 u90 90),Z1177,Z1177⟩,⟨Z2245,Z6030,Z2245,Z2245⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7055,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,(R Z4562 u106 106),Z605,Z605⟩,⟨Z1581,Z5514,Z1581,Z1581⟩,⟨Z2482,Z6316,Z2482,Z2482⟩,⟨Z3596,Z7168,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),(R Z4945 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u106 106),Z5627,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,(R Z6536 u28 28),Z2660,Z2660⟩,⟨Z3809,Z7300,Z3809,Z3809⟩⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z5222,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1968,Z5738,Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4116,(R Z7512 u28 28),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4203,(R Z7521 u55 55),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1038,Z5228,Z1038,Z1038⟩,⟨Z1975,(R Z5748 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6932,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4404,(R (R Z7696 u28 28) u55 55),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5340 u36 36) u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2254,Z6052,Z2254,Z2254⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩,⟨⟨Z623,(R Z4571 u106 106),Z623,Z623⟩,⟨(R Z1603 u127 127),(R (R Z5522 u36 36) u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2491,Z6350,Z2491,Z2491⟩,⟨Z3617,Z7188,Z3617,Z3617⟩⟩,⟨⟨(R u12 Z771 12),(R Z4967 u36 36),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5639 u117 117),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2665,(R (R Z6568 u28 28) u55 55),Z2665,Z2665⟩,⟨Z3829,(R Z7319 u55 55),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4247,(R Z7566 u55 55),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5249 u36 36) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5774 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6965,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4443,(R Z7744 u28 28),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R (R Z5358 u36 36) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6124,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨Z654,(R Z4604 u107 107),Z654,Z654⟩,⟨Z1642,(R Z5552 u107 107),Z1642,Z1642⟩,⟨(R u57 Z2518 57),Z6408,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z7219,Z3689,Z3689⟩⟩,⟨⟨(R Z810 u76 76),(R Z4996 u36 36),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1858,(R (R Z5667 u36 36) u106 106),Z1858,Z1858⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6652 u55 55),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3864,Z7365,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4283 u90 90),(R Z7595 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R Z5271 u106 106),Z1116,Z1116⟩,⟨(R Z2080 u120 120),(R (R Z5803 u107 107) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3117,(R Z7008 u55 55),Z3117,Z3117⟩⟩,⟨⟨Z459,(R Z4490 u36 36),Z7792,Z459⟩,⟨Z1461,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R Z6196 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,Z7102,Z3456,Z3456⟩⟩,⟨⟨Z691,(R Z4658 u117 117),Z691,Z691⟩,⟨(R u1 Z1666 1),Z5579,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,(R Z6445 u55 55),Z2586,Z2586⟩,⟨Z3737,(R Z7250 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z875 20),(R Z5023 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1908,(R (R Z5694 u36 36) u117 117),Z1908,Z1908⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6886,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3886,(R Z7434 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z292,Z4372,Z7637,Z292⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u46 46),(R Z5843 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3203 126),(R Z7043 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4539 u117 117),(R Z7847 u55 55),(R u12 Z547 12)⟩,⟨(R u126 Z1536 126),(R Z5401 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2451 u127 127),Z6272,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3570,(R Z7134 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),(R Z4925 u36 36),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1736 u2 2) u36 36),(R Z5610 u106 106),(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,⟨Z2642,Z6508,Z2642,Z2642⟩,⟨Z3782,Z7285,Z3782,Z3782⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5195 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1951,(R (R Z5721 u107 107) u117 117),Z1951,Z1951⟩,⟨(R u56 Z2897 56),Z6904,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4086 u107 107),(R Z7491 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4216 u106 106),(R Z7525 u28 28),(R u65 Z22 65)⟩,⟨Z1049,(R Z5235 u36 36),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6937,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4415,Z7723,(R u71 Z331 71)⟩,⟨Z1222,(R Z5344 u90 90),Z1222,Z1222⟩,⟨Z2285,Z6068,Z2285,Z2285⟩,⟨Z3323,Z7070,Z3323,Z3323⟩⟩,⟨⟨Z631,(R Z4582 u106 106),Z631,Z631⟩,⟨Z1614,(R Z5526 u36 36),Z1614,Z1614⟩,⟨Z2498,(R Z6362 u28 28),Z2498,Z2498⟩,⟨Z3632,Z7193,Z3632,Z3632⟩⟩,⟨⟨Z787,Z4972,Z787,Z787⟩,⟨Z1814,(R (R Z5653 u36 36) u106 106),Z1814,Z1814⟩,⟨(R u56 Z2671 56),Z6592,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3833,Z7325,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4263 u90 90),Z7581,(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),(R (R Z5254 u36 36) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,(R Z5781 u106 106),Z2030,Z2030⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6975,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4451,(R (R Z7753 u28 28) u55 55),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R (R Z5364 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z6136,Z2334,Z2334⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨(R Z674 u46 46),(R Z4614 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1649,(R Z5557 u107 107),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,Z7224,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),Z5004,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1867 u68 68),(R (R Z5673 u36 36) u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2738,Z6680,Z2738,Z2738⟩,⟨Z3874,Z7398,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z247,(R Z4288 u90 90),Z7610,Z247⟩,⟨Z1123,(R Z5277 u107 107),Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3121,Z7022,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4499 u36 36) u117 117),Z7813,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5384 u90 90) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,Z6216,Z2402,Z2402⟩,⟨Z3512,Z7107,Z3512,Z3512⟩⟩,⟨⟨Z699,Z4667,Z699,Z699⟩,⟨(R u65 Z1694 65),(R Z5590 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z6460,Z2599,Z2599⟩,⟨Z3753,(R Z7255 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z897,Z5029,Z897,Z897⟩,⟨(R Z1922 u117 117),(R (R Z5703 u36 36) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2815 126),Z6890,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4059 u90 90),(R Z7448 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z296,(R Z4382 u106 106),(R Z7646 u28 28),Z296⟩,⟨(R u71 Z1165 71),(R Z5303 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨(R u126 Z3207 126),Z7048,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4548,(R Z7852 u55 55),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1553,(R (R Z5408 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2459,(R Z6292 u55 55),Z2459,Z2459⟩,⟨Z3577,Z7146,Z3577,Z3577⟩⟩,⟨⟨(R u71 Z733 71),(R Z4933 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R Z5615 u106 106),Z1750,Z1750⟩,⟨Z2646,Z6518,Z2646,Z2646⟩,⟨Z3787,(R Z7289 u55 55),Z3787,Z3787⟩⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R (R Z5199 u90 90) u107 107),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1956,Z5727,Z1956,Z1956⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z6909,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,⟨Z4095,Z7496,Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4224,(R Z7529 u28 28),(R u65 Z26 65)⟩,⟨Z1070,Z5239,Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z5762 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),(R Z6945 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4430 u106 106),(R Z7732 u55 55),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R (R Z5348 u90 90) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6092,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3335,Z7074,Z3335,Z3335⟩⟩,⟨⟨Z641,(R Z4591 u107 107),Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5537,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2502,Z6384,Z2502,Z2502⟩,⟨Z3642,Z7202,Z3642,Z3642⟩⟩,⟨⟨Z799,(R Z4981 u106 106),Z799,Z799⟩,⟨Z1845,(R Z5657 u36 36),Z1845,Z1845⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6626 u55 55),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3840,Z7337,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4271 u90 90),(R Z7587 u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨Z2058,(R Z5791 u107 107),Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6981 u55 55),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4464,(R Z7763 u28 28),(R u65 Z428 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5368 u90 90),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2344,Z6172,Z2344,Z2344⟩,⟨Z3437,Z7093,Z3437,Z3437⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4631,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1653,(R Z5562 u117 117),Z1653,Z1653⟩,⟨(R Z2556 u117 117),Z6428,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,Z7235,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R Z5013 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R Z5678 u36 36) u107 107),Z1871,Z1871⟩,⟨(R Z2744 u61 61),(R Z6698 u55 55),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3878,Z7409,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z4295 u90 90),(R Z7626 u55 55),(R (R Z270 u2 2) u8 8)⟩,⟨Z1127,(R (R Z5281 u107 107) u117 117),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R Z5824 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7026 u55 55),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R Z4518 u107 107),(R Z7829 u55 55),(R u27 (R u12 Z499 12) 27)⟩,⟨Z1487,(R Z5390 u90 90),Z1487,Z1487⟩,⟨(R u63 Z2413 63),Z6236,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3528,Z7119,Z3528,Z3528⟩⟩,⟨⟨Z703,Z4687,Z703,Z703⟩,⟨(R u65 Z1701 65),(R (R Z5594 u36 36) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2608,Z6476,Z2608,Z2608⟩,⟨Z3759,(R Z7264 u55 55),Z3759,Z3759⟩⟩,⟨⟨(R Z913 u84 84),Z5034,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R Z5711 u106 106),Z1928,Z1928⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6894,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4074 u36 36),Z7457,(R Z4074 u36 36),(R Z4074 u36 36)⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4387 u107 107),Z7662,(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5328 u36 36) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2212 u59 59),Z5926,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R Z7052 u55 55),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4558 u106 106),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u63 Z1562 63),(R Z5511 u106 106),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6308,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3593,Z7158,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4942 u90 90) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u106 106),(R Z5623 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2655,Z6528,Z2655,Z2655⟩,⟨Z3805,Z7294,Z3805,Z3805⟩⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R Z5203 u90 90),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1963,Z5733,Z1963,Z1963⟩,⟨(R u57 Z2936 57),Z6918,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4107 u117 117),(R Z7502 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4232,Z7559,(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),(R Z5243 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5768 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6959,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4435 u107 107),(R Z7739 u28 28),(R u71 Z370 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2310,Z6104,Z2310,Z2310⟩,⟨Z3372,Z7080,Z3372,Z3372⟩⟩,⟨⟨Z649,(R Z4596 u107 107),Z649,Z649⟩,⟨Z1638,(R Z5546 u106 106),Z1638,Z1638⟩,⟨Z2506,(R Z6400 u55 55),Z2506,Z2506⟩,⟨Z3663,Z7211,Z3663,Z3663⟩⟩,⟨⟨(R Z806 u76 76),(R Z4991 u36 36),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1850,(R (R (R Z5663 u36 36) u106 106) u107 107),Z1850,Z1850⟩,⟨Z2695,Z6644,Z2695,Z2695⟩,⟨Z3860,(R Z7352 u55 55),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4276 u90 90) u106 106),(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,Z5266,Z1110,Z1110⟩,⟨Z2071,(R Z5797 u107 107),Z2071,Z2071⟩,⟨Z3106,Z6990,Z3106,Z3106⟩⟩,⟨⟨Z440,(R (R Z4476 u36 36) u106 106),(R (R Z7768 u28 28) u55 55),Z440⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5374 u90 90) u106 106),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u126 Z2377 126),Z6184,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z7098,Z3451,Z3451⟩⟩,⟨⟨Z683,Z4644,Z683,Z683⟩,⟨Z1657,(R Z5568 u117 117),Z1657,Z1657⟩,⟨Z2579,Z6438,Z2579,Z2579⟩,⟨Z3719,Z7245,Z3719,Z3719⟩⟩,⟨⟨Z859,(R (R Z5017 u106 106) u117 117),Z859,Z859⟩,⟨Z1894,(R Z5687 u36 36),Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z6710 u55 55),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3882,Z7418,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z288,(R Z4306 u90 90),Z7630,Z288⟩,⟨(R u7 Z1135 7),(R Z5288 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5833 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3199 126),Z7039,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4524,(R Z7839 u55 55),(R (R Z541 u76 76) u107 107)⟩,⟨Z1497,(R Z5395 u90 90),Z1497,Z1497⟩,⟨Z2431,Z6252,Z2431,Z2431⟩,⟨Z3564,(R Z7129 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),Z4704,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨Z2613,(R Z6494 u28 28),Z2613,Z2613⟩,⟨Z3775,(R Z7277 u55 55),Z3775,Z3775⟩⟩,⟨⟨Z917,Z5045,Z917,Z917⟩,⟨(R Z1945 u46 46),(R Z5717 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6898,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4080,Z7484,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4394,(R Z7692 u28 28),(R u71 Z322 71)⟩,⟨Z1182,(R Z5333 u90 90),Z1182,Z1182⟩,⟨(R u12 Z2246 12),Z6032,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3302 126),Z7056,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,(R Z4563 u106 106),Z609,Z609⟩,⟨Z1582,Z5515,Z1582,Z1582⟩,⟨Z2487,Z6324,Z2487,Z2487⟩,⟨Z3613,(R Z7169 u55 55),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R Z4946 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u106 106),(R Z5628 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,(R Z6550 u28 28),Z2661,Z2661⟩,⟨Z3823,Z7303,Z3823,Z3823⟩⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R Z5223 u36 36),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1971,(R Z5739 u117 117),Z1971,Z1971⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6925,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨(R Z4191 u90 90),Z7513,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36079 ok36079)
