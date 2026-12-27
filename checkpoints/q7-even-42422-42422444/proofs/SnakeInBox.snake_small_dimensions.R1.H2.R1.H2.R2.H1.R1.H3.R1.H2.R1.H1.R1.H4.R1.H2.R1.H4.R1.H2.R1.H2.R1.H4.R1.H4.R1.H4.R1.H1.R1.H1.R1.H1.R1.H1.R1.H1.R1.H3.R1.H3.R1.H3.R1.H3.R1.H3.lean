import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s15338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704342614) (lf 90117) (lf 90117)) (lf 16040468655) (lf 131407277777123) (lf 102263909990428)) (node (node (lf 9961593105864873607178) (lf 936830091722784788) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 1581121) (lf 2023635) (lf 105562176700480)) (node (node (lf 14564139157) (lf 7969786163542802956324) (lf 14564139157) (lf 14564139157)) (lf 1663051) (lf 3227927) (lf 1035922479140667420)) (node (lf 2751766563) (lf 66526963769431) (lf 3490133) (lf 126450683002934))) (node (node (node (lf 1204363) (lf 136354877866086) (lf 1204363) (lf 1204363)) (lf 105564995960976) (lf 57731273498665) (lf 1138716)) (node (node (lf 1187857) (lf 8560036930209727168534) (lf 1187857) (lf 1187857)) (lf 5033730115) (lf 2039929) (lf 6040485899)) (node (node (lf 15944730714125) (lf 101166210383910) (lf 15944730714125) (lf 15944730714125)) (lf 6375989323) (lf 3408169) (lf 15301640220)) (node (lf 1035923583015338118) (lf 53332690001999) (lf 3490145) (lf 12483035194))) (node (node (node (lf 4630814725) (lf 7305604284502109274124) (lf 4630814725) (lf 4630814725)) (lf 11437512784544503578646) (lf 136355080077512) (lf 1138728)) (node (node (lf 14027202705) (lf 828755800259641370) (lf 14027202705) (lf 14027202705)) (lf 56630687899719) (lf 25502367852) (lf 128652189450326)) (node (node (lf 12819112095) (lf 909828291207708714) (lf 12819112095) (lf 12819112095)) (lf 12396644407632502259728) (lf 3359035) (lf 125351037141032)) (node (lf 129205167038635) (lf 6913024035) (lf 3391859) (lf 13422510152))) (node (node (node (lf 614411) (lf 7010456383720266088468) (lf 614411) (lf 614411)) (lf 102816283967642) (lf 16040943847) (lf 1105974)) (node (node (lf 1220629) (lf 7305766425083811184672) (lf 1220629) (lf 1220629)) (lf 7047028807) (lf 3227913) (lf 15301927012)) (node (node (lf 1335331) (lf 122058139484228) (lf 1335331) (lf 1335331)) (lf 1531272257522515988) (lf 3162439) (lf 94563772039212)) (node (lf 96768634470540) (lf 13134550210374361710628) (lf 3441021) (lf 126450683084884)))) (node (node (node (node (lf 286739) (lf 15301640282) (lf 286739) (lf 286739)) (lf 12819226791) (lf 131407277777095) (lf 5637373963)) (node (node (lf 1433745) (lf 7969930269934786052116) (lf 1433745) (lf 1433745)) (lf 175926222913568) (lf 1728691) (lf 109960223162440)) (node (node (lf 972878685320429716) (lf 1044936279626416164) (lf 972878685320429716) (lf 972878685320429716)) (lf 15772246211) (lf 3162395) (lf 128649974431772)) (node (lf 6778363941) (lf 66526426865737) (lf 3424599) (lf 126450683084854))) (node (node (node (lf 1597587) (lf 972868787232243750) (lf 1597587) (lf 1597587)) (lf 483379) (lf 66527500738633) (lf 102263641554984)) (node (node (lf 5435957261) (lf 8191210135125922136086) (lf 5435957261) (lf 5435957261)) (lf 6644359235) (lf 206716307046488) (lf 126452897726548)) (node (node (lf 2214846491) (lf 972878685722574886) (lf 2214846491) (lf 2214846491)) (lf 7449862223) (lf 3309867) (lf 16643981340)) (node (lf 2751782949) (lf 53332690018337) (lf 3391845) (lf 12885590080))) (node (node (node (lf 1237127) (lf 7305631306099873546252) (lf 1237127) (lf 1237127)) (lf 1531963) (lf 109412288176133265261609002) (lf 109960223064118)) (node (node (lf 1812127763) (lf 8191210137324945391642) (lf 1812127763) (lf 1812127763)) (lf 127007486189767) (lf 16510730430) (lf 9328918618)) (node (node (lf 14966579355) (lf 1044936280431722544) (lf 14966579355) (lf 14966579355)) (lf 14027399313) (lf 3522875) (lf 704552)) (node (lf 1417261) (lf 15369789603) (lf 3375481) (lf 126457259802696))) (node (node (node (lf 1663115) (lf 7010483405318030360596) (lf 1663115) (lf 1663115)) (lf 35738356211759) (lf 16040911023) (lf 900822184887795723)) (node (node (lf 10000416900) (lf 7674737335355692335136) (lf 10000416900) (lf 10000416900)) (lf 7047028805) (lf 3178765) (lf 15435874315)) (node (node (lf 6644097059) (lf 999913478834339920) (lf 6644097059) (lf 6644097059)) (lf 52232775720983) (lf 3342663) (lf 11543511084)) (node (lf 3288719403) (lf 127558718603428) (lf 3383707) (lf 15435874388)))) (node (node (node (node (lf 1138821) (lf 15435874400) (lf 1138821) (lf 1138821)) (lf 35737416605737) (lf 131407143526599) (lf 6040027147)) (node (node (lf 1695883) (lf 8191048005539336503318) (lf 1695883) (lf 1695883)) (lf 106115288670369) (lf 8121147479) (lf 13422878792)) (node (node (lf 1269787) (lf 8560226089090658467876) (lf 1269787) (lf 1269787)) (lf 1663117) (lf 3391773) (lf 12482723868)) (node (lf 125355869642914) (lf 16711885001) (lf 3391835) (lf 15704342582))) (node (node (node (lf 172037) (lf 7010429357724455305228) (lf 172037) (lf 172037)) (lf 102266595197074) (lf 13282128667113555558440) (lf 9060401192)) (node (node (lf 3288604689) (lf 7010483408616565243930) (lf 3288604689) (lf 3288604689)) (lf 14161633475) (lf 136905708339416) (lf 1138772)) (node (node (lf 2080595991) (lf 891803990382641190) (lf 2080595991) (lf 2080595991)) (lf 16040730831) (lf 3424565) (lf 6442893352)) (node (lf 7046766629) (lf 1585320401457315872) (lf 3408231) (lf 126456722931776))) (node (node (node (lf 145140366835716) (lf 828755799320117260) (lf 145140366835716) (lf 145140366835716)) (lf 11585104751532957909018) (lf 130857655943338) (lf 9060433974)) (node (node (lf 12013707411) (lf 7305649331493499338784) (lf 12013707411) (lf 12013707411)) (lf 1035941177416278150) (lf 3195139) (lf 125353654517856)) (node (node (lf 1318945) (lf 7674737344151785357360) (lf 1318945) (lf 1318945)) (lf 5704933443) (lf 3408193) (lf 15704342568)) (node (lf 59926403964965) (lf 57731139264581) (lf 3473785) (lf 6443155540))) (node (node (node (lf 9887652990688889487364) (lf 828753600833699860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 11732417495893935505438) (lf 974931) (lf 102260353220619)) (node (node (lf 1252047977422446610) (lf 6494001601647080685604) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 128107132035271) (lf 3293453) (lf 16644104312)) (node (node (lf 12013838499) (lf 972886377069330500) (lf 12013838499) (lf 12013838499)) (lf 103367511432038939215151174) (lf 3211601) (lf 102260353220662)) (node (lf 3154468903) (lf 61029942616135) (lf 1105931) (lf 737366)))) (node (node (node (node (lf 1138823) (lf 126459138850916) (lf 1138823) (lf 1138823)) (lf 106114751766673) (lf 9076843046387410583718) (lf 125353654517788)) (node (node (lf 1433759) (lf 6494001593950499291158) (lf 1433759) (lf 1433759)) (lf 869299194036617376) (lf 7986667575) (lf 9060401236)) (node (node (lf 86871821664394) (lf 7305703377987562766374) (lf 86871821664394) (lf 86871821664394)) (lf 5436465223) (lf 3244321) (lf 688156)) (node (lf 56628540153895) (lf 12765696389844703002650) (lf 3318163) (lf 1053944574500307002))) (node (node (node (lf 2483134469) (lf 6125012663782550487052) (lf 2483134469) (lf 2483134469)) (lf 20669825044) (lf 136904835915977) (lf 125353386082344)) (node (node (lf 11879456909) (lf 6272640667264605274138) (lf 11879456909) (lf 11879456909)) (lf 55531042021381) (lf 1007723) (lf 9328918614)) (node (node (lf 6375596055) (lf 8560181054193896308774) (lf 6375596055) (lf 6375596055)) (lf 14966972615) (lf 3359031) (lf 102260353220648)) (node (lf 58827831877675) (lf 6913040483) (lf 3285391) (lf 13422461000))) (node (node (node (lf 1138699) (lf 5682272796012252938260) (lf 1138699) (lf 1138699)) (lf 102816351084699) (lf 7315742765) (lf 125353654517814)) (node (node (lf 14161207443) (lf 8560036935707285307424) (lf 14161207443) (lf 14161207443)) (lf 48933166964805) (lf 3514795) (lf 786443)) (node (node (lf 10625756967207516225552) (lf 108863999754308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14161559698) (lf 3178821) (lf 94564040228908)) (node (lf 97318390292621) (lf 57731139018789) (lf 3219847) (lf 136347495612500))) (node (node (node (lf 385041) (lf 101165002424340) (lf 385041) (lf 385041)) (lf 12953575583) (lf 811059) (lf 12483387450)) (node (node (lf 14563942551) (lf 6494019616045590200356) (lf 14563942551) (lf 14563942551)) (lf 127557309112518) (lf 3244303) (lf 327708)) (node (node (lf 15235080355) (lf 1044949469739221060) (lf 15235080355) (lf 15235080355)) (lf 53332287348821) (lf 3342673) (lf 13422362678)) (node (lf 7449600047) (lf 108203214782563847118798918) (lf 9060139036) (lf 786518))))) (node (node (node (node (node (lf 155653) (lf 1117021358502264918) (lf 155653) (lf 155653)) (lf 11745452199) (lf 128108608643271) (lf 105562444922908)) (node (node (lf 1187979) (lf 972858889278619668) (lf 1187979) (lf 1187979)) (lf 35738356162593) (lf 2023603) (lf 1035933476472012864)) (node (node (lf 14564139169) (lf 101166076166180) (lf 14564139169) (lf 14564139169)) (lf 12175256455500754599946) (lf 3277079) (lf 1053936877918584860)) (node (lf 6778298403) (lf 66526426882121) (lf 3539285) (lf 704566))) (node (node (node (lf 1335435) (lf 136355146301546) (lf 1335435) (lf 1335435)) (lf 105564995944592) (lf 66527500755017) (lf 136348502523932)) (node (node (lf 139277) (lf 828755799991205910) (lf 139277) (lf 139277)) (lf 5570601027) (lf 1693419988264484952) (lf 9328869460)) (node (node (lf 18143888187405) (lf 891813892429758502) (lf 18143888187405) (lf 18143888187405)) (lf 7449731147) (lf 3457321) (lf 15435874332)) (node (lf 126455045701766) (lf 53332690001951) (lf 3514795) (lf 125356808634426))) (node (node (node (lf 10000375941) (lf 6125039685380314759180) (lf 10000375941) (lf 10000375941)) (lf 11437512780695877238806) (lf 1925227) (lf 136348502523944)) (node (node (lf 936845490254913676) (lf 7010528444612839030810) (lf 936845490254913676) (lf 936845490254913676)) (lf 56630687883331) (lf 16577847487) (lf 1106006)) (node (node (lf 14966595743) (lf 7674737340853250474026) (lf 14966595743) (lf 14966595743)) (lf 1513254010252492816) (lf 3391803) (lf 128649974677544)) (node (lf 6862972516324592599178) (lf 15504023779) (lf 3424627) (lf 13422559304))) (node (node (node (lf 1155211) (lf 7305604288900155785236) (lf 1155211) (lf 1155211)) (lf 1564735) (lf 131407411994831) (lf 1138742)) (node (node (lf 5704491029) (lf 891800691847757856) (lf 5704491029) (lf 5704491029)) (lf 57729796874309) (lf 3260681) (lf 15301640203)) (node (node (lf 2617548835) (lf 936857586492899398) (lf 2617548835) (lf 2617548835)) (lf 1531270608053633044) (lf 3211591) (lf 1053936877918912556)) (node (lf 95119165653132) (lf 13134568226422339960868) (lf 3473789) (lf 786516)))) (node (node (node (node (lf 548883) (lf 15704342618) (lf 548883) (lf 548883)) (lf 16040452263) (lf 131407277777063) (lf 9328820252)) (node (node (lf 1695889) (lf 5903651740395191353366) (lf 1695889) (lf 1695889)) (lf 106115691389105) (lf 135255098540210) (lf 109960223178824)) (node (node (lf 118759605059732) (lf 7674737337554715590692) (lf 118759605059732) (lf 118759605059732)) (lf 1053955576127045770) (lf 3195163) (lf 442396)) (node (lf 125905692565667) (lf 66526963769417) (lf 3490135) (lf 786486))) (node (node (node (lf 1597603) (lf 6124985642184786214924) (lf 1597603) (lf 1597603)) (lf 3959873587) (lf 66527500738601) (lf 109960223064104)) (node (node (lf 270353) (lf 7674737329858134196246) (lf 270353) (lf 270353)) (lf 13624729795) (lf 136905775456473) (lf 128652189450324)) (node (node (lf 2214846487) (lf 999900283486847014) (lf 2214846487) (lf 2214846487)) (lf 14027448523) (lf 3309873) (lf 11543085096)) (node (lf 3288670247) (lf 53332689952801) (lf 3424613) (lf 12885606464))) (node (node (node (lf 1368199) (lf 6272631652368769122316) (lf 1368199) (lf 1368199)) (lf 34638576050203) (lf 131407411765419) (lf 9060384822)) (node (node (lf 5570224147) (lf 891797393312874522) (lf 5570224147) (lf 5570224147)) (lf 927851487757353094) (lf 16510599358) (lf 126452897726554)) (node (node (lf 12819095703) (lf 7305766433879904206896) (lf 12819095703) (lf 12819095703)) (lf 114912791167120) (lf 3244351) (lf 786472)) (node (lf 26941055131685) (lf 15772475619) (lf 3408249) (lf 128656283091016))) (node (node (node (lf 24740957921293) (lf 7305631310497920057364) (lf 24740957921293) (lf 24740957921293)) (lf 34638576148527) (lf 1076488969238724782) (lf 102263641767994)) (node (node (lf 1237015) (lf 7969885240535582031904) (lf 1237015) (lf 1237015)) (lf 5973352521) (lf 3195149) (lf 15436177510)) (node (node (lf 87650737709102135901454371) (lf 1044949475108126800) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 48934106488855) (lf 3162443) (lf 126455380754476)) (node (lf 3288719399) (lf 15369781412) (lf 9059926027) (lf 15704342612)))) (node (node (node (node (lf 1204357) (lf 15704342624) (lf 1204357) (lf 1204357)) (lf 11215841098488869093392) (lf 135805726941383) (lf 9060483100)) (node (node (lf 1302663) (lf 7305631311597431685142) (lf 1302663) (lf 1302663)) (lf 106115624272048) (lf 8121147447) (lf 13422362635)) (node (node (lf 50031738724379) (lf 6494019617145101828134) (lf 50031738724379) (lf 50031738724379)) (lf 1712269) (lf 3440925) (lf 12885426204)) (node (lf 1026915284114751620) (lf 16644776136) (lf 3440987) (lf 16643981366))) (node (node (node (lf 303109) (lf 7305577262904345001996) (lf 303109) (lf 303109)) (lf 20669939748) (lf 13282196222757367775272) (lf 9060433960)) (node (node (lf 5436088337) (lf 7305631313796454940698) (lf 5436088337) (lf 5436088337)) (lf 15235375299) (lf 136905708339384) (lf 136348502523988)) (node (node (lf 4228112411) (lf 972868784883269670) (lf 4228112411) (lf 4228112411)) (lf 13893198023) (lf 3473717) (lf 128649974431784)) (node (lf 7046832169) (lf 1585320401457250336) (lf 3457383) (lf 128655746220096))) (node (node (node (lf 1188989886728896516) (lf 891813890684928012) (lf 1188989886728896516) (lf 1188989886728896516)) (lf 11585104749883086422042) (lf 129207784521898) (lf 6040240139)) (node (node (lf 14161191059) (lf 6272640670563140157472) (lf 14161191059) (lf 14161191059)) (lf 1035941177349128326) (lf 3260675) (lf 126452897726560)) (node (node (lf 53330676293661) (lf 7969885249331675054128) (lf 53330676293661) (lf 53330676293661)) (lf 5704933395) (lf 3440961) (lf 1117021358502264872)) (node (lf 26941055082509) (lf 59930162520101) (lf 3506553) (lf 125351037157460))) (node (node (node (lf 11611021453) (lf 7305658332095684329492) (lf 11611021453) (lf 11611021453)) (lf 106115691405471) (lf 974899) (lf 102260621656075)) (node (node (lf 86871553228934) (lf 828753601907441700) (lf 86871553228934) (lf 86871553228934)) (lf 128107668906183) (lf 3326221) (lf 16643981323)) (node (node (lf 15235063971) (lf 999907975236206660) (lf 15235063971) (lf 15235063971)) (lf 103367511432038939215151126) (lf 3244369) (lf 12482723894)) (node (lf 4228243499) (lf 61029942616103) (lf 136348502523915) (lf 136347495645270)))) (node (node (node (node (lf 1204359) (lf 128658162139236) (lf 1204359) (lf 1204359)) (lf 864788446912544912) (lf 9076870067985174806694) (lf 126453166161948)) (node (node (lf 1695903) (lf 828753600967917590) (lf 1695903) (lf 1695903)) (lf 106115221553312) (lf 2040055) (lf 5772050443)) (node (node (lf 837756402512576650) (lf 7674638259462424887334) (lf 837756402512576650) (lf 837756402512576650)) (lf 6376005711) (lf 3277089) (lf 704540)) (node (lf 56628540203047) (lf 12765696388194831515674) (lf 3375457) (lf 12482936890))) (node (node (node (lf 4630618117) (lf 6272586616372495335436) (lf 4630618117) (lf 4630618117)) (lf 34638307680279) (lf 136904835899593) (lf 125353654517800)) (node (node (lf 14026940557) (lf 828753601236353050) (lf 14026940557) (lf 14026940557)) (lf 11953868501719538221060) (lf 1007707) (lf 125353386082390)) (node (node (lf 6375858207) (lf 7969930279830390702118) (lf 6375858207) (lf 6375858207)) (lf 16040714439) (lf 3408183) (lf 13422362664)) (node (lf 90067113590792198824411146) (lf 7181475939) (lf 3309935) (lf 1117002666804412488))) (node (node (node (lf 106507) (lf 675621312529612820) (lf 106507) (lf 106507)) (lf 104466155454634) (lf 7315693613) (lf 126452897726518)) (node (node (lf 12013756563) (lf 7305676353091263610912) (lf 12013756563) (lf 12013756563)) (lf 4899528773) (lf 3547567) (lf 136348502524000)) (node (node (lf 12953329823) (lf 111063023042628) (lf 12953329823) (lf 12953329823)) (lf 46734814781461) (lf 3195205) (lf 11543167020)) (node (lf 95119232770189) (lf 59930162274341) (lf 3375485) (lf 737364))) (node (node (node (lf 647185) (lf 891813891221798932) (lf 647185) (lf 647185)) (lf 12819325103) (lf 679987) (lf 900825487650652224)) (node (node (lf 14564139159) (lf 7010528450110397169700) (lf 14564139159) (lf 14564139159)) (lf 127557845983430) (lf 3195157) (lf 837764092583575580)) (node (node (lf 12013887651) (lf 7969930297422576746566) (lf 12013887651) (lf 12013887651)) (lf 48934106603593) (lf 3375445) (lf 5772050486)) (node (lf 11879702699) (lf 108203214782563847118798886) (lf 3624108043) (lf 136347495694422))))) (node (node (node (node (node (lf 286725) (lf 16643981398) (lf 286725) (lf 286725)) (lf 12819226795) (lf 128108608643239) (lf 109960223064092)) (node (node (lf 1187975) (lf 7674737328758622568468) (lf 1187975) (lf 1187975)) (lf 175926223028272) (lf 1859795) (lf 12886007872)) (node (node (lf 101165808402580) (lf 891813892295540772) (lf 101165808402580) (lf 101165808402580)) (lf 12175328513094792527882) (lf 3293463) (lf 11543085084)) (node (lf 3020234789) (lf 53332287332425) (lf 3359063) (lf 737334))) (node (node (node (lf 1597579) (lf 747685507328426016) (lf 1597579) (lf 1597579)) (lf 1466419) (lf 66527500754985) (lf 9060139048)) (node (node (lf 2214731789) (lf 7305703369191469744150) (lf 2214731789) (lf 2214731789)) (lf 6644342851) (lf 206716307161192) (lf 9060483156)) (node (node (lf 1279039888305635340) (lf 909828290939273254) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 6375989319) (lf 3162411) (lf 15704342556)) (node (lf 126455515504774) (lf 14966964382) (lf 3539297) (lf 126456320278586))) (node (node (node (lf 11074117765) (lf 6272613637970259607564) (lf 11074117765) (lf 11074117765)) (lf 16711688377) (lf 61030076604459) (lf 11543863340)) (node (node (lf 1543675923) (lf 101165405077530) (lf 1543675923) (lf 1543675923)) (lf 12027664488512367419458) (lf 16040845503) (lf 136348502523990)) (node (node (lf 10671579287) (lf 891813893100847152) (lf 10671579287) (lf 10671579287)) (lf 1513262256791076880) (lf 3440955) (lf 688168)) (node (lf 8633859947400709554314) (lf 15772459235) (lf 3506547) (lf 1117002666804510792))) (node (node (node (lf 1269899) (lf 6125039689778361270292) (lf 1269899) (lf 1269899)) (lf 35738356244535) (lf 16040943823) (lf 136348502523958)) (node (node (lf 5704425477) (lf 936836688792551456) (lf 5704425477) (lf 5704425477)) (lf 5436416069) (lf 3293449) (lf 15301959780)) (node (node (lf 2886000675) (lf 972886383511928902) (lf 2886000675) (lf 2886000675)) (lf 1531272257522401300) (lf 3227975) (lf 11543412780)) (node (lf 96768634421388) (lf 128108474425509) (lf 3506557) (lf 136347495694420)))) (node (node (node (node (lf 9518817198302440800260) (lf 16643981402) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 16040583343) (lf 135805324288199) (lf 5771591691)) (node (node (lf 1302667) (lf 6272586621870053474326) (lf 1302667) (lf 1302667)) (lf 106115691389089) (lf 2023543) (lf 109960223260744)) (node (node (lf 118759605141654) (lf 7969885242734605287460) (lf 118759605141654) (lf 118759605141654)) (lf 1712331) (lf 3244315) (lf 102260621656092)) (node (lf 125905692565637) (lf 12691792317210438565960) (lf 3277145) (lf 15301640246))) (node (node (node (lf 7158066364012550996100) (lf 6272559594774731063308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550824099) (lf 57731139051561) (lf 109960491499560)) (node (node (lf 401425) (lf 6125039693076896153626) (lf 401425) (lf 401425)) (lf 14161600707) (lf 136905775456441) (lf 1106004)) (node (node (lf 4228128799) (lf 1044936279760633894) (lf 4228128799) (lf 4228128799)) (lf 14027448519) (lf 3375413) (lf 5637586984)) (node (lf 7046766631) (lf 53332287299617) (lf 3457381) (lf 12885688384))) (node (node (node (lf 1630343) (lf 6272640659568023879692) (lf 1630343) (lf 1630343)) (lf 32439015923739) (lf 130857656139978) (lf 9328820278)) (node (node (lf 10134659219) (lf 7674737332057157451802) (lf 10134659219) (lf 10134659219)) (lf 8486430125394151096454) (lf 15973728446) (lf 128652189450330)) (node (node (lf 14966579351) (lf 891809487940780080) (lf 14966579351) (lf 14966579351)) (lf 5839167571) (lf 3309887) (lf 15301640232)) (node (lf 26941055131661) (lf 15772442819) (lf 3424633) (lf 9150639012831959007304))) (node (node (node (lf 80999653353768227677749252) (lf 828752501322055700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 34638576148511) (lf 1007735) (lf 102260219002891)) (node (node (lf 47832447049751) (lf 8560181050895361425440) (lf 47832447049751) (lf 47832447049751)) (lf 7047094345) (lf 3244301) (lf 1117019160485757030)) (node (node (lf 11208532131) (lf 7674737351848366751806) (lf 11208532131) (lf 11208532131)) (lf 52232641470535) (lf 3195211) (lf 136350985551916)) (node (lf 4228259887) (lf 15571132580) (lf 9060024331) (lf 1117021358502264916)))) (node (node (node (node (lf 1335429) (lf 1117021358502264928) (lf 1335429) (lf 1335429)) (lf 11215908654132681310224) (lf 9076870068535266394310) (lf 9328918556)) (node (node (lf 1433735) (lf 6125057705276382412822) (lf 1433735) (lf 1433735)) (lf 106115624272032) (lf 7986798679) (lf 13422911560)) (node (node (lf 85231410240267290920763402) (lf 828755801064947750) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13960298636) (lf 3490077) (lf 13422362652)) (node (lf 125355399856260) (lf 52232909840411) (lf 3490139) (lf 109963645616186))) (node (node (node (lf 565253) (lf 5682272791614206427148) (lf 565253) (lf 565253)) (lf 20669939732) (lf 136904835916005) (lf 9328869416)) (node (node (lf 5436219409) (lf 6272631660065350516762) (lf 5436219409) (lf 5436219409)) (lf 46734143692867) (lf 136905708208312) (lf 136348770959444)) (node (node (lf 6375596059) (lf 7674737338654227218470) (lf 6375596059) (lf 6375596059)) (lf 14966972619) (lf 3506485) (lf 442408)) (node (lf 10920940892388331929636) (lf 1585320401054597152) (lf 3309929) (lf 109956934828104))) (node (node (node (lf 145140367032324) (lf 936849886958714892) (lf 145140367032324) (lf 145140367032324)) (lf 105015911276715) (lf 1071985919098699946) (lf 9060483126)) (node (node (lf 10403111059) (lf 828753601639006240) (lf 10403111059) (lf 10403111059)) (lf 1646665) (lf 3318163) (lf 128652189450336)) (node (node (lf 10625612834976808796176) (lf 8560181059691454447664) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 6107619411) (lf 3522881) (lf 16643981352)) (node (lf 59926403915789) (lf 55531981545509) (lf 3539321) (lf 126450683002964))) (node (node (node (lf 11610988677) (lf 8560036929110215540756) (lf 11610988677) (lf 11610988677)) (lf 12953575611) (lf 1007699) (lf 1026922976333217803)) (node (node (lf 10805764245) (lf 7305658340891777351716) (lf 10805764245) (lf 10805764245)) (lf 128107668971721) (lf 3162383) (lf 16644137080)) (node (node (lf 11476983971) (lf 1044943972181000260) (lf 11476983971) (lf 11476983971)) (lf 103367511405016791359471638) (lf 3260753) (lf 1116994970222805046)) (node (lf 7449468971) (lf 57731273252903) (lf 9060024348) (lf 125351037239382)))) (node (node (node (node (lf 1335431) (lf 9150639028225121796196) (lf 1335431) (lf 1335431)) (lf 105564995961004) (lf 1908841) (lf 128652189450268)) (node (node (lf 1695919) (lf 7305658333195195957270) (lf 1695919) (lf 1695919)) (lf 1597507) (lf 16712130791) (lf 9328836692)) (node (node (lf 18143888236565) (lf 7969786164642314584102) (lf 18143888236565) (lf 18143888236565)) (lf 7449747535) (lf 3359011) (lf 737308)) (node (lf 10846928735012546469922) (lf 1826911) (lf 3408225) (lf 102261024571450))) (node (node (node (lf 2483200005) (lf 6493947545257412608012) (lf 2483200005) (lf 2483200005)) (lf 34638307581975) (lf 128108541542600) (lf 126452897726504)) (node (node (lf 11879587985) (lf 8191102050933888303130) (lf 11879587985) (lf 11879587985)) (lf 11953940559313576148996) (lf 1007675) (lf 125353654517846)) (node (node (lf 10805829787) (lf 8560226090190170095654) (lf 10805829787) (lf 10805829787)) (lf 16040845519) (lf 3424567) (lf 5772050472)) (node (lf 102816082665643) (lf 7181492323) (lf 3482023) (lf 13422477384))) (node (node (node (lf 221195) (lf 6125012668180596998164) (lf 221195) (lf 221195)) (lf 104466155454618) (lf 1957999) (lf 128651921014838)) (node (node (lf 14161240211) (lf 7305703374689027883040) (lf 14161240211) (lf 14161240211)) (lf 5436416071) (lf 3178761) (lf 136348770959456)) (node (node (lf 12953329809) (lf 114361557975108) (lf 12953329809) (lf 12953329809)) (lf 48933972254741) (lf 3227973) (lf 105564659515436)) (node (lf 97318390243469) (lf 13134568226422340206660) (lf 3391869) (lf 136347495645268))) (node (node (node (lf 647199) (lf 936849887495585812) (lf 647199) (lf 647199)) (lf 12819325087) (lf 13651140118577370775602) (lf 105558753935371)) (node (node (lf 12416458901) (lf 828759099465662500) (lf 12416458901) (lf 12416458901)) (lf 1044953874766045382) (lf 3227925) (lf 94563637493788)) (node (node (lf 15235113123) (lf 8560226107782356140102) (lf 15235113123) (lf 15235113123)) (lf 66526426882133) (lf 3391829) (lf 126450682986550)) (node (lf 11879702695) (lf 108203214755541699262988326) (lf 9328574492) (lf 15301640278))))) (node (node (node (node (node (lf 548869) (lf 786522) (lf 548869) (lf 548869)) (lf 16040452267) (lf 135805726957799) (lf 109960491499548)) (node (node (lf 1302673) (lf 7969885233938512265236) (lf 1302673) (lf 1302673)) (lf 175926223028256) (lf 1859763) (lf 1116998269764829248)) (node (node (lf 118757994446996) (lf 936849888569327652) (lf 118757994446996) (lf 118757994446996)) (lf 15772278987) (lf 3326231) (lf 102258474139676)) (node (lf 6778331173) (lf 66526963769429) (lf 3408215) (lf 125351037239350))) (node (node (node (lf 1335443) (lf 101166210834470) (lf 1335443) (lf 1335443)) (lf 450611) (lf 57731273269289) (lf 9328574504)) (node (node (lf 3288473613) (lf 101165136642070) (lf 3288473613) (lf 3288473613)) (lf 5033746499) (lf 206716307161176) (lf 9328918612)) (node (node (lf 1279038238836817932) (lf 936849888703545382) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 7449731143) (lf 3244331) (lf 1117021358502264860)) (node (lf 26940786663461) (lf 53332690018385) (lf 3375461) (lf 109964048269376))) (node (node (node (lf 11074183301) (lf 7010483400919983849484) (lf 11074183301) (lf 11074183301)) (lf 16644571321) (lf 58830516477995) (lf 102263641554998)) (node (node (lf 1812111379) (lf 891813891624452122) (lf 1812111379) (lf 1812111379)) (lf 12027736546106405347394) (lf 16510730462) (lf 136348770959446)) (node (node (lf 12819095707) (lf 936849889374634032) (lf 12819095707) (lf 12819095707)) (lf 12396644407632502259728) (lf 3506491) (lf 6443155496)) (node (lf 8633913991695749628042) (lf 15369789635) (lf 3252619) (lf 125357748158536))) (node (node (node (lf 1400971) (lf 6272613642368306118676) (lf 1400971) (lf 1400971)) (lf 35738356244527) (lf 16040943791) (lf 900822189115768890)) (node (node (lf 10182981046450943836164) (lf 7453376406470775062560) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 5973286981) (lf 3326217) (lf 15436144742)) (node (node (lf 3422871587) (lf 1071965575314260038) (lf 3422871587) (lf 3422871587)) (lf 52232775721031) (lf 3260743) (lf 11543429164)) (node (lf 1433647) (lf 15571132642) (lf 3539325) (lf 15301640276)))) (node (node (node (node (lf 1106053) (lf 15301640288) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 128108608413863) (lf 9060433948)) (node (node (lf 1433739) (lf 7010456384819777716246) (lf 1433739) (lf 1433739)) (lf 106115691323553) (lf 8121147495) (lf 1026930675263766600)) (node (node (lf 118759605141652) (lf 7969930278730879074340) (lf 118759605141652) (lf 118759605141652)) (lf 14027415693) (lf 3375389) (lf 1053944574500093980)) (node (lf 94569074278532) (lf 12691900403601495457864) (lf 3359067) (lf 15435874358))) (node (node (node (lf 106501) (lf 828743704692031500) (lf 106501) (lf 106501)) (lf 12550824083) (lf 66527500509225) (lf 9060384808)) (node (node (lf 663569) (lf 6272613645666841002010) (lf 663569) (lf 663569)) (lf 15235342531) (lf 136904835801273) (lf 688139)) (node (node (lf 6375612447) (lf 1071957877524906022) (lf 6375612447) (lf 6375612447)) (lf 14966989007) (lf 3391797) (lf 5771804712)) (node (lf 3288670245) (lf 1585320401457315920) (lf 3506533) (lf 125357211287616))) (node (node (node (lf 145138219352068) (lf 828753600296828940) (lf 145138219352068) (lf 145138219352068)) (lf 11585104751532957909034) (lf 130857656139946) (lf 9060401206)) (node (node (lf 10403094675) (lf 6272631663363885400096) (lf 10403094675) (lf 10403094675)) (lf 1035937878814244998) (lf 3162371) (lf 136348502523994)) (node (node (lf 14966841503) (lf 972874282441408560) (lf 14966841503) (lf 14966841503)) (lf 6107603027) (lf 3350935) (lf 15435874344)) (node (lf 24741897609229) (lf 1876069) (lf 3449251) (lf 136352864600136))) (node (node (node (lf 9887580933094851559428) (lf 6272640663966070390804) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 96111964126363120197550110) (lf 974947) (lf 102263910203450)) (node (node (lf 1252030385236402194) (lf 6272640672762163413028) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 119311039013063) (lf 3260685) (lf 15704612970)) (node (node (lf 11476967587) (lf 936857579513495620) (lf 11476967587) (lf 11476967587)) (lf 52232641372183) (lf 3178833) (lf 102260219002934)) (node (lf 7449485359) (lf 1892455) (lf 109960223064075) (lf 16643981396)))) (node (node (node (node (lf 1597573) (lf 16643981408) (lf 1597573) (lf 1597573)) (lf 106114751783085) (lf 9076870068535266394278) (lf 125351036682251)) (node (node (lf 1695879) (lf 6272631657866327261206) (lf 1695879) (lf 1695879)) (lf 106115624206496) (lf 7986798647) (lf 1117002667811340360)) (node (node (lf 85232590831888008332066826) (lf 828759099599880230) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 5436465227) (lf 3178785) (lf 125351037141020)) (node (lf 125355869642884) (lf 12765696389844703002698) (lf 3539291) (lf 102260621869114))) (node (node (node (lf 1409392645) (lf 6051225687487578062860) (lf 1409392645) (lf 1409392645)) (lf 169328146415636) (lf 128108608659657) (lf 9060483112)) (node (node (lf 10805715085) (lf 6493992588950267789338) (lf 10805715085) (lf 10805715085)) (lf 55531042054213) (lf 136904768684216) (lf 9060483158)) (node (node (lf 4228112407) (lf 7969885243834116915238) (lf 4228112407) (lf 4228112407)) (lf 16040714443) (lf 3522869) (lf 136347495350312)) (node (lf 1400875) (lf 1859683) (lf 3359083) (lf 109957605916744))) (node (node (node (lf 145140367032336) (lf 7674737324360576057356) (lf 145140367032336) (lf 145140367032336)) (lf 105015911211163) (lf 7315742821) (lf 125353386082358)) (node (node (lf 12013723795) (lf 7305658338692754096160) (lf 12013723795) (lf 12013723795)) (lf 44535120453701) (lf 3449251) (lf 1106016)) (node (node (lf 10625756950164884652048) (lf 7969930285327948841008) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5839151123) (lf 3547567) (lf 94563637575724)) (node (lf 97318390292645) (lf 59930430971973) (lf 3187075) (lf 704596))) (node (node (node (lf 774698310208405636) (lf 828759098391920660) (lf 774698310208405636) (lf 774698310208405636)) (lf 12953575599) (lf 811091) (lf 1035930177937129530)) (node (node (lf 14563860629) (lf 7969741127546529169444) (lf 14563860629) (lf 14563860629)) (lf 118761216090310) (lf 3211535) (lf 128649974317084)) (node (node (lf 12013854883) (lf 972891874627551300) (lf 12013854883) (lf 12013854883)) (lf 1777753) (lf 3293521) (lf 12885426230)) (node (lf 4228243495) (lf 56631493189671) (lf 9328459804) (lf 126450683084886)))) (node (node (node (node (lf 1597575) (lf 136354743648356) (lf 1597575) (lf 1597575)) (lf 97318457409680) (lf 66527500755045) (lf 229387)) (node (node (lf 7600842271574581133446) (lf 7969741119849947774998) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 4765294659) (lf 2023655) (lf 9060434004)) (node (node (lf 18143888236557) (lf 855785095410728998) (lf 18143888236557) (lf 18143888236557)) (lf 5302214727) (lf 3309863) (lf 786460)) (node (lf 95668720124038) (lf 53332690034775) (lf 3440993) (lf 1053944574500356154))) (node (node (node (lf 4630683653) (lf 7010456379322219577356) (lf 4630683653) (lf 4630683653)) (lf 11437512784544503578662) (lf 136355080093896) (lf 1105960)) (node (node (lf 14027071633) (lf 6494019610548032061466) (lf 14027071633) (lf 14027071633)) (lf 1630279) (lf 1007725) (lf 126452897726550)) (node (node (lf 10805829783) (lf 7305703380186586021930) (lf 10805829783) (lf 10805829783)) (lf 1712209) (lf 3522871) (lf 6443139112)) (node (lf 129204361732267) (lf 6913024067) (lf 3359091) (lf 1117002666804428872))) (node (node (node (lf 352267) (lf 6272586620770541846548) (lf 352267) (lf 352267)) (lf 104466155389082) (lf 1648378493627121710) (lf 128652189450294)) (node (node (lf 7748434236364146507923) (lf 891813892027105312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5973286983) (lf 3211529) (lf 1035953267681312868)) (node (node (lf 105563922088080) (lf 118759604551748) (lf 105563922088080) (lf 105563922088080)) (lf 1531272257522516036) (lf 3342661) (lf 109962706092076)) (node (lf 96768634470564) (lf 13134568226422340206628) (lf 3416479) (lf 125351037239380))) (node (node (node (lf 647215) (lf 891794094777991188) (lf 647215) (lf 647215)) (lf 864796144299262110) (lf 2023651) (lf 105562176667712)) (node (node (lf 14563942549) (lf 7674638258362913259556) (lf 14563942549) (lf 14563942549)) (lf 127557846040777) (lf 3162391) (lf 94563771711516)) (node (node (lf 1351717) (lf 8560289158177139441734) (lf 1351717) (lf 1351717)) (lf 53332287348809) (lf 3424597) (lf 688182)) (node (lf 12819243183) (lf 108203214782563847118569510) (lf 102263641554972) (lf 15435874390))))))
set_option maxRecDepth 524288 in
private def p15338 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29c20845cf814e00ec2e74a41806a0b6c1638a1300a128fe100833108d528f60a280d5023503be09b823d01dd104e0548411807601c2157c02901a2034c16984110826122a156c2af055a122a51dc1ff051628e2166c32d059928e60608220946f047c0aa4a35863613d2519c0490296027a518c02f05ca28b2517c3c507cd287e0248a1e945b274c0284a2b83ea13e2514c14f04fd286e0ff814f143526660a78998944f0a7c16240cd819a03ca511c14b0092288a512c33905a52666106899894430ce41684a1d878a114a508c51f0681283619c82ca941713b4037404f805e013a4e9c4df09d601ba4cfc229049d17a619682ca8a2f145c0aa85e7846614bc2a88284801b140c00645e586ba039a2ccc14f0749117e2cc845e8bc7092408a45e189a614b22efc32d05a5162e1b8858b08f913be064812909d213bc284851b022a0554124828104fd176609a84f48baf08fc29c852c8b9f016c4e945c7816a28322e2c0af1421001618d8004801307b400445bd825628822ddc04d143916e609580f08b6f016c50545a38092267a224c4b90891045602e811480e3016c038411780ba045a036c05b00d90c16030830486070184181406f80b601ba127c4bd049d0e6e25d839a873312ec1cc4253897a094a128c4bd04a1163e2e7858e8b13173c2c4453d8b9e14f22b5c5df0b8914462ef851089fb171c27e44f58bae13d2267c5d7099d155e2eb856a8aab155c2aa45498aae152229bc5570a6d16862d185a08b2b168c2ca458b8b46162a2c0c5a30b0114562d185148b6716f42d945ad8b7a16b2269c5e909a505ae2f4816a8af317a42db454f8a9e15e22afc54f0abd16662cc85ba8b6b16642da458d8b72163228dc5b90a3513462ec84d08ab717642ad44c18bce13022eec5e5098117162ee84c08b7f178c260451d8bc2130223ec5c508f9134e2df847c82d714740b5400d89a60032268c4d10019133e267800c939703244e549f9825227e24fbc4bb13ed26ce03389b28347012c0d141a1809606820d2c04b0349071e03381c68387019c0e141c580ce0712166c04d059903ce02480f280ef018c03b40dd80ca037208cc06502310b3e02682ce85a30134168499b8556266a511c20d13b927e602e80c7023a04524ebc0ad13ad27ce09989f913e605524fcc133047a27e2169c04d05a515362cc854c8a13175c2844a21818a03ba4dec04b1379287e09f809e943b0304196809e9437030450cc32f013d285e013801d01e5274e4e98070842707241094a1585060552509c56109b915b62ec856c8a57019c0fd809e8103020429580f0800f014400382c4861701a41854a1185ca0d02507c08b013a087a001c23d0005283616e8342941700bc0384a0981160882293c4e10a4d272606680e88b83021c04c821e8a3f13842b944f589ea020227dc5df0b8211f210ac1a90066013a0cec03505d20142004c283042900161d583468007000c2cc851f033a002400284fa80071394282800282b302044e48158940f072410d4a05819204c402f824b047a04544fc85010a1913de006808109ee1342294c5990a51280e1d5831b131528062b783468abb171c2ae45698a9e15a24e9c9d3010127fe02281db02de063a4c5c081068e262c27a49ed93da0a224fec9db02a927ee27084ec93f3032407749f786aa0e7c1cc41bb80be06ea4fac2110511150e2ef854293e7140428c49f18af2153c27949ef83fa08824eac063017207744ea49ed8b9a154a4f5c4a513d313042e585df0bb9279e0da89e58a66148e2de852289b313642c049e393620ec22c8c5df0b2117362e785cc8afb177c2be49e1845208d24efc22904652776198809e8a4b175c29249db8a3213862e384e093af06ac4eb45418bd215024ecc9c30949275e018804e89d71764275498988fa13044c485be93ab011403b49d389ea175c27444f989f202022b2c5c70ac9000e027800301dd274603489cf8656027a280c5c70a0114ae28085c709f1135626a852a89ff175c27f49cd809e271e04089c709b9067e025819e939704c4077450b8bb2142a2b0c5d70ac113de2ec84f69393271c28b44fb81de013c27f85d709b9065e2ec84fa8323064400a8196938f175c27a49c5809608244dec16d033d176e00b802b031d14fe2ed84c08237019408d44db89b614fa0bcc9bd0a8105de0bb81790915136626c85d29387172c297c5df0a5d135e2e684d70aa60a124e0c56f0685125624a82c106e105ce0b9802c937f0ec41a6859f0afe0d8229cc5e90a7114c6298828709ae154a4dec5e90a592676260899d0a61170e1138199047d163e2e1847c8aff173c2bf450f8b1e17a428749bb893613224dcc5950b46151a4dbc57b0b0b17a42c249b58b9e14c24d9c205038526c62e685cf0b3d26be1bd89ad869a0d7a4d5c27504b926a6034833305560c2a4d3c08701160e924d2c339134705341d242cb809a0b2a4d0c5670a0716e4281440388061034245499f829a03ca2d5c4c10b5626762e785e082e705c40b9848a9337013419982ca93330cf404f4997865e26560a183a493270214049815e9323126c25a498f865e0d2a4c6c09902bd262e2eb856e931317a42ed4987894a0f7c2e585a98bbe16a206ec0dd023126164c287e306fa1fe24c2c381070e1f5a4c1c493094d0e5e25d839f06aa0e5a4c0c1990369) (q (ReplayFast.packedGroup 6 0x654042809504420b54026804b009220a444f893711ee247401981af015a24cc02885ed0c4a18f431c829f07aa0f6c26e8497044e060c26780cb13111af648781ab0d791b3604b8095010a012c110834b1276255c0d5863e8d7b0254007801d14721af40ca89008d83088448e46bd812e021435e46a98d52066432546bd88760d2a341c55b0575198e12282851321195635f864f033218c2302c0e30c0918de42389e08b3706ac0d488fc850b0e4414286ab0cc50a161c8849b06ee025c04a8085009612bc1228637050a0d2c110893d0366246a142c6370d060a140cc86490caa193c2cd864a8d07025c04a8085001e007435e8195069608840d48911036623fa142c6d30d52196c3418227075e16742cf85a50a5e16242aa8233034e0a1435f834d093208f41b946bd809a012c35e4637809a012c31b86310c5618bc1a683af0b3a167c2be8589135e125415b863d0c721af61e184188d57025c04983a48d4701340d589448b370d3424a83af0b0a166a331c9690cbf025c042834a800f138c2b382dd000d19660f780a709f119360bb819e85670acc245464581b203ca2efc3610afe154a2a0c49109261e0a1e8c52d0a6e134c2ea83d1094512de24f84c685ff0bec2ef82fe87bb0eec1ee447188e211cc42f41d587860752035c4b70cf21504035460b92420b6c49145418cc61904375819900c6019c0f081e3041e05fc4f389de896f150420e81cb0c821bac21284270dea1a541c884b68a83127c20e81cb09661bd4320842b0dca14fe1e183e687671274259406b80d619e20eac43707cd01ae03586f50936072c0ea806900c60c540488083069509b6011819e83ab0e4425a406b8cc6191403581d50d62116425e856b0b96124c52686b883ab191403584bd00d2019c36a8a1d0da2116c260853703a909ae23e81d18b020d7a035c64500d607420eac18913bd07460e585fd092612f403180670c160e1c25385cb0a5e15ac4ef81d503a22142126c5cb130501ae126864d049a191425e81cb107601ac22d856b0b96260c1c0869c83730e94266406b892612f4034806300b2019c03285410bba15ac2d085cb094e0e0403586c1143a1af2035c22b037214fc46088a310a22504136826b00d6047c53c831706420eca2a0c06900ce11643728a1d0d55093632281cb070e09342c084bd00c6008400880e301d20d8423884a7105e15042e5424d897a174c2ee89830cb1072e41d81cb0cf209343224621846a0a4629b85d5094d093631d808f0046067c148828b0cc6197c310882d0c32092c126463b80c6019c0f0463587be189e2d685328c3b089c11a41cb8cf220ec0e5861d0bee189c32f882c8c4f17dc148828d0c4e044c31a461d80460724008818f0c3a023c011819f0392019c477863b035623e231dc06500ce22d40478023033e0a2c53d86cc8c3b023c011819f0392020c03381a9035e087c48946158c8210ac37241cb811e0724041821f039509360318065106a18620e5c1b9048a1bd401181c900d20044033824d03961bbc41b424d837201a4033824d0c3a287431d884b0b96211424984a70d46044c30a484b8a5e08ca313c08f0046067c0338065111a22e445f88c3047a06ac31346ef832628743774845897a189c32c8185133a277a366c8690d9a17f241ec5cb0a5e277a0e5c06300ca073c0e5883c8c7706140c4863a90630eec1ef482d80ce20c4416811f0242219a416c83100c6019c416811d10891b3603180671096047c467461d8d9a1872434c8fb112e08f44774861869e0d8242fc36110b308d4423c5370b0520de031806700ca20dc45a81cd116d20d641c823d10b2222c09188349077023401080f288031004245483980c60194456885d024620e2418c06300ce019441d88af0246217a26dc4db09491b3608986cc8a7f12f429f461980c601944188618907f124c4304831906221a409088468c3320fc4584615892608ac25e86150c160d3c1c389830b9614bc27d856b13be0edc1e9817f07d61862430c241094e136e26d85d48cbf008400880e88cb301a4033845908b6196432f46c9805e01444fd85b68cb3287432c46a38d460e1c36444d989b20d8241fc861024620fa418c11d023e20c22a0c52f0ad6075411c453f88b206e429f8541049d05f60bd817d091529f60b184ce94f702f4148821a94f303240404a7780c20c8427a4a75836624b212bc14704ae046a539c0bd14e3050c04f4a6f86760b42536c1fb03ae29ae0b781c294cf299c04f806504c111162228304822b04c4064811494d3147c1a145e5807e1792533c067040a027a532c44f13510e361ae838c94c7134426f45278a4e06ea530c1cd14bf05940dd4a5d843201cc0f049b3828a0354079422384ae26ca10ec2230112087252dc9b50aa529661a6837906c1295e12284b48b5315f42d483dd08ee0d7a2a2c545136a278252ac1c104c129461be8a5106c1294e1e2844c94a316042e984a6949f172c253412781c6049a526c37d094d292e0e0844e9193070412d42538452094a0e2c16f038922a64f484a6824b017402d815302490e6e1a7839a9123018c05b809e911f004c0c74133826604c445441338266223c09c88c8826704dc099813b1121292605f815e915304d409988a89433050c05f8a18948f048c0364a45806a02b40d982e900a5290e1e5844c8823) (ReplayFast.packedGroup 6 0x13418980948007013401888490146000c505804d0092224c062804b11ae140407788e11476025647182e511d1000e02688490146012444980c50096235c04a8093010a006c31e811b04920594470813703ee08f407780030a0a06a42a688d104de0a0410d81c903ae058c46d41658036024c08d8249012a0214026828b04ae236c50381638096013446b816503e2028c0dd852909e216da073c5ef009a012403e8893018a012c46b80930036275c0f584dd0a4a13fc07788e101ce058c424863d04ae046c46d824914c1058e2f7807d009a012c46b89d709ca13540f581ab015a0214007821300ed039e02680491126031402588d713ae137426f819709d602b401880e702c623a447182b500de20b442488db13fe234453e8061061e239a0b1c04d067e0b9436f407d8bde013402580490156197c0b181dd042a01f4095889d1156229431589d709ce153c1a242158bde0b54026804b0092085449a88ab12a203144eb81ab03d6137427f85b90d4625ec2f683a0842b17bc055804d00960b9431581570a32138410a89d712610856026894c83bb083c0b1865f0bde02ac07082d5009a012c02485eb020a041c1f18613126a22ac4668517022a09240ee8281051627cc4b641dd80920134455804b126a00c404a809303ba0e840fb883a83bb012402688ab009624d405580950126021410a890b0436077453681c910ae250c0368a0509de25b228bc12b018a02ac286850909c2140410a80ef0b7a089c28b43e38126006c08c43a18256031405584dd09c613fc27a851b0b72055c1d083e282c7197c2f780ab01260214026804b0092006c0078123023a210449a88ab10ae2334095807702360724124884513aa07644858943042a058c0f88526908b006c049811b0492012402688ab009624d44a8884513ae06ac00184dd12da149412b8a5f128521062f7809300360b9408c8840908b013400d81eb03ee07c44a58257127d210608e804d1195184e3158612907709fc4b6462b875618aa373c1230dcd20b602f816509a11b9e052806e8d470da41bf8383000e1b6a2f7c65f0dce0b942f786a3009a258c08088849053074c03846e7809a17bc4ac86a3020221fa2f7c2db0bde1a8c4148049114e040442d46a38d461b9c02682df10591b9e351804d12ca0b6c4af46bd8922129a351c0490d461b9c35e8107048a264a373c04d110e0b6c44146bd85aa1af43738698906f0b9c175896e906b25ec1728970905f12944e18234905b0b9c4ac482986de1b0a377c2dd05b60b7c4bb46e787060dec35946e5893612c2370c9d90c390a4614889e08dbf238c16e88e48dab06a448345ef8bde1b5a369c47304691b462e5852f0c39197e16a865e82d305a40b384d28d9b0eec22b83de8d570f0c1f446a38036003c074468d8c46054c3434441888210fc33dc3c307d517be34685ef020219ea2f7c5ef05be0b6c31582d5012e02141a589768bdf001c2f7862b05aa025c042804d069625ea347c52f04711a3631582d5012e0214026868d06962212346c62b05aa0b6c32f88808cf7025c04282d5009a18ac1a5864992c60b6c4ae462b85aa001c16e83930c5518f631e88b30242212231ec123023a2102315c2e505d601344b845ef87160dfc36243e3800e0e4a1c7c0e9020903b642585ca8197062422d83e2800f032c003863d01da12bc1c78095010a013402582dd124618fc11086a2871f001c1c8869081db032c07686ab071d03b631e800706ee032c1c8867b0d1a1a24324868b0c56089c1a6868f046614d42c085a106be0ec429680b3044e08cc2998523093218ac2f785390b0a0dc41b9831901da0a7c5208199047e09a414184f5130213740ce468f82fe061c1f6868e8c7b091431e86c1893612ca31ec007072218f434846a9806a0144331c2bd0ab6137a31ec663086a18f407086ad000e0ddc36046638196001c1c880970126013434886ad0dc20adc1d282dd12e512561a684948c7b001c1c88663019618f435446c18dae1b9c361834d092a26dc52c46a98cc6001c1bb80490d1a1a24082868b02a226fa331c0070722032c02683ad0c0b1814344463d809a0b74172887e8c4b1aa431743ad85ba0b944ac438f809a0b74176897e800f001c065899109360914258863f009a012c007801d075a0b7449b838f0352065448643ad875a10ec34843ad812a0214025800f003a06541d688f7035e1b021d6c095010a06a40d582211201001e31f800705fb09144c8400781960cfc0268007075a0bf421c86248bcf089c2f343ad81960bac348438f886a1892003c0cb009a012c1758007071e248c24d84b10c7a1a341d688d701fa21cc1ae89308c7b0254042800f003a10ec0ca82210d990e3e19f804d0d7a0bf421d800f003a065404280950442012c024838f113223c41b5863c871f012c02481af0d860dac44a4033853e2902003c0cb067e128404a8085009a003c00e866305fa10ec0ca82210d9a0c64175804b009202bc019889506d60e3c2c680068067012c02481af00662264028836b09c616341c746cd809a012c47a81af1231198e06582eb0d11032e06586630d591af634883850dad198e36b83790d8518f60c386ba8c4b19840cc86e6850b195c0cc86de8197126c14284b10cc6003c00e86cd087610e40ca80cb0c7e06a435e41838c4e08ca065c00f003a))) (q (q (ReplayFast.packedGroup 6 0xf415481dd07b60fac14286388553012c45e8051023a27f20eec655135a18920cdc6d7121e066c154849f073e0774365437581c618720eec48d0702129c2e5836f073e04e41ce81dd0d3d0db6049801b0232222a0eec57d07022964328800305020134025836d03ba0664439893686db24340cc81dc8553127c246864f044e084c25385cb0ba217242be85b30a721a64001864f0d7e04e41ce86310caa109411f8263099a11741ff83fb064a11dc1548361058a268446e4271845209420cdc90f091a127c0cd864f0d7e089c3188655084a136c121419b893e1b5c1cf86cb0dae0e8c4878381050212341b684a70b9214e42c28375058219841138243107e0fdc0cc819b115612f431082710062152c270805486db1b5c1cf836d009a0124025889d0ca2235e0cc863290e701340258101020621cc46b80e301ca2446055815513b60142487c49b0de122b61c388ac921b0134025892306de24aa485ca6300a5136626c84a28db7292c0e088ae8893084c35983790db5039e01b80e6814f115c2244039814e00e22a6c0a50a9923fe09588dc91f70b9401a8050842f086410b809e88d3127c23484c891f3038c4f048f7852623d61008a7291e309e413b809e91df054c1d848e983ca078c10b81c68a17142c26f48e78792062c1f4425d829e0972447c027111d237606280f08fe708140e345318a6208ca3eec20903410f761ee87f30fb9166e46e859b11e523960c281b491c706144ef48dd835e2372470c949035624b246ec59b122d034e06880d3091512c61c884b091b706cc0d689168bcf09942f348d18986122a467c42908561cea466c84703d51d061a7874087bb0d3c1ee48bf84f622fc12d447388e60f7a135c49304d50f464f8834084d7089c269826b07a2172411983d9094522ae24988aa9197211c1b1458f844e12642c7444987761122418c18710611cae0c3872a90630acc31388308307060c418480b897612e4405488183320fea3fdc9bb067a184a3f2c33507491f661c8843b0dc91f4604e82070371156619e83a4870b0e141bc87bc899f133c2ac82bc8f77089c12047b78fd611643b245ef844e124c11f438b8f6e17bc1c587ba8f8b08b412d47b78f6e22043e247b78fa21f941c187b68f8b1f141bd87fa8f771f641bf87ba91870194033825e8d230cf44ca422f80061a42116c22d045e00b2445c88b1169230613a8294917f081c26448b7813a0e9245ac275099522ce22c875a8833061411944178832105c19d82ca914b061415943a187422292425c9870b9611e4425447388e6060a458c04300ed22be243825a915b278c253474186aa1d822d7c1890e81135e26b84a487bb0d543ec41d187ba07442d747f3869a1fca453c537114d0d7e1c282b706bd22ae11384fb149d229e23982328e8306143a048a584ea13da1b2c85906c917861dc84970bc11f7e113849709a51f4e3e987de8dcf1b9c52c48a3869a21a6434861c81db03b44c1489f8936131a443c48f110d22660c482b3844e08ca158c2b10565225e1be83870fe922561c3889381c621fe238887e911b18744e184a29117120c4d54887883e129236fc0e30dbd171e2e3836289ef13dc2654841848e04122d5c4b90776115c2d583de81db089c07646979082129a220c0030d2d0fb622083ec910b089c11b488393da129a3e9c3810fa5215e25c83bd091e13ec42b438986fa0e243de488187121f0a2f0c2270bc2187243fc4a70bd7172c297857d0bd521a6423836090cf05fc1f5485f817e0d2a42dc0ed09510e8613a83a090af172c25246d38ad614742e589b50da61292424c43507862122428c4350a7d212624e8414908b1c9407187ea8f6b14b4119438b87020e2c3da48418d1e172a41bc0e3106d20ee0c38752906f054c30e8a5b05111efe1a687be906b26d42c9482d802e0652414c13d052d1f364d884a88f7f038c2488a508da31b444c146e78b061b7e29b861c8d6f06341f546a58e52038c3f746a3827a027a344c385070e1f3232fc38706f21b1232cc1fb044119260718365108e08e2315c0030d110e8626684cb093e0e82309c49b099517d606780e88bdf0e141c383790f7d17b639284570e4117ae1b085c788f608d22dec9e90951039e05880e68b73016c32c42af86760aba2dbc31d0b8d0b8e19f82e2807300e4414454d806e291a294c0a9146100160598004801302c400442b5862e0ad2293c1490231149601b86e68a2f050c5244505814616da129c05d00be094a27bc48304b513c613a84c883fb07f40d24013804e004c0ca44ef890e10621f1c3c507d10336066810e87430cdc103844b08d50d162b9834285db011c07442e385ba02520c9c16f03250ad6150830284df010417183d90579086e1e683090899085602e80c9026213da109c2130d4a0e0434c4213870e0df435b40e78246039a0ddc1bb095107ae1a7835e8377172c1a781ea8007197c00140ef85b625e2001c00305c20b7416d81bb01de0b544bc84af072507ae2be835e83bb18bc07185f483770b5404b808506961bbc001419785ba19220b2c0490215058e09c836f01e103be00182db05ba197c4ae400385aa025c042804d00060eb41a5896281cf074c03640038006013432f810300f9025604a82e505d225f204ac96f05da25d203ec8371069000e2f7804d00fa237c07388dd0006) (ReplayFast.packedGroup 6 0x5ce023817281e304c4078406d839a01b2103c2070896071203ec6ef00f90eb61d68962841308240d243c187720f042674687877218a2328c331069516fe2308a428b5b223c176424b922a092c48f43238646132a2b1c49313d511e613a832311690d0e18c834287bf16fc26085ad0a6e11e41ef444587021af2205c40b06e50c8e14a82930abe1322162c32308890ab615682ca80f7158c26f82c500f60142320c18707c208e231ec1c103c50f8631383e08c5b01a419a8a708c3305243f246158382114a03bc0bb00ed181e18d813b09e9033e06781188c0302c43004603816628d2222c2a1088907ee1838a4280a700d4172805283af07ec0eb460183de13e22fec3c507d517de0978a7688e7030423945e7866a26522a2c32f074913be0978a0289630bc42f44473840227720e3c0ab00a10016273854f000905f60be81c6843f0bbc4cd41d783ae087a0a5c14b01e5100609b840088df02f450f4455862e0a841824407825a07b427a440180be07cc27c4053815e014a175c0b5068d09c62a2827085c3101c20042d3897212ec25e879e84ff028c364426d815e0bac328426186760b4a0d4c9f10685002e00582c4828f051c48481a91259051e0d681b111e503f6130814704b5006600c861501fa075400c8641084a1baa07ec69501fa0062110c22106fa0e1c35c42218d3a0e0435341cb869a0df41b040fd885e190200cc6f50122009400c82cb083a02561c886e480d71074170809480331bd40e5801900d617dc0318065083a126c37284b1020618b4170846e80d7107408086e48033072c035841d035a06cc0d886e50442023c046827f00320244041826d0202040c07e86030c02179c2fe40fd80c6019407e861910721154125847284431074372849b035a072c00c808d0122020c047826d00c6019c03284b10202040c13084ef0c7a181a0e5c019011a0244041808f04da01ac20e808f01060884154864080d7107434381cb076601aa343c275118503f6031806700ca22e4426811f0242234c07e886e8c7b20e422a811d0242210a30dc52f056511be31e846e8c0f17dc30d84270c0d13be24184ee8b0f127c1e585868d0300ac01482308be70f0c2f9467f88ae20c22c2c42b0b0919de0338069143919be1e4818b07d5198e4fd85048cbb0c1c22646558926276415946519422014223cc4790465191e509823c8b3f116c2cf463989d614920f2c07303c918ce50980548c6302bc47d462f84261b120f8c03f03e118a624b88808c4b2794472462184ea1fec30989bb11ee2302227c3cb08c2113a2f9c1750835167e0c483708b0f118420a4585830e0dc22afc33d11e909760a4825c8a4f227c50d89ba81b7070412f825b01b6149a2a5c0350542198c285c0a300a513ce235833d0995136e47884ca88df11bc419445588aa20aa239c0e30cdd11be435811f10c5115642e811f10c9107e20f84550ea9107e237874d083e1d3a237c4250856206222ac81f08422082223c42d103d09b6136809e888306cc02b406d805e01b2078c0c901e10fde0be81c2875f04ac48843a3821a0534066415983da0562163c2a7063e0b1a128c02f00a108ae11582508407157c279419f878610d41f4417582ea080c0cf439986660aac169400d801a0d5a1b9c20b03490dc61b8846f08e50dc642584a486db0c5c1a14357847e090c09b80f0857726e41cc42a991b62382142c39511750a0609e8065017e273a08dc13d023505de0bb81a2822f00c4063811d0156045c2858050848304e41b488dc847b0c7c15382c4842b0b9c51641f1853e0b641ae82ba83370f14227416987222642099c9e1010b211c52c40418796292a01ec49b007a01041bb80491326091c0864041807a024c0428169042a0a04099815f000e123436b81f1093e1bb422086650d660b0c16a85f300961a341a68227076216742cf85a50a5e15f42c48555056608d44d6837303360a241438041047a209427d81af015a0902099c169042a001c3328227007a0a0436b848d00921acc1a683710b0e1624297859f046a04cc1d8428182d2085400386c4842b05a410a849b0d89085624d8169042909061e0890a842b1b5c1cf86ce83e3126c3434169807a07c40b486d70d020e7c33f41f182d21b5c246847f094e172c297857d03e212ec1cf88a90c9e0acc0bf869903d60f6c1f586ba83e3123425385d50aaa172c29784a1007a194411382b30c4205fc07082470096012408281510512083c2cd8632833703141ab837282d31b5c24686c3007a129c2e985a103360384250804902d107762cd862e8337129c2e5857d14b21884113864a826703840994169876204ce0a88840807b025c04983a5121e1b5c109819b06da123424f84a70ba616842e485390b960a04099826309860ebc1d880b303ba00f425d85910a86123423f864f0c8e0d541cb8229133e13ec1808447036e115432e403d800612ec2c285390b22150c2978227047e090414286bf0cee0d541cb89f713c2277c4cf837102d20a9c18f803d03e20852142c19902561644297805709ba138c27f851b02aa187408e89f711b9077632886cb044e235c11f41338126006c08d80490266123424f84a70ba616842e5857d0a5e0a041d783b10166000c36181dd0cee191c314866b0332296407282a883bb000c246847f097a27844ef88a902fe)) (q (ReplayFast.packedGroup 6 0x5fc2e485390942091c21781a704c6099435f83ed0c3a0384249822703aa134c1f58199090a121c23f824302ee096c075859b000e04121bec1cb06fa11d426c437d88460df2240c1cb092612942e5852f0e260dd43d444758972115c2b14449808e064a215c1870565069e24982b309ae069c2f7442584221d9a211c4570972124c4544407869a215a01dc0a3007501b6051806c842b0f1c1f3417d84aa05f201dc03b04290eee0588406876b04bc301422f918608ba13ec493111909ee24083b482f309f413d817886fb11d43f3426b8a3a173435e88a909261cba0e5c1cb0892109429380e307021b420e5c42303aa14fc0e5842b0ea21d1425c83bb04d61d220e5c7e70e42038c1ba85350b02072c3fe426b86fa0d341354555935a1c6a2a1c78b070e1dfa212c6f9084a1c8a293c5270e6914fe3c6842b0e6914ae1978331098d0d9611383648a4f10943c744db844e1dca26cc8970fa512462478490896b1e241c3877c85930b241d244918922124c3c04423896a108a1b2c0e306c9134e3f48811112a1c8a25ac4b5083a14fc02544b5883a14fc214874c88f31f2c22c875e88eb224c3904473813222da130c261144a131a224c745084a1fa2217c7450e96225437c442388461cec21287c8884710bc211874e870311d4224838108e511d61c3837d0fee10943a344738fc2109439f44498faa109439e44478116026c0af4445829e027a20dc34d01c61ae41b0422b86aa08aa049c09314850fde27984c8814f169c2bc80a68437118410d82cb0b0d0fa6044898c87ab132c34884c887831a0415643b5890a12243cf406584ea22d42ac84c88007000c032438f80060fa20b9c00302e50c8e001862085c7000c19142bb800618b2144c00313a10a060018472849f000c26d42318006149a117c0030f89085e0018216845b000c478421380060a02107c0030abd0776001822c836f000c29541798006299a0b2c003112104ee0018a188217000c4cc409f8006027a016c0030059012e3dc804b003a1f1c38a87c301c60594085813b003e1f043e4834f0bc21de20b2c0e3003a17742c08a590f7904ee22b87ca8217116c3af40939336106a026c1870772089c3ef87b480971ee4049804b09361f043ca8a5706ee0132049c0930f71025e071871481271e543e087a70e2a038c08981790ef1012e3dc84470095013631b871480971f3c3e387950f821de41a7801d0926012c13584a30fca172c1e983d50b51012e1be87bc808307044578614807b266c2f9401f88c2010200ec4bb0f81003e23084b6800f02f432c40038096003c122804b001e1b5c003839d007a000c25a861304ea0e44315868b0cce1814099401b88da11d426c400f8c7e08bc36b800f0d661b3c00d85350b0200740718622803b1acc1a7865f06c1006e00786650d660dd4311400f8dae007400d800f0d3e0e1c449860e803b192c1c388930bf1006e4c183870d59003e007803d0dae172c297801f003a277c00d817f030e124c24786570d92196a00fc04b012e024c1d288b4803b19ac1c388930bfd006e2e5852f007a006c00e82490452238c4ef823102fe172c2a185c90976012c04b8093003e006c1d283590996122c131828b076e093c26981b703be1d02007c00f0d8a199409d86230d660d340718868801f00f436b82e3009a129c2e985a1001e012c0a883b1073a132c14783c102fe03b4330404d85c61b5c02683770702059432780e10215012607186e6801f012400d800f071d04ee224862e8097012c11740b5844e1bba025c04b0276012400d800f132602d209dc3910de102d6074810680971b2c05a86850b4a1b5c34c84450b9614bc024804b020a038430e864a8097054436b8699088a17542aa821300960a24107864b01da05fc0ee410b844e20bc20e82fa816b08bc16a83f70d0a012415d80e101ca1b5c085810506ee054423c85a505c6129c44185d30baa16842aa83b5050e0c6c05a813b03da014426e85f109e916961fb86f088f3012c1d8859d0b4a14bc2aa8289041e11e433282b302fe166c321447985c622b215dc3f708f2012415d447986ee21fc36286d714b2160c29b861d0cc90fde0b4822e8783012c2cd43bf877e0f0212cc48b04b20fda1f4c275118611e2171c4910926193a077c2e301de25f20bec20502f90f2647e84af120105b61e4816d07d1019603286a2888f111c46787c70e9b10bc3a644478f9e111c3aa4345863a0d12277c0b309dd20c651c809d0e610bb617683ea9057261440b880506f21fba2ecc05d0bb12096043809b06951f9641e84a28fa309d412d463385b618ca39bc21d128d1cc6060834a8e5b1cc439b83870e5918ce51380350c651ece0e0819a8f3f0ab420d46c3908e21820bcc61d02f21b0a377c493105d1bb61ce88ee8dd70e1c43046c9886e1aaa314c3bd0c51005e014801701d10aee007801b0d9108ae15d822a8d971284123463781c618da364c0e90215013e051804e8c6f18dc43046c384ca08aa0c1c18703051afe3cd80e30e211aee38780e30f3107de3d784570f6507ce0fb81f312291ae642382368d4f1c843f38893103d05f6241848902f91a7606b814a822f04a408b4441815a1102346c0990d191a560d58a748ca30304328425181460942285c02f0a150d1605883448307115c0c141d188ae0742346c2770fa1) (ReplayFast.packedGroup 6 0x22ec48f80d5005e245c03680a104a2137c2758256817f016c027892712560c6c1da80bb80da013c49380a1140101b6490804f05ca249a027c0a10176213c017806d00a2182c184892f0182245c05d884f00da013c34a802f0142014416a842280db0c24497806d0c160b54490842305d224b2036c0bf11aa0c9406684e30a36137c27584dd0a1202fc46a80bb109e030448b80a101120ca4438812301ce15340aa806d11e60724141891514d605bc48f8249044627e445d432989be13ac184892f0176213c0608917066e0ca21a3c11f019e22ea19bc27f007207240e688f3040e2452194c4df09d602ec42780c1122e24941948923003a0bc415489210822152c01c81c9039a0f3c479844912290ca6192892909ba1584184892f0176213c02d80bf11aa030448b831f047a0eec1b38328864b02fc46a8309125e04b405d884f066e21c419282ef00390cde31c84de825b04bc09683299256131448f43259246138c28d8309125e02fc46a80bb109e030448b80a1064a0c7c1b88925098a186448f88bb050628da192c4dd00b60eec48f84c51256002c07b889a86130c2449580870a890c2605f88d5025e02ec42783290142030448b81ef124216e42708a45125a094430583090962173c0e485da84af01c40e6825712290336095889b017e021c066430980b600bc2cd89cc8587126c44f8a290991093e257895283830dec24a40419192070436d804101b6120c52e8337049d08fe29b842a83cb16040f2420b8bb617f206fc485090e037a0d9c05f1455068603e801c83031704414417789420fb200ec01d0e29039626088a713d50076072801d0f9e072c3dc817708e1039604e87c7078a00743e783eb07ce05fc20e86550ef1027600e814f0f9d025e1e18435093a105c4de809d04160b2c424401d812e1e5424d801d0f4e09141c7401d8ef2012c072875f003a107421a87c90e7603ee0cc81b2803b1cec072875f0ef2012c00e88a50a6e1304517847881cb012c39d88510936012c18488e703421f2437283770d821ee43bc8227012e1e543de848101f6040408180e50362106c38a40e58332089c349823f1272228443a88d904660b0c06280e5015601440c08a628613025c3ca804b0f721de4113849b083a10d43e4873b047e0dd438a423f892e0664299852d0b6614e411f8263099213dc22e86290f9508be27b83f6836722941088624812f1f0c3de87b9012e04ca0d6c57d0a5e157c2b541ab835a06cc0d58938835b25540d6891880af02ac02b41dd81660d1a009c3e5002503f62a7832481bb0f143d981c10d6e0c2411781dd14aa03f406e88d087830f0416543fd88420ee41fe4423881229ba1edc3170b890c9616b8342856b155c15a400b89fe15841b783250016058a1c1c749084a1eaa049c46101250df604e8a0886e708241b989ba84631944118437192460c94495418d874a131a03ac015031a01d42fe88e885ff005c17f41bb82fe17f20bcc72701c61fb2061c1870b5501de03980c2808b011403b402b805620b20aec2c90cb9053e0a781bb000e05740bc865502fe018c24984a50b9614bc2cf851c82f306ec2cf800706fa1c2c1c1837102fe018c3ac84bb0ab20f6a031c1c10c7a01d4039830900c6077411780fd02f20c1e164830708a10f6e2cf8756870706ec2cf870b000e1d6c00f878f110e172c297857d0abe1dfa1bec5410e16136c41780e30efd0d8e1dc87de837706ec0a7c3cf083a072c214804b0942107c23083cb029d06ee0dd84570972158c22b84b90942108c2de41bb86fa06ec1b1425b84b61c221b1c79109261954370818706c506ee2bc815d82ba06ec2368493070506ee0ae84a50b9615ac25d84bd09ae1e5c44a879c82bb1504252815d0b961afc29789df030e0f6c26c81ba89af12ec26b457984ea13da1bec59f0eb61cac32a427d8f220df413e44db8452136a2afc0e304720f6c2e343cd88421a1a184c3cd061113de0e080db09ed032e31380ca85631a041584543897a12e43cc42ed81a60bb20ddc77f0a8606ec3c2447181c611c42f584a28ab3038c369453f81c6232c1ba451d8eca0dd438244d98e8a0dd437c415d905e1b84114877282b7056c0ae846489af12f438644d38cc6013a25bc7e90fae0b043dc44b591661e421f1c41d07c6072a233c4610335119633b82c8882b16fc21f433186620cbc26643a18c320e82049c3cb0125029e05386cc8593119c232809e801f127c230800f099212d42cc414f893e12dc2648415029e0b22234c27708d10cd624f84610b7e003c264833504f20e9225ac3350b7d05b60d183f102d9114e20e8a2f039511363468a6a885f208c22b881e8713114c226846714d506860d087dd085d05de1c48176891f123c24984b48817111c42f422184421ad436e83790d8d0c26184845287eb283c39843f38676131a1f8c1750816066a1d6c3ad07e60fd44b343ad92460fc449741cf92460b7449340ef91e6213c0e7891480d701ac0774197832e0eb2240ca2114de227a1d9c435076511d6100846a800f001c385877f0f7e1e0a217c20b0991108e2c2872c8707150c2de437d8e06038c3b143638dee038c3a14007800e124c0e58227108a20ba12dc42b0ded079623b836283c7019c03181e2834f079404f41778fae0e0c3dc400786fa12040e58655092612942e5852f0c3a)))) (q (q (ReplayFast.packedGroup 6 0x7202fc64700a1014e49385291241011e0048871023a031c49485e5124100ee000828906560024438850d13f200ec48b81b703fe092a01dc12900020a24023892f016200ec0ab891f040a014c494805f12460aac17789a914ca0f2c166405f82520174193860080a70cac1d483a51255011e100820d122e00ec48f404382a200241bb8108807702c450a40398c62147c1ed40378012043a01ac2510146274a004c03500120c3c036884f001200d4195803700da0b5413f81c90b5900de16a884f04a2137c275800111e609fc01c81c901de245c2e081b6806b00d401b80f7125100de01b8043109d00de01b892d003200d41bb806d05f6248449282a100120b5401d82510146137413f86a90aae07241e783d911e6011c07a819311aa245408f81cd058a22ec48b892f028a08042dd4037806a2494004806d05aa0bc44918043109e00dc1b3892b065e268a021c043139200d64928921001201b416a889b00a60bd4178892912460dac01a823d0ace15a428184e701e2071c45d88d5027a033a029c89b124a248403682d5125a014c494805f0086011c42788f3028e0f642a540539242002403682d505de248c18f8071006e014c3194071801201b4177892306de01c4495407f865e00d44918019000202ac09583af033a00cc26e83ad0a1213d426281e7123e027c1338149022a22ea038c00900da0bbc491831f124200d449682a100c20b5402a84dd0ac2155c16383ef075a131448f80ff11aa0eec48b8a3f08860c1202fc92d0032226c004806d06ee017c1b4892b021a04ec28b846905fd017e44d892100da0b5401a805509ba13fc078805e80ab015412880538552051c4ea884e801324840048929124e014c49583a7063618c4273854f0b89014e000806d001224a417b83391322088400b805314490026493806d05aa00041bb80ff01ee235444d807112460bcc490892d0c62006427284e109aa021c4958083117601fc48b82a90012247c1a2810b125d021e31884e70a9e0eac18d85c481070ce40a483a480ff18c426f855b09ba13fc00c8035124604ac0598001104e017406480f11396126403f83b509ea24ac18e8317125e249408582af0556247c11d808309a20584016804704de23ca041c2a3054a162a03fc63109ba13fc4e584e70a9e00d400081e700fe020c48f81dd075624ac19c84448107000413481f3075e047c42781d9116101c607f88d5124e02cc03682d5124218c4273854f068501b6036807101fe2352038c0ab124200d400b80710bd2248c305829f00a2137c2ad8073813a0af2038c921124e0b9449089270c62139c2a780ab0686248c4cd836d124901be172801c80db24a44c8838a80bf17d445d405786360e9c13640538746050c04f846902bd013e31882a10d06137a01bc64704a100be07c889a800b0c7418d892f041e24aa000c037109e02e448b89a7125600bc46a804f124e01b402989150002076c2cd800500ad014e02f8052800300dc42780b9122e269c495802f11aa04bc027892707560c6c000848709061224050808902f6070c12c82551176247c02e828302b100de4d3892b005e2354097804f124e0eac18d806d01420d042ba851b02ae00dc438802f11aa021c1a34037809e249c4d3892b005e23541d5831b00da028401b812307a201ba017c9a71256000404580870112059405e884f122e020c43880730a1a00bc0e481cd014e245445d813502f6070c09080c70bc500be03984ed010e02240458165109e00bc050807080e7021c044808b02ca01cc4274083810e02240458165109e00bc0008483091201b402789270106034405f80c102e205cc14e8195031e0f3c0e489210826080c15e40c1810e02240458165109e00bc05e891700da02842cd88f30a16074c26f84eb00e102fe05e8917010e02240458165109e01b40278927008e166c47989210a16074c4fd84128177045c45d40b781ae03ca053c001090e120c24480890392073412c89148003269c02789270116021c044892b063600041d583a711aa24a40b280bd109e245c0538923016e0bcc21182d104f6100a05bc06d009e249c0508a690175029e49580a7124a021c044808b009e249c1d588d502ca213c05e8917063602dc0e481d3039a23cc48a8207038a24bc22181ef0b6e117c2bb40b7810e0224045804f124e0eac46a8165109e0c6c03680a103521412053c04f124e0eac46a80bd122e021c044808b02ca213c18d806d054e029c28284ed09d215942ab823d073e0c0a053c04f124e01b405080890392074c0e688f3122a071422183050aae2702039c06d09c20942029c1e909dd0006027892712560c6c00080a7124a02dc42780b9122e07bc0f480bf125e24542b984e100e6081c490859b00a502de495804f124e0c6c03680a1142201b412840a7809e249c18d806d016e15cc2b884e10aba15b405389170172094442740a783de07a405340bb8d2a142a053c06d014e110449640a780da013c493841d124200d402982a108aa0af40d780a6816f01b4027892701420d02000c04f124e24ac18d80bb109e02e405b8917017e2354027892700da02842b9856f09c20ed40008050817f01b402782eb124d02ee027892712560c6c03680a100b602ec44d8139131502ee02d804f124e24ac18d80a10116022404180bf11aa11bc05d85d90c0e) (q (ReplayFast.packedGroup 6 0xfc421f849f012502ee0ad829680e701cc059c0ed096902c6071804e815f229452d89f48143062405040ab85be0072054c3c50916082c1ac40238046133a053c023077d0036011800c814b038c3618236814719bc2fe87f28143116c1ef409f849e255204ec05700a100661ea8018812f1fc43c287db100e1b9c071871c8117172c29780688113120c3e8868d093e09d423584cd04ba06e2020c2750081021e1c882fc810b0b6400e401184f2086400883070459020e0c3881c8103038c0998a590eea1b7c2c1407d80fa0bdc00e406189b608ca02ec0850471016e4ef877100161ce2011c02300ba008c02d854108a6129202ec14f0dc5016e2e5851100ba016c30f81270d5d016643382b28047020c02c80610d421f8c33e80230a1e0492030c05d00b6049c03085130ca626d41ba406180ba018402d80808107017403086110c1212ec1cd85930b2a26d42ee85fb056618340bf834d0b1e0edc1e983eb0c2d02061cd850f024d016636c86f300b2017402d824501021a84191867304a6151c28a81270c21020602c824505fa0e4401185970a92094c19180230b2616242bf866d0ce219a41a7839f06be070433a83b30dd1008e02e806107360e5c34d40118022008c33b819503c501fe06588988033170400c407980f2002a03dc37b003901e610481fd052501ce0e580e480e327843d0406b8812283444f406993be1e82033c2270bae187202fc3b90856061c210863480af038c02ac187047219040f2853480a7166c028c6f90e8a038c3a4874b14b2160c29b861d0e69013e361861c8087010c10d404789261eea021c46303f5007e230844f003e06fc161400988c2127c2788008807f21f425788888077025c355403980d6007201bc197003900d619c83f2806710dc517402f82ea27140ef40258ef61cf44528760803309cc14b400988d20022005c199000100261e1846714d60faa002c86d035e21da001c08d0292037c01640019242002c494800105aa00244388031000a000c492835d009e249c178801909be015200cc00910e2002c494835d00062494150800100620b54341400b80020b540028003124a0bbc493800b124100060128927003200041a540258006249449082a1015e0b9404e86a8803324840028003124a0cb419c892712560b9431880390f7a13741cf82b4800b006400288d5005e000c4928923054e002443880f9006224a416f807b0ab600d200cc00511aa248c019892906ce24ac0128923006624a416f8019124100ce00288d501f200be004887111360314001892512460c7c00288d51242182c021892b003200964cb89268033000c492800b8c6202bc01740059242000c49280050016249c1d580388017002c0028003124a00244388313109e029429285f709d1002e012807903ce00244388921007e000c4928005064200dc02982d500a2137402b892300660d9c005892911360bd4023803b125a245c00c82810759015e16a800910e20004177832d05e224a449682410032226c01d809e80a72484001801d05d2182c496832d05a21024206892f14860ab40fc81f5123e05f448a403b800624940a2828500e1009603c800910e2248401f8003124a00ec44d8053004a248c305805e804b079c000832d0bd20b443de802505d228cc496891f081207e44974053801221c4490803f00062494002832105aa014426e84e30ac21634513892305de24a41d4838c808f00040f681e903de247c48a892f00ce288a01dc00910e223fc01bc50309c601e40048871124200fc00080510c160b54196834a806b07c44904005800a054401b40059256001401d81cf125600d4000898e807724ac000803b065e00d41a5403b800624940028923054e00d4490803b0ae2249c059836c8077156c0048871007e01ca01ac2d5000624940028923063e018400488710002248401a832f05ea24b40558033033a00641d684dd025a13d40f3809f0292053445d889b023a01fa01ac921000a248c49380b30c6203f4273400582a20012017c4e70a9e0db2002c009134a0412001c00910e200ec00188d50622213c0918053043e0c44427800311aa00244388123124200fc30580348007011c427830f124201a40008927015e18c426e802f12460ccc1558005013e0aec0018141125622ec48f831b0bb207e40f9892f08960c2a002c0690076249c017892306660e644cd82f3125a03e444d83ef124218c427285b509c20b940578377104e0014154843308620f5c13540058132000400281ff036e247c2008914805f00ec01783190076015c490863109ba13fc27080af0002058c4958619057622ec0f3805d026213e202bc00910e203140174047808e0b544cd860a808f0024438804711760484490803f0069011e02d803b001221c407c889b018a179c4958139008e084c0f3805712460dc41b780a30101015e10f803a808f00ec07c889b0bce24ac09c800910e2031402d8921007e000449380a9008e0c6c49183331336000c16a82f303ce271c02a404785ae0c64021c16306de141c2b48a26807700ec188884e8077020c495803b0c3222ea01dc05711aa020c495800910e2048c02989290086053401d84fd008d00ee28c803a80af0c0402b85e71255020e180805792522494004887100620c3402b892680e30024438813f028a02ec46a406d85ce) (ReplayFast.packedGroup 6 0x243cd84bd005e1d94360841d076602843f340418012136c001800f01c60bf41bb82350a6a16044308096805f000c007800905fa0ddc017808d011e02443588679012e01041148074805f025c001849b05c6098c017800909b6021c17e837710b22182017c087001e00243cd802f012d021e001800f010e002424d86bf01c61ac43eb82e3012e1dfc1318113073e08aa007c0030d82107438d80090e2212f404080890e4201441d98723001e1c2a044c0030e320d3417e8377005a07444d680070af60cd438583630e45021e38f800300121e843f182fd06ee038c47c85350b020d841a687f881070b2c01b4081810e000a03cc6c1000501de118800280df0ecc001404d834a068c04c8a1680970de43ff4047947a046c082404183c6085c0d34003809a011c025804100061b9a019c06f006501c6037807112b101ce039887880eb05fc052402792ba00744b14015802a009c0744073803a21ea035c78f00d6014200ec2db003901c616e801c80d7109c00e4069885a0072032c2c1003901861bf801c80bf10e4035405b892e170a01dc4350075016646f84af11d5000e00186a4809b000c402404b8006205a023c0030fdd01060018792807b08443bb40358aaa1c62019c96112b60e54462403181c61d92017c11304e100b615b801c801300241c740238fce038c3904011835e0142007c3ef00f1001e00387eb079e003c025801105fa0ddc15b8023085a1bdc1b2873280470adc04e872480230f3c02582b70006205439386890ea6020c324400f8006003c40a87eb000605e4401883b00b9003e04380078fd6001c1e78003085e001c25f83cf0bda07dc40981ad02a615442ce828704c6200430983790dd9001e0038537098212ec04b4007800e038c12d40078c3a08e40c387328007001c001400b917e08ba003c00f001600442fe817f000e008c3d080ed00e61c1a011c00b0022001c2fe817f01da08a4293885a800f17f40bf800680230f141f3841d0cee0f141f580dd02fe002c24884a50b9614bc004888f04660894054400b8012003c001846108ce294c019803c800f0e0424784a50b9614bc034838713be1e6a001c003000d00260058011029e1f9c0058003000e0024008848d094e172c297877f03760aca00dc34d0ff90046005814f0012126c35380090016053c00d834f091a11fc25385cb0afa0d8407180110e15006e23f88090f0a0934008c52f00b1002e24d87ef0022126c24f88210012123440b8793100a089c1a6801b0016208c25c83bd08fa160435283608017126c40287930dea014424f8821090605b4005824713560104088880d0eda27dc41a88a48037126c402881701021ca2008c0110936207a008c01109361d5424d849f10420f7400cc04d097e017a008c49b0f25002624d882a8007261400180230012086400c81d70022072c00d402587ca0bb200cc00f0012006401180250cf61244001827903c6085c295803509420fb417b8377012e0f8c25485cb0a5e15f401680e100e21bac14880b50edd00b6007800907c6000c0128019004609e40f182170a5600d425083ed05ee0ddc25485c90a72172c33d828b0922025c2fe82d307d60edc1478263020a03ac26d804709f60d3c3bf40238006006400780090046028c0ef40238012003c31d800304f20094250802d00460f14062807706920c3420a8a2e804700640e5817f004500b60078453004a0064001828d02a20024007818b02fe00bc13c82770942261401887f303c20594189803500b600b417c405b87260682016c437012e1244254802d00c2172c1cf852f00b61ffa018c98502fe006419a84910061000e012800307aa0a5a030c9d900d100b6060808b0951000e016800f001200941ea82950202132c05f83a5029a0064337806107d601d41e3800280c3003c1bb8453003712a42e5852f003500b601283d5001e002426580bf074a0534083808d09920064337802d08ea07541e08731034100b60048219004a006400783c50bfa1adc06981d7005a0ac450e4025801e11fc22983eb02fe123400c80928047261401284a8803705fc0308019801e002413a88c300820064241847f01121f444d5833107420fac0ed83148033003c0048275116a0f540328473134e0a5c0a4822f04be075c0ea81768013003c01183eb001e0f0c00480190396006a039c8950edd008e0bf80190012072c03940098012006613a802300320192004c00f0bfa003c1e28009019605fc248809393b20182018c4a3004b172c29780608047032400780b3093e123423f83cf094217f4447817f07121134180819b08ba032c066846501e602ec2d680bd145e041c049837705aa128c04b85cb0ba212ec297857d0b2216cc03483970ffe009434b834f03d60e6c01880c7014e13ec1fd83f902ce0a7c01140cd8166003c06485fd089a066c2e080ba819710741f340bb898602ec00740c9801e02cc2418275135617f44478181023102ce4c2848d101622a44c2847f001e219c05940c5859205740c640c18f9a0ec205fc4cb067a1322007c0c10942003c20f80be8183072c05fc985029e1c8423887e68037261400d80bf0f6e224c4c284910946172c29780c10e1e116437d40c18452030420c84590ded03064c2827d0dfe1bf42038700817f26142de4073930a01cc00dc4bd0972150c35d801a8127))) (q (q (ReplayFast.packedGroup 6 0x14d42c080e300360d82002c009083a0094028802b005a015c385807f0cfe1c1400f87248007022402880030012023420e8081005a015c0454003810e0006002800300a2002420e80a100020034045400380060004044400580ea0006000870b07de01440008005017206640048021014200ac38f838507de02cc009871a800b0004001872080030144000800500121074050800d000e038c1f7800b04c6005c0088234802f001c23d878b02a60a1c1c285de801702840048023000e038c00b823513c208940058772802f001c071801180220d343c140118a6a16041b083850f15003600380e3092e06641ba80670a6614d413185b30b02027422e83fb07fe11dc29f808506c10016004841d000e038c028800100061e3424b819906ea019c299826304ca16cc04e845d0c52206c27b87a280030144000808b000a002420e80fb0e1600060028185000e038c11c85330a46002420e800d04222604000400d80220112002c0470e0a1d6c00b8005106e1da2002c0e30eb61da4373809e80030614004802300421074039800307de00143bf878d0f1602841c280a70bb6098400040038056003407180030e150036028818700061e2c02e8782800701441dc8421030e000c00c834d06a20d4c0cc81870842125c11383b905720d6c442868f0a5a148429d85b1036a016c1ab8243001a0f341fe80ad0a0204dc0b583270365009621e8008802b0204004c03f0012014400a878d0efe00b403480570e15005604b801506aa014400480250fce01a406180190fd6010c3f44025801200940168032804b025c028804106ee00240f585830a6e10ac019401580a2002404b804106ee1f5c3fe8783005a23342154009812e01041bb802b00121c6c0588782801300d40088015008200941bb80090e1601ac3c781530061002601a8015017202cc01586e701c6002405a8028802300ac00880750092022a01ac09700820ddc3f1878b009e038c38f40338e421ff440780490f1900a638d80510e4601940d5400387c20aca000c0030001009608180008047024c000402180b2000200bc0070df9002617c8008802b085401d401380ca24da004c00100fa016401c40018012029404a8001002e00940528095000201e421e80150122002401188250c8a03cc06b848b07ca014a000c079014a002404a89b30026168c0798825000200944cd8033012d004e009800901ae0364170809c8027023c004869d029603642458023014a0254014802100f2017c009802500ee014a012c0a5012a00da011c0a5012a0024011808f00f2101420780250c8a209401b40258c9a122c04c80b6804701340044017859e0b44014809b01e5005605d80b500490026004806f002a00240288023002e041405e80af004b00041688070802f005c1678037016a009200ac1a3002a00d2012c0a50552166c04880248013008c004843d00f100d60d280a90209008e04a80a48013023c052837700aa1074040802300a2002401380350ffa1b9c3c640358f0e228c3fa4009801200aa011c051011e01540408023014a0ddc015802d01c600d4385823f0b05007603d80610fc5000e01e806d003a000a01ec94d0156253a002c0050079027e00283828007027c001405f80be000a01dc03b000502f6002840a803f000c002801e817700141be40b986e6000a05ac005106102ce2408002815f001422340a9800a0fa2053c3c9000502964c8800281471fec00140a18fb2000a04ec9bb000502561c88002812712b400140918956000a047c49d0005023600287a8811700143894089800a1eba043c0050f61020e21a8002810310e40014075800a1dda039c00504390166257800280ab12cc0014047800a1d72022c0050f5901063728002807f0254001402b800e1c62013c0070e2d004600287aa8003000c0b48003000200444b183390676227a008c2bf004d0006000806f05a2009a000c0010056020a000c0510daa00040018011076600fc0fe8946807f01440d78906802301440028907002206bc39b4011920e00fc0088946807f001401f88550172014436a89ef000100fe0e4890709a606c436a896b000210f420780268063000c240806500b223b2003c0070efd003e001822702a60acc298853504c616843768612800f00140018227001e1ea43f18153012a107421d87e700a202bc0c18187000e14c413182650c261e6c06d8764801f001400187d70fc6018424d87a902a61dfc02880af0eca00c43f3800f04c6099430984c90ff61e6c1ce80db11de00bc2ce817f0c3500c600280030f5202bc3b28227030e01a4298867f04c60994003861301b61e6a017c003033e11d427981bd03bd003e00280030f52089c14385310aa605fc29e819f00b61fa2002c003048a0012004c02d00a900160018081005e1b0417e8009000a005c07f805f006e0fd414d4005800600bc00483b303220204020800f0d820bf41bb8005007e01d44834005810200bc1fa8003005e00241d9819100a2020400786c1000a166c03a840f120a0074481400980060204020802f001e0024028848100e603840718031096e06144b18905111e011402388530242231a039c0030102120401782fd00e603fc2d6808707ea00da043c051053208242cd407380060204240807280eb038c2d780308083000c19f8041090200da020c0030082) (ReplayFast.packedGroup 2 0x154414381530e45002e00280010012020c00587e906ea1c8a006c00b000a0024041802300a2000413184cb073a021c13287a5001a14d42d088ef0e45003600480830146027401182b3114a05fc3b58063005d002e0028009010600043c74007803a1ffa002c005004e1e34003807b0ff9001e390802706ea)) (q (ReplayFast.packedGroup 1 0x20443c7800f0e45002e00388188013204402587e8800f0284002c0050012020c0008007000a0024041800110220034002800901060004043800b0a5e) (ReplayFast.packedGroup 0 0xa00540008007000600240058051030e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15338 : (runProg 6 (evenMask 217) (s15338,get4 s15338 0) p15338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h110 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s15338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1165 71),Z2640,(R Z4068 u78 78)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z7147 u98 98),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,Z1606,(R u121 Z2956 121),(R Z4438 u109 109)⟩,⟨⟨(R u76 Z588 76),Z7518,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1871,Z3425,(R Z4932 u78 78)⟩,⟨(R u26 Z866 26),Z2248,Z3713,(R (R Z5476 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5866 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1233 u84 84) u120 120),Z2670,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩,⟨⟨Z334,Z7225,Z334,Z334⟩,(R u1 Z1666 1),Z3071,(R (R Z4559 u106 106) u109 109)⟩,⟨⟨Z657,(R (R Z7589 u28 28) u98 98),Z657,Z657⟩,(R u7 Z1992 7),Z3509,(R (R (R Z5044 u56 56) u78 78) u120 120)⟩,⟨(R Z966 u84 84),Z2406,Z3762,(R (R (R Z5569 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6925,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1364 u28 28),(R (R Z2718 u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z7333 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1773,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4608 u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z7646 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z2052 u38 38),Z3589,(R (R Z5151 u84 84) u106 106)⟩,⟨Z1058,(R u57 Z2522 57),Z3835,(R (R (R Z5684 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7059,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1498 u94 94) u125 125),(R u127 Z2862 127),(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨Z440,Z7454,Z440,Z440⟩,(R u4 Z1828 4),Z3353,(R (R Z4682 u56 56) u120 120)⟩,⟨⟨Z811,(R (R Z7745 u28 28) u98 98),Z811,Z811⟩,(R (R Z2159 u46 46) u58 58),Z3642,(R (R Z5268 u106 106) u107 107)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z2584 u58 58),Z3876,(R (R Z5769 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1172 71),Z2645,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨(R u71 Z321 71),Z7163,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2963 121),(R Z4474 u106 106)⟩,⟨⟨(R u76 Z595 76),(R Z7529 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u102 Z1903 102),Z3441,(R (R Z4962 u78 78) u91 91)⟩,⟨(R u26 Z882 26),Z2256,Z3719,(R (R Z5489 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6435,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2680,(R Z4134 u84 84)⟩,⟨⟨(R u7 Z338 7),Z7262,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1675 1),(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4570 u106 106)⟩,⟨⟨(R u7 Z707 7),(R Z7593 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1997 7),Z3524,(R (R (R Z5054 u56 56) u78 78) u120 120)⟩,⟨(R u4 Z973 4),Z2461,Z3776,(R (R (R Z5614 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6939,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1447,Z2741,(R Z4322 u91 91)⟩,⟨⟨(R u1 Z398 1),Z7367,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1797,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z7695 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z2069 102),Z3596,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨Z1076,(R u121 Z2542 121),Z3858,(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7073,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1558,(R u127 Z2869 127),Z4375⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z7469,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R u4 Z1834 4),Z3372,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u1 Z827 1),(R Z7760 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2196,Z3651,(R (R (R Z5295 u56 56) u112 112) u120 120)⟩,⟨(R u7 Z1132 7),(R (R Z2608 u118 118) u122 122),Z3881,(R (R (R Z5780 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5844 u56 56) u112 112) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1193,Z2651,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u71 Z326 71),Z7185,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1649,(R u57 Z3021 57),(R (R Z4502 u56 56) u120 120)⟩,⟨⟨Z599,Z7559,Z599,Z599⟩,(R u110 (R u102 Z1959 102) 110),Z3452,(R (R (R Z4976 u56 56) u78 78) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u76 Z2288 76),Z3735,(R (R (R Z5503 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6892,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1282 u90 90) u91 91),(R Z2689 u56 56),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u7 Z342 7),Z7298,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1703 65),(R (R Z3118 u122 122) u128 128),(R (R (R Z4580 u56 56) u106 106) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z7605 u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2013 71),Z3566,(R (R (R Z5095 u84 84) u91 91) u112 112)⟩,⟨(R u4 Z986 4),(R (R Z2477 u46 46) u64 64),Z3786,(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z6972 u28 28),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,(R Z1470 u30 30),(R (R Z2769 u118 118) u125 125),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨(R u65 Z421 65),Z7404,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1816 u107 107),Z3319,(R Z4652 u112 112)⟩,⟨⟨Z758,Z7713,Z758,Z758⟩,(R u57 Z2091 57),Z3615,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩,⟨Z1083,Z2563,Z3862,(R (R (R Z5754 u106 106) u107 107) u112 112)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z7097 u28 28),(R Z270 u38 38),(R Z270 u38 38)⟩,(R Z1577 u63 63),(R u57 Z2940 57),(R Z4387 u107 107)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z7490,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,Z1850,Z3378,(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7799 u98 98),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2210,Z3690,(R (R Z5422 u91 91) u107 107)⟩,⟨(R u7 Z1141 7),Z2619,(R (R Z3963 u56 56) u120 120),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5854 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1222,Z2663,(R Z4100 u78 78)⟩,⟨⟨(R u71 Z330 71),Z7216,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1657 u128 128),(R u57 Z3034 57),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z7581,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R u7 Z1984 7),Z3471,(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120)⟩,⟨Z926,(R Z2318 u46 46),Z3756,(R Z5547 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6919,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2700,(R Z4166 u84 84)⟩,⟨⟨(R u71 Z363 71),Z7320,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1732,(R u62 (R u57 Z3129 57) 62),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u7 Z723 7),Z7616,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2021 71),Z3572,(R (R Z5106 u84 84) u107 107)⟩,⟨Z1032,(R u57 Z2509 57),Z3823,(R (R (R Z5669 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨Z194,Z7037,Z194,Z194⟩,Z1490,(R u62 Z2781 62),(R Z4348 u91 91)⟩,⟨⟨(R u65 Z428 65),Z7421,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1820,Z3337,(R (R (R Z4663 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z783 u12 12),(R (R Z7741 u28 28) u98 98),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3632,(R (R Z5214 u91 91) u109 109)⟩,⟨Z1105,Z2576,Z3868,(R (R Z5759 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z7129 u28 28) u98 98),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u127 Z1589 127),(R u57 Z2946 57),(R (R Z4412 u56 56) u120 120)⟩,⟨⟨(R u76 Z579 76),Z7501,(R u76 Z579 76),(R u76 Z579 76)⟩,(R (R Z1867 u68 68) u98 98),Z3385,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z7810 u98 98),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2243,Z3696,(R (R (R Z5451 u56 56) u91 91) u120 120)⟩,⟨(R u7 Z1149 7),Z2634,(R (R Z4062 u78 78) u91 91),(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5812 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1167 71),Z2642,(R Z4072 u78 78)⟩,⟨⟨(R u71 Z318 71),(R Z7148 u98 98),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1614,(R u121 Z2957 121),Z4450⟩,⟨⟨(R u76 Z591 76),(R (R Z7523 u28 28) u98 98),(R u76 Z591 76),(R u76 Z591 76)⟩,(R Z1893 u38 38),Z3427,(R Z4933 u78 78)⟩,⟨(R u26 Z873 26),Z2250,Z3715,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5869 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1234 u84 84) u120 120),Z2674,(R Z4114 u78 78)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z7228 u28 28),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R u1 Z1668 1),(R (R Z3092 u58 58) u64 64),(R (R Z4560 u106 106) u109 109)⟩,⟨⟨Z663,(R Z7590 u28 28),Z663,Z663⟩,(R u7 Z1993 7),Z3512,(R (R (R Z5048 u56 56) u78 78) u120 120)⟩,⟨(R (R Z967 u84 84) u91 91),Z2408,Z3763,(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6933,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1365 u28 28),Z2719,(R Z4182 u84 84)⟩,⟨⟨(R Z386 u68 68),Z7334,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1779,(R u127 Z3255 127),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R u71 Z740 71),Z7668,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z2053 u38 38) u56 56),Z3591,(R (R Z5153 u84 84) u106 106)⟩,⟨Z1070,(R u121 Z2535 121),Z3837,(R (R (R Z5690 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7061,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1553,Z2863,(R (R (R Z4360 u56 56) u91 91) u120 120)⟩,⟨⟨(R u26 Z459 26),(R Z7461 u98 98),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1830,Z3355,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z7749 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2161 u46 46) u58 58),Z3644,(R Z5273 u106 106)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z2586 u58 58),Z3877,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5832 u56 56) u109 109) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1174 71),Z2646,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨(R u71 Z322 71),Z7173,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1637,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4478 u107 107)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z7547,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R Z1923 u109 109),Z3443,(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120)⟩,⟨Z897,Z2259,Z3722,(R (R (R (R Z5491 u56 56) u91 91) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6888,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1248 57),Z2681,(R Z4142 u84 84)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z7273,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,(R u65 Z1698 65),Z3105,(R Z4576 u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z7594 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2007 71),Z3550,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨(R u4 Z976 4),Z2463,Z3778,(R (R (R Z5622 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1461,Z2761,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u1 Z402 1),(R Z7370 u98 98),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1813 u107 107),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4630 u109 109)⟩,⟨⟨(R u71 Z748 71),Z7698,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2081 u112 112) u120 120),Z3609,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120)⟩,⟨Z1077,(R u121 Z2544 121),Z3859,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨Z261,Z7075,Z261,Z261⟩,Z1564,(R Z2874 u120 120),(R Z4382 u106 106)⟩,⟨⟨Z493,Z7470,Z493,Z493⟩,(R u4 Z1836 4),Z3373,(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z833,(R Z7761 u28 28),Z833,Z833⟩,Z2198,Z3661,(R (R Z5304 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z3899 u78 78),(R (R (R Z5783 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1205 u56 56),Z2656,(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R u71 Z327 71),Z7195,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z3022 57),(R (R Z4503 u56 56) u120 120)⟩,⟨⟨Z609,Z7567,Z609,Z609⟩,(R u110 (R u102 Z1965 102) 110),Z3454,(R (R (R Z4988 u56 56) u78 78) u120 120)⟩,⟨(R Z913 u84 84),(R (R (R Z2289 u106 106) u107 107) u112 112),Z3737,(R (R (R Z5506 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6894,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z2691 u56 56),(R (R Z4158 u84 84) u109 109)⟩,⟨⟨(R u7 Z343 7),Z7300,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1704 65),(R (R Z3119 u122 122) u128 128),(R Z4582 u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z7608 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2016 71),Z3568,(R (R Z5098 u84 84) u91 91)⟩,⟨(R u4 Z989 4),(R (R Z2478 u46 46) u64 64),Z3789,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z6994 u28 28),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,(R Z1472 u30 30),(R (R Z2770 u118 118) u125 125),(R (R Z4339 u91 91) u109 109)⟩,⟨⟨(R u65 Z422 65),Z7411,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1817 u107 107),Z3323,(R Z4654 u112 112)⟩,⟨⟨Z774,Z7714,Z774,Z774⟩,(R u57 Z2093 57),Z3616,(R Z5188 u84 84)⟩,⟨Z1088,Z2567,Z3863,(R (R Z5755 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z7100,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1582,(R u57 Z2941 57),(R Z4391 u109 109)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z7491 u28 28),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1852,Z3380,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z7800 u98 98),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2212,Z3691,(R (R (R Z5428 u56 56) u91 91) u120 120)⟩,⟨(R u7 Z1143 7),Z2620,Z3967,(R (R Z5794 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5857 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1229 u84 84),Z2665,(R Z4104 u78 78)⟩,⟨⟨(R u71 Z331 71),(R Z7217 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1658 u94 94) u128 128),(R u127 (R u121 Z3045 121) 127),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R Z651 u109 109),Z7583,(R Z651 u109 109),(R Z651 u109 109)⟩,(R u7 Z1986 7),Z3472,(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120)⟩,⟨Z935,(R Z2320 u46 46),Z3758,(R (R (R Z5548 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6920,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1353,Z2706,(R Z4168 u84 84)⟩,⟨⟨(R u71 Z364 71),(R Z7322 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1734 u38 38),(R u62 (R u57 Z3130 57) 62),(R Z4598 u107 107)⟩,⟨⟨(R u7 Z725 7),Z7623,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2022 71),Z3574,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨Z1044,(R u57 Z2512 57),Z3824,(R Z5670 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7045 u98 98),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1495 u94 94) u125 125),(R u62 Z2790 62),(R Z4350 u91 91)⟩,⟨⟨(R u65 Z430 65),Z7427,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u4 Z1822 4),Z3339,(R Z4666 u112 112)⟩,⟨⟨(R u76 Z790 76),(R (R Z7742 u28 28) u98 98),(R u76 Z790 76),(R u76 Z790 76)⟩,Z2145,Z3633,(R (R (R Z5219 u56 56) u91 91) u120 120)⟩,⟨Z1108,Z2579,Z3873,(R (R (R (R Z5765 u56 56) u106 106) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7130 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u127 Z1594 127),(R u57 Z2947 57),Z4422⟩,⟨⟨(R u76 Z582 76),Z7503,(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R Z1868 u68 68) u98 98),Z3413,(R Z4923 u78 78)⟩,⟨⟨(R u65 Z854 65),Z7823,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2244,Z3707,(R (R (R Z5464 u91 91) u106 106) u107 107)⟩,⟨(R u71 Z1158 71),Z2635,(R (R Z4063 u78 78) u91 91),(R (R Z5800 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1169 71),Z2643,(R Z4074 u78 78)⟩,⟨⟨(R u71 Z319 71),Z7153,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2961 121),(R (R Z4458 u56 56) u120 120)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z7524 u28 28),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,(R Z1894 u38 38),Z3428,(R (R (R Z4934 u56 56) u78 78) u120 120)⟩,⟨(R u26 Z875 26),Z2253,Z3716,(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6299,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1235,Z2675,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u7 Z336 7),Z7241,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u1 Z1669 1),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7591 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u7 Z1995 7),Z3517,(R (R (R Z5051 u56 56) u78 78) u120 120)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z2449 u107 107) u109 109) u112 112),Z3764,(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6934,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u76 Z1439 76),Z2735,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z7354 u28 28) u98 98),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1787 u3 3),(R u127 Z3257 127),(R Z4614 u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z7690 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z2054 u38 38) u56 56),Z3593,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩,⟨Z1072,(R u121 Z2538 121),Z3840,(R Z5691 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7069,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1554,(R u127 Z2865 127),(R Z4362 u91 91)⟩,⟨⟨(R u26 Z460 26),(R Z7463 u98 98),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u4 Z1831 4),Z3357,(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z7750 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2162 u46 46) u58 58),Z3645,(R (R (R Z5274 u56 56) u106 106) u120 120)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2590,Z3878,(R (R Z5772 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R u71 Z1175 71),Z2647,(R (R Z4087 u78 78) u107 107)⟩,⟨⟨(R u71 Z324 71),Z7176,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1638,Z3018,(R Z4486 u112 112)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z7548,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,(R u110 (R u102 Z1952 102) 110),Z3445,(R (R Z4971 u78 78) u109 109)⟩,⟨Z909,(R Z2264 u12 12),Z3729,(R (R (R Z5496 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6889,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1279 121),Z2682,(R Z4144 u84 84)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z7294,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R u65 Z1700 65),Z3106,(R (R (R Z4578 u56 56) u106 106) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z7595 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2010 71),Z3563,(R (R (R Z5092 u84 84) u91 91) u106 106)⟩,⟨(R u4 Z980 4),Z2472,Z3780,(R (R (R Z5635 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1464,(R (R Z2766 u118 118) u125 125),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R u65 Z415 65),Z7378,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1814,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4636 u109 109)⟩,⟨⟨(R u71 Z749 71),(R Z7705 u98 98),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 Z2086 57),Z3611,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨Z1079,(R u121 Z2550 121),Z3860,Z5703⟩⟩,⟨⟨⟨Z268,(R Z7085 u28 28),Z268,Z268⟩,Z1565,(R u57 Z2938 57),(R Z4383 u106 106)⟩,⟨⟨Z512,Z7472,Z512,Z512⟩,(R u4 Z1837 4),Z3375,Z4702⟩,⟨⟨(R u65 Z840 65),Z7777,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2200,Z3663,(R (R Z5310 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z3903 u84 84),(R Z5784 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5848 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1207 u56 56),Z2660,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R u71 Z328 71),Z7202,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1655 u94 94) u128 128),(R u57 Z3032 57),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨Z620,(R Z7568 u28 28),Z620,Z620⟩,(R (R u102 (R Z1973 u98 98) 102) u118 118),Z3456,(R (R (R Z4999 u56 56) u78 78) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),Z2310,Z3739,(R (R Z5529 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6901,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2694,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u7 Z344 7),Z7308,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1714,(R (R Z3120 u122 122) u128 128),(R Z4584 u106 106)⟩,⟨⟨(R u7 Z720 7),Z7613,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2018 71),Z3569,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120)⟩,⟨(R Z992 u28 28),(R (R Z2480 u46 46) u64 64),Z3799,(R (R Z5663 u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),(R Z6996 u28 28),(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,Z1484,(R Z2771 u125 125),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z7413 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1818,Z3326,(R Z4660 u112 112)⟩,⟨⟨(R Z779 u12 12),Z7716,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u57 Z2095 57),Z3619,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨Z1095,Z2570,Z3864,(R (R Z5756 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z7105,(R u102 Z292 102),(R u102 Z292 102)⟩,(R u127 Z1583 127),(R u57 Z2943 57),Z4399⟩,⟨⟨(R u76 Z573 76),Z7494,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1861,Z3382,(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z7801 u98 98),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2213,Z3692,(R Z5429 u91 91)⟩,⟨(R u7 Z1145 7),Z2623,(R (R Z4050 u78 78) u84 84),(R (R Z5796 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5858,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1230 u84 84) u120 120),Z2666,(R Z4108 u78 78)⟩,⟨⟨(R u71 Z332 71),Z7220,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1659,(R u121 Z3046 121),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨Z653,Z7584,Z653,Z653⟩,(R u7 Z1987 7),Z3477,(R (R (R (R Z5033 u56 56) u78 78) u109 109) u120 120)⟩,⟨(R Z938 u3 3),Z2401,Z3759,(R (R Z5559 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1358,(R (R Z2715 u84 84) u120 120),(R Z4170 u84 84)⟩,⟨⟨(R u71 Z368 71),Z7329,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1735 u38 38),(R u62 (R u57 Z3131 57) 62),(R Z4600 u107 107)⟩,⟨⟨(R u71 Z733 71),Z7625,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2023 71),Z3575,(R (R (R Z5148 u84 84) u106 106) u107 107)⟩,⟨Z1051,(R u57 Z2518 57),Z3830,(R (R (R Z5677 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7055,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1496 u94 94) u125 125),Z2825,(R Z4354 u91 91)⟩,⟨⟨(R u65 Z431 65),Z7437,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u4 Z1825 4),Z3351,(R Z4668 u112 112)⟩,⟨⟨(R u76 Z801 76),(R (R Z7743 u28 28) u98 98),(R u76 Z801 76),(R u76 Z801 76)⟩,Z2151,Z3635,(R (R Z5244 u56 56) u120 120)⟩,⟨Z1114,(R Z2581 u58 58),Z3874,(R (R Z5766 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7132 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u127 Z1595 127),(R (R u57 Z2948 57) u58 58),(R Z4431 u106 106)⟩,⟨⟨(R u76 Z584 76),(R Z7512 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1869 u68 68),Z3415,(R (R Z4927 u78 78) u106 106)⟩,⟨⟨(R u65 Z856 65),Z7825,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2245,Z3708,(R (R Z5468 u91 91) u106 106)⟩,⟨(R u71 Z1161 71),Z2637,(R (R Z4064 u78 78) u91 91),(R (R (R Z5804 u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5820 u56 56) u109 109) u112 112) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1171 71),Z2644,(R Z4076 u78 78)⟩,⟨⟨(R u71 Z320 71),Z7154,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2962 121),Z4462⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z7526 u28 28),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,(R u102 Z1900 102),Z3430,(R (R Z4952 u78 78) u91 91)⟩,⟨(R u26 Z879 26),Z2254,Z3718,(R (R Z5488 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6411 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2676,(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R u7 Z337 7),(R (R Z7249 u28 28) u98 98),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1672 1),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7592 u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u7 Z1996 7),Z3521,(R Z5052 u78 78)⟩,⟨Z971,Z2459,Z3775,(R (R Z5595 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6937,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2738,(R Z4314 u91 91)⟩,⟨⟨(R u1 Z392 1),(R Z7355 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1788 u3 3),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4616 u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z7692 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2055 u56 56),Z3595,(R (R (R Z5158 u84 84) u107 107) u112 112)⟩,⟨Z1075,(R u121 Z2541 121),Z3854,(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7070,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1555,(R u127 Z2866 127),Z4374⟩,⟨⟨(R Z462 u12 12),Z7468,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u4 Z1833 4),Z3359,(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u1 Z825 1),(R Z7753 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2194,Z3647,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩,⟨Z1129,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3879,(R (R (R Z5776 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2649,(R (R Z4090 u78 78) u109 109)⟩,⟨⟨(R u71 Z325 71),Z7179,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1640,(R u57 Z3020 57),Z4490⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z7557,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,(R u102 Z1954 102),Z3451,(R Z4975 u78 78)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2266 u12 12),Z3733,(R (R (R Z5500 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6891 u28 28),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u121 Z1280 121),Z2686,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z7295,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R u65 Z1701 65),Z3117,(R (R (R Z4579 u56 56) u106 106) u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z7596 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2012 71),Z3564,(R (R (R Z5093 u84 84) u91 91) u107 107)⟩,⟨(R u4 Z982 4),(R (R Z2475 u46 46) u64 64),Z3782,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R Z6961 u28 28),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,(R Z1469 u30 30),(R (R Z2767 u118 118) u125 125),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u65 Z418 65),Z7399,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1815 u107 107),Z3317,(R Z4642 u109 109)⟩,⟨⟨(R u71 Z751 71),(R Z7708 u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2089 57),Z3613,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨Z1082,Z2560,Z3861,(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z7095,(R Z269 u38 38),(R Z269 u38 38)⟩,Z1574,(R u57 Z2939 57),(R Z4384 u106 106)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z7489,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1849,Z3376,(R (R Z4712 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z7798 u98 98),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2207,Z3689,(R (R Z5421 u91 91) u106 106)⟩,⟨(R u7 Z1139 7),Z2613,Z3927,(R (R (R Z5786 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5850 u56 56) u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1210,Z2661,(R Z4099 u78 78)⟩,⟨⟨(R u71 Z329 71),Z7203,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z3033 57),Z4506⟩,⟨⟨Z621,(R Z7578 u28 28),Z621,Z621⟩,(R u7 Z1981 7),Z3469,(R (R Z5015 u78 78) u106 106)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2316 u46 46),Z3741,(R (R Z5543 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6918,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2695,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z362 71),Z7309,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1726,(R (R Z3123 u122 122) u128 128),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u7 Z722 7),Z7614,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2019 71),Z3570,(R (R Z5100 u84 84) u91 91)⟩,⟨Z1023,Z2507,Z3801,(R (R Z5665 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z7017,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,Z1487,(R u62 Z2777 62),(R Z4346 u91 91)⟩,⟨⟨(R u65 Z427 65),Z7416,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1819,Z3333,(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z780 u12 12),Z7723,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u57 Z2099 57),Z3620,(R (R Z5212 u91 91) u106 106)⟩,⟨Z1103,Z2572,Z3866,(R (R (R (R Z5758 u56 56) u106 106) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z7118 u28 28),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u127 Z1588 127),(R u57 Z2945 57),Z4402⟩,⟨⟨(R u76 Z576 76),Z7497,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1866 u68 68) u98 98),Z3384,(R (R Z4917 u78 78) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z7808 u98 98),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2242,Z3694,(R (R (R Z5440 u56 56) u91 91) u120 120)⟩,⟨(R u7 Z1146 7),Z2629,(R (R Z4052 u78 78) u84 84),(R (R Z5797 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5860 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1231 u84 84) u120 120),Z2668,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z333 71),Z7223,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u1 Z1663 1),(R u127 (R u121 Z3055 121) 127),(R (R Z4558 u106 106) u109 109)⟩,⟨⟨Z654,(R Z7588 u28 28),Z654,Z654⟩,(R u7 Z1990 7),Z3505,(R (R (R (R Z5039 u56 56) u78 78) u112 112) u120 120)⟩,⟨(R (R Z964 u84 84) u91 91),Z2402,Z3760,(R Z5562 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6923,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1363 u28 28),(R (R Z2717 u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z369 71),Z7332,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1765,(R u62 Z3181 62),(R Z4602 u107 107)⟩,⟨⟨(R u71 Z736 71),Z7636,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2030,Z3579,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨Z1053,(R u57 Z2521 57),Z3833,(R Z5678 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7056,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2849 u56 56) u63 63),(R Z4356 u91 91)⟩,⟨⟨Z436,(R Z7446 u28 28),Z436,Z436⟩,(R u4 Z1827 4),Z3352,Z4674⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z7744 u28 28) u98 98),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,(R (R Z2157 u46 46) u58 58),Z3641,(R (R Z5255 u56 56) u120 120)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z2582 u58 58),Z3875,(R (R Z5768 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7145 u98 98),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1600 u91 91),(R u121 Z2955 121),(R Z4434 u107 107)⟩,⟨⟨(R u76 Z585 76),Z7517,(R u76 Z585 76),(R u76 Z585 76)⟩,(R (R Z1870 u68 68) u98 98),Z3422,(R (R Z4928 u78 78) u107 107)⟩,⟨⟨Z864,Z7830,Z864,Z864⟩,Z2247,Z3710,(R (R (R (R Z5470 u56 56) u91 91) u106 106) u120 120)⟩,⟨(R u71 Z1163 71),Z2638,(R Z4066 u78 78),(R (R (R Z5808 u56 56) u107 107) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15338 ok15338)
