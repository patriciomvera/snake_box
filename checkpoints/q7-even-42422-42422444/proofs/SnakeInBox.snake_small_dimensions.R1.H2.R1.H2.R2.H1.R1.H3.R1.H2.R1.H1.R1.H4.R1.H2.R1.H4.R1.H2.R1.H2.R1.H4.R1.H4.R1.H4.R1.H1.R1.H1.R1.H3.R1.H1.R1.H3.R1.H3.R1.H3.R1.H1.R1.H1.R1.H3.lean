import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39173 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 7453376409769309945894) (lf 90117)) (node (lf 14966579351) (lf 128649974677528) (lf 14966579351) (lf 14966579351)) (node (lf 17114292407) (lf 981890277923422272) (lf 17114292407) (lf 17114292407)) (node (lf 6376005665) (lf 8781325796003048243212) (lf 6376005665) (lf 6376005665))) (node (node (lf 9740205143287027277830) (lf 819749699509993516) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 1053928081825890332) (lf 11745419427) (lf 11745419427)) (node (lf 12027628456416746422278) (lf 1080990361923141704) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040049) (lf 7674566191972782178324) (lf 2040049) (lf 2040049))) (node (node (lf 2214731785) (lf 131950455947336) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470540) (lf 9371999926323713490988) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 8634112179761805312100) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 936849887629803542) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 94562832187416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 918834384642572342) (lf 1482805) (lf 1482805)) (node (lf 14967054487) (lf 828753600028393480) (lf 14967054487) (lf 14967054487)) (node (lf 3260685) (lf 7969759139746015428640) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597573) (lf 3252619) (lf 7969903260431649685546) (lf 1597573)) (node (lf 105563922088092) (lf 1117019159478976536) (lf 105563922088092) (lf 105563922088092)) (node (lf 4362469408) (lf 1035933474257272896) (lf 4362469408) (lf 4362469408)) (node (lf 15369789635) (lf 7453205258689818394636) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 98961684070411) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 9372062967922403770396) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 8634058123372137234508) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 882806691967041556) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7674638256168252833928) (lf 126450682986507) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 8633941016587685855284) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 5460866824533992112136) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 8781650060673777647638) (lf 8523800631) (lf 8523800631))) (node (node (lf 85231410240267290920763402) (lf 1035926877187244056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 64874877435942) (lf 981884780365381686) (lf 64874877435942) (lf 64874877435942)) (node (lf 1108007568218308758) (lf 8781442887394336833544) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211543) (lf 7674737335355692335136) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 5637341195) (lf 8781560002974881234992) (lf 1409392645)) (node (lf 15235113123) (lf 8412526031313100505116) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 9150620994035402981440) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 7453277316283856453644) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 981884783653765174) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831861283) (lf 9150449846254446313516) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509478091) (lf 1026940568519524436) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361574202983892762670) (lf 8781650059574266019860) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 1053962168901124186) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 9150503893848021368884) (lf 12953460911) (lf 12953460911)) (node (lf 7583965201) (lf 7453151213295266594824) (lf 7583965201) (lf 7583965201)) (node (lf 16712130777) (lf 828755800259641370) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888187405) (lf 1026922976333217816) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 9150639002936354357302) (lf 12416639157) (lf 12416639157)) (node (lf 51683154083914) (lf 8781541966586139164680) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227941) (lf 7969786163542802956324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 85771235688476) (lf 999910180299456586) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 8486367050803601473564) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 128649974677576) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143526599) (lf 8781559983183671934988) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 981890281211904064) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 9150503889449974857772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 1117021358502264916) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762365821102) (lf 6494001593950499291158) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 810733704834072708) (lf 1144050653250650119) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 7453178234893030866952) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 7674755346455666966554) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 125351037042712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550824107) (lf 8412634134196832010298) (lf 12550824107) (lf 12550824107)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 7969930279830390702118) (lf 548871)) (node (lf 2214846489) (lf 1026940568519524376) (lf 2214846489) (lf 2214846489)) (node (lf 17114259615) (lf 1080969471201968192) (lf 17114259615) (lf 17114259615)) (node (lf 6308888608) (lf 6272586616372495335436) (lf 6308888608) (lf 6308888608))) (node (node (lf 106507) (lf 94563637493771) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8412697168098940895260) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106338197510) (lf 1117021358502264904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 828752501322055700) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 136348770959432) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 7527091336166825705524) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8855491123045232099428) (lf 7449747535) (lf 7449747535)) (node (lf 64877763379250) (lf 7453367393773962166294) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 18143619768329) (lf 1026915279751708696) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557064724) (lf 1035927976699035702) (lf 3557064724) (lf 3557064724)) (node (lf 14967005383) (lf 8781397851398063046664) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 7969786161343779700768) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 85771235328007) (lf 891813893100847152) (lf 1204363)) (node (lf 1335331) (lf 1144050653250650136) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 1144019866924777536) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 7453223273088327909388) (lf 15504007331) (lf 15504007331))) (node (node (lf 95117487743109) (lf 1116991671687872519) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515685) (lf 819749695013699628) (lf 1515685) (lf 1515685)) (node (lf 396360752573218824) (lf 8486529206778466173004) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 62129856929871) (lf 972878684514615316) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3422724115) (lf 131948912214027) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 98961684234292) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 6272523563778688778248) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7305631313796454940698) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008792731) (lf 1144013269854748696) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957911) (lf 1080963973643927606) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 936849886690279432) (lf 5973385241) (lf 5973385241)) (node (lf 3326231) (lf 8191264183819008819232) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 126452897726488) (lf 909834889216999492) (lf 4630683653)) (node (lf 55528894275619) (lf 9150395794262824747036) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 9372062987713613070400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780423) (lf 909828289194442764) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647185) (lf 102263910105146) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 981879282807144492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 1117012562409111636) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090799) (lf 828747003898052630) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122323) (lf 1117012563415990362) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 1035926877187506228) (lf 11879686289) (lf 11879686289)) (node (lf 131955422773452) (lf 6272568599774962565128) (lf 131955422773452) (lf 131955422773452)) (node (lf 69826908110942) (lf 8781415875692177211418) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 15944663597068) (lf 1144016568389681176) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622839) (lf 864793387868880954) (lf 16711622839) (lf 16711622839)) (node (lf 14967070923) (lf 8781559980984648679432) (lf 14967070923) (lf 14967070923)) (node (lf 3227943) (lf 936849888569327652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 85767544340491) (lf 1071971072872398928) (lf 319495)) (node (lf 125906229502117) (lf 85767544700956) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1026940568519524424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 7453160227091591118868) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 5637734407) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 1053936877918912556) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633050636) (lf 1144050653250650196) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129856716849) (lf 7969741119849947774998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733704834072708) (lf 864776894657298456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405347) (lf 8855491096656953032756) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 7231844327605877866504) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7969930273233320935450) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 136347495497752) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 1080966172667183162) (lf 102816283967642) (lf 102816283967642)) (node (lf 8523604047) (lf 8191020978444014092300) (lf 8523604047) (lf 8523604047)) (node (lf 3178821) (lf 7453277330577507614758) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 7969786166841337839658) (lf 286739)) (node (lf 4362346525) (lf 1117012562409111576) (lf 4362346525) (lf 4362346525)) (node (lf 1144019870952046750) (lf 8043699256020504772672) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 1080958477897957420) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 9150566931048665137180) (lf 12416508069) (lf 12416508069)) (node (lf 1035941177349128326) (lf 1144050653250650184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 7453232284685629177876) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 981896878281670732) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 9150404814656219037748) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 9372063007504822370404) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7674737329858134196246) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 1144008871808172056) (lf 48930482233365) (lf 48930482233365)) (node (lf 101167217918116) (lf 1144014369366540342) (lf 101167217918116) (lf 101167217918116)) (node (lf 14966907031) (lf 7305676339897124077576) (lf 14966907031) (lf 14966907031)) (node (lf 3326223) (lf 936849888300892192) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 85771235328024) (lf 999900284157935664) (lf 1597587)) (node (lf 2886000675) (lf 774704903452196892) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8855419045659984740416) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7453232280287582666764) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 100060390408199) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450121) (lf 9150404810258172526636) (lf 1450121) (lf 1450121)) (node (lf 50032947060803) (lf 9371972922318135263308) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833871) (lf 7453376399873705295892) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10134659219) (lf 136348770959444) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1053941275965325364) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 7453115184498247565320) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023655) (lf 6493992588950267789338) (lf 2023655) (lf 2023655))) (node (node (lf 6862900449933387776138) (lf 981884780365135896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107859607) (lf 8634058111277509328950) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 7305793433487435923464) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 7453232293481722200100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 136348770959384) (lf 1071964475802632260) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 8043600157037493141532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128323) (lf 1035940071326974024) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040911075) (lf 7305793435686459179020) (lf 16040911075) (lf 16040911075))) (node (node (lf 385055) (lf 1080966174479351866) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 1080958476085690412) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 1080989262411497556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485287) (lf 828750302432985110) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801187861) (lf 1053967664244621323) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 1144013269855010868) (lf 132503030833297) (lf 132503030833297)) (node (lf 131955422773392) (lf 7453160220494521352200) (lf 131955422773392) (lf 131955422773392)) (node (lf 140204310388959) (lf 882806692369694746) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805813403) (lf 1026926274868150296) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 102260219117626) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 7969876235535350530084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 1026906486007955484) (lf 7969930296323065118788) (lf 1368199)) (node (lf 1368103) (lf 1053928081825792028) (lf 1368103) (lf 1368103)) (node (lf 125358017388738) (lf 1117012562409111624) (lf 125358017388738) (lf 125358017388738)) (node (lf 16711999717) (lf 6272586620770541846548) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695903) (lf 119852807815179) (lf 1695903) (lf 1695903)) (node (lf 26391299309580) (lf 8634058105779951190060) (lf 26391299309580) (lf 26391299309580)) (node (lf 13758980293) (lf 9150612001129799385178) (lf 13758980293) (lf 13758980293)) (node (lf 7583957040) (lf 7305703369191469744150) (lf 7583957040) (lf 7583957040))) (node (node (lf 30238650343447) (lf 1026906483658555416) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 9372062981116543303732) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547348) (lf 7969714090555602108424) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211529) (lf 7453223284083444187168) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 1026932871938015256) (lf 10805829787) (lf 10805829787)) (node (lf 17114341563) (lf 8855464078357723643962) (lf 17114341563) (lf 17114341563)) (node (lf 14967070879) (lf 6124994649384040972300) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 972878685991010346) (lf 1106053)) (node (lf 106113677910173) (lf 1080989262411497496) (lf 106113677910173) (lf 106113677910173)) (node (lf 532528) (lf 9150503900445091135552) (lf 532528) (lf 532528)) (node (lf 7181459523) (lf 8781343810401557757964) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 9371972895929856196636) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852103) (lf 1080976068271833164) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139978) (lf 7674611227969055965204) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14026940553) (lf 119852807913483) (lf 14026940553) (lf 14026940553)) (node (lf 1450159) (lf 864790090139303988) (lf 1450159) (lf 1450159)) (node (lf 14027448519) (lf 9150666053121420951658) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 8191264178321450680342) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 918833285130780696) (lf 1269787) (lf 1269787)) (node (lf 101167217803412) (lf 8633995060882726027318) (lf 101167217803412) (lf 101167217803412)) (node (lf 999917878626533526) (lf 7231916385199915925512) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3277077) (lf 7305793446681575456800) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 102263909990424) (lf 7453376415266868084784) (lf 872488965)) (node (lf 11476983971) (lf 7084360458003596869660) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8855464081656258527296) (lf 13624713411) (lf 13624713411)) (node (lf 6778552356) (lf 7674611223571009454092) (lf 6778552356) (lf 6778552356))) (node (node (lf 6346382602072256233604) (lf 918834388870463542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841543503907) (lf 7527136367765052981292) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291179273090748661770) (lf 9371999943915899535436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 8191264177221939052564) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 1026940568519524363) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 918833285667848244) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 8781280757807751200776) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121139288) (lf 6494001596149522546714) (lf 8121139288) (lf 8121139288))) (node (node (lf 1286173) (lf 1144014369366392856) (lf 1286173) (lf 1286173)) (node (lf 12282290327) (lf 9150611981338590085174) (lf 12282290327) (lf 12282290327)) (node (lf 2031833) (lf 8781532959386884407304) (lf 2031833) (lf 2031833)) (node (lf 3244321) (lf 7674611236765148987428) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 999907981276201030) (lf 13221601413)) (node (lf 125905692565667) (lf 864776895194464284) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1144026463994478664) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 8781541968785162420236) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187979) (lf 105562176553024) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 8043699245025388494892) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 1080990361923141716) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 6272631657866327261206) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 1117024657037197319) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607889) (lf 8855419039062914973748) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933443) (lf 6272586614173472079880) (lf 5704933443) (lf 5704933443)) (node (lf 140204243271902) (lf 999900282681540634) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88521223348365) (lf 1144019866924613656) (lf 88521223348365) (lf 88521223348365)) (node (lf 3959832618) (lf 1053944574500208698) (lf 3959832618) (lf 3959832618)) (node (lf 1794253) (lf 6272559594774731063308) (lf 1794253) (lf 1794253)) (node (lf 3309867) (lf 7969903257133114802212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 1080949681804935196) (lf 8781623070961850581072) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 9150503880653881835548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358017388676) (lf 1080989262411497544) (lf 125358017388676) (lf 125358017388676)) (node (lf 2040039) (lf 828750302298767380) (lf 2040039) (lf 2040039))) (node (node (lf 1140957193) (lf 125351037042699) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 8855464070661142249516) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9150639022727563657306) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174948529) (lf 8781442895090918227990) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256632915856673923078) (lf 1116978477548142616) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282388627) (lf 864791189650931766) (lf 12282388627) (lf 12282388627)) (node (lf 14564352199) (lf 7453223270889304653832) (lf 14564352199) (lf 14564352199)) (node (lf 3326217) (lf 7453232291282698944544) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 1144026463994478616) (lf 10671579287) (lf 10671579287)) (node (lf 17114341551) (lf 9372026955618059157562) (lf 17114341551) (lf 17114341551)) (node (lf 17114587295) (lf 7305586270103599759372) (lf 17114587295) (lf 17114587295)) (node (lf 3293511) (lf 1071957877524906022) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 8781541983078813581350) (lf 155653)) (node (lf 1826975) (lf 131948912214040) (lf 1826975) (lf 1826975)) (node (lf 17114292399) (lf 1026926274868215872) (lf 17114292399) (lf 17114292399)) (node (lf 5973352481) (lf 5903651734897633214476) (lf 5973352481) (lf 5973352481))) (node (node (lf 9731907717) (lf 837764098019508268) (lf 9731907717) (lf 9731907717)) (node (lf 12282290339) (lf 1080949679992766492) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 1117019159478976584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549855972) (lf 7969714097152671875092) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 3288473609) (lf 136347495497735) (lf 3288473609) (lf 3288473609)) (node (lf 95119165653132) (lf 9150666019036560490540) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465227) (lf 8855473108646722584676) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 972878684648833046) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 918828887084204056) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557179428) (lf 100061195862070) (lf 3557179428) (lf 3557179428)) (node (lf 16577667271) (lf 7305658325498614562824) (lf 16577667271) (lf 16577667271)) (node (lf 3293453) (lf 828759099197227040) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3187075) (lf 8191264189316566958122) (lf 1204359)) (node (lf 864779649745649808) (lf 1080992560946429976) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953526449) (lf 1053947873035190336) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 7969714092754625363980) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 98965375320116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 810742495758942252) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 8855419052257054507084) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 128649974677515) (lf 1204243) (lf 1204243)) (node (lf 1433767) (lf 8855301945472603127860) (lf 1433767) (lf 1433767)) (node (lf 16040714443) (lf 5534653800828964536328) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 6051252716781923729434) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 1053941275965161496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 64874877435926) (lf 1026920777310175286) (lf 64874877435926) (lf 64874877435926)) (node (lf 1777753) (lf 882806691161735176) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7969885240535582031904) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 9328820248) (lf 7969930285327948841008) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 8486313007608072929308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 9150639008433912496192) (lf 15235342531) (lf 15235342531)) (node (lf 125909249589412) (lf 7969786150348663422988) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 139275) (lf 1035927979182309430) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 9371810775139363586092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 1035947767908483156) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090855) (lf 6051225692985136201750) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7748434236364146507923) (lf 1080983764853276683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 9371864822732938641460) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 7969660047360073564168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16711884985) (lf 7453250302382673575962) (lf 16711884985) (lf 16711884985))) (node (node (lf 144131132739452940) (lf 1035930175722176536) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 136901614297269) (lf 9371999931821271629878) (lf 136901614297269) (lf 136901614297269)) (node (lf 51683154083866) (lf 7674755336560062316552) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309861) (lf 882806693040783396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 918820090991050763) (lf 1071967774337515594) (lf 1105927)) (node (lf 12148056197) (lf 8855301932278463594524) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150469) (lf 131948912214088) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143526567) (lf 8781587004781436207116) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 9371864818334892130348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633099844) (lf 1144042956669141076) (lf 43985633099844) (lf 43985633099844)) (node (lf 9372026984762097385646) (lf 828753600967917590) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85771907383428) (lf 774704900767711256) (lf 85771907383428) (lf 85771907383428)) (node (lf 3557187619) (lf 9150611980239078457396) (lf 3557187619) (lf 3557187619)) (node (lf 1728707) (lf 7674539163777948139528) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 7969903251635556663322) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 126450682888216) (lf 1302559) (lf 1302559)) (node (lf 12550824091) (lf 8855355991966666555450) (lf 12550824091) (lf 12550824091)) (node (lf 6376087631) (lf 7453151215494289850380) (lf 6376087631) (lf 6376087631)) (node (lf 3309873) (lf 7453250308979743342630) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 828759099868315690) (lf 155659)) (node (lf 4362346527) (lf 1035947767908483096) (lf 4362346527) (lf 4362346527)) (node (lf 864793395251757214) (lf 1116998268757803072) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 5906235424) (lf 6493947545257412608012) (lf 5906235424) (lf 5906235424))) (node (node (lf 221195) (lf 94567328809004) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 8486484144393913319452) (lf 15503646887) (lf 15503646887)) (node (lf 13893165251) (lf 1144042956669141064) (lf 13893165251) (lf 13893165251)) (node (lf 60480320979018) (lf 7453223277486374420500) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 5436219409) (lf 139647037456456) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 819754093865517108) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 9150639028225121796196) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7674728322658879438870) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233367) (lf 1053936877918584856) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973740181) (lf 1053942375476953142) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967005335) (lf 6494019600652427411464) (lf 14967005335) (lf 14967005335)) (node (lf 3244303) (lf 882806692772347936) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 9060286475) (lf 909828291610361904) (lf 1335435)) (node (lf 2617548835) (lf 6641602571436743295004) (lf 2617548835) (lf 2617548835)) (node (lf 106115221553312) (lf 8412697187890150195264) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442819) (lf 7969732107153134878732) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 1116991671687872523) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351817) (lf 7527091331768779194412) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 8634103159368411021388) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 999900282278887444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570207763) (lf 136347495596039) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 981883680853655604) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 6493884492663606050824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783975) (lf 7453205266386399789082) (lf 17114783975) (lf 17114783975))) (node (node (lf 102814874558611) (lf 100060390408216) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639143) (lf 1116992771199762486) (lf 12416639143) (lf 12416639143)) (node (lf 66526426865737) (lf 972878683709308936) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 8781559994178788212768) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 126450682494987) (lf 936856486981271620) (lf 4630814725)) (node (lf 29140078338053) (lf 9371756723147742019612) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 112155823800392) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 102260219002891) (lf 253963) (lf 253963)) (node (lf 129204361732267) (lf 1026915279751938092) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1144034160575987796) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735783) (lf 7453178242589612261398) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 1117012562409111563) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 1053941275965423668) (lf 16174686381) (lf 16174686381)) (node (lf 114912791199888) (lf 6493929528659879837704) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523792494) (lf 7453277323980437848090) (lf 8523792494) (lf 8523792494))) (node (node (lf 17594132365324) (lf 105557948629016) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526453) (lf 8043645209526441345082) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 7969930263337716285448) (lf 14967070875) (lf 14967070875)) (node (lf 3260711) (lf 972878685588357156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 85771235786780) (lf 1071975470918910040) (lf 581639)) (node (lf 125905692565637) (lf 981870486714122268) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 1035947767908483144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805189808295) (lf 7969669061156398088212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 9060384840) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 1116987273641623596) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8486529214475047567450) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584202832) (lf 6494019608349008805910) (lf 7584202832) (lf 7584202832))) (node (node (lf 98966516703364) (lf 85766739034136) (lf 98966516703364) (lf 98966516703364)) (node (lf 3691405331) (lf 9150639001836842729524) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 7305631303900850290696) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 8191291202118238208026) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 139646433034264) (lf 2080595991) (lf 2080595991)) (node (lf 12953542839) (lf 1116994970223018042) (lf 12953542839) (lf 12953542839)) (node (lf 8523603999) (lf 8781316788803793485836) (lf 8523603999) (lf 8523603999)) (node (lf 3195205) (lf 7674638259462424887334) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 882806693443436586) (lf 548883)) (node (lf 4362346521) (lf 1144034160575987736) (lf 4362346521) (lf 4362346521)) (node (lf 1144019870683611294) (lf 8412634137495366893632) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 6778806339) (lf 7674539165976971395084) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 11208532105) (lf 8486529180390187106332) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 981896874993287244) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 7969741118750436147220) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 1053954470104891403) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 837768491569725492) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 9150639029324633423974) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7969885235038023893014) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 819754091852234776) (lf 48929945329673) (lf 48929945329673)) (node (lf 101167217918100) (lf 918834385179476022) (lf 101167217918100) (lf 101167217918100)) (node (lf 16577716375) (lf 7453250292487068925960) (lf 16577716375) (lf 16577716375)) (node (lf 3178773) (lf 972878685319921696) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 94567328481304) (lf 1071957878195994672) (lf 1597603)) (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 6778798148) (lf 7674593209172499939340) (lf 6778798148) (lf 6778798148))) (node (node (lf 112710479093893) (lf 100064618414134) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515657) (lf 837764093523214380) (lf 1515657) (lf 1515657)) (node (lf 58829979623499) (lf 9150621000632472748108) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 7969885233938512265236) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094675) (lf 139646433132555) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 1080962874132201524) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 7674476113383164837896) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 7453223280784909303834) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 1026920777309929496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12282388647) (lf 9150566945342316298294) (lf 12282388647) (lf 12282388647)) (node (lf 5973286937) (lf 7453367386077380771848) (lf 5973286937) (lf 5973286937)) (node (lf 3326235) (lf 8781397866791225835556) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 909835988728627270) (lf 13221568645)) (node (lf 11611185315) (lf 9150404801462079504412) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 1053954470104891464) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007367) (lf 7453367388276404027404) (lf 15504007367) (lf 15504007367))) (node (node (lf 647199) (lf 1116994971498381370) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 1116987273641525292) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478226456714) (lf 1117018059967332436) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 7305631311597431685142) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122309) (lf 1080989263955099748) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 8412697181293080428596) (lf 12953460881) (lf 12953460881)) (node (lf 131955422757008) (lf 7969669054559328321544) (lf 131955422757008) (lf 131955422757008)) (node (lf 17114783983) (lf 891813891624452122) (lf 17114783983) (lf 17114783983))) (node (node (lf 86322065875085) (lf 1035933474257109016) (lf 86322065875085) (lf 86322065875085)) (node (lf 1116998273120780468) (lf 981886979388538938) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245001371) (lf 5903624713299868942348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 8781532974780047196196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 1026906486276390940) (lf 8781623064364780814404) (lf 1630343)) (node (lf 56628540137507) (lf 1080949679992668188) (lf 56628540137507) (lf 56628540137507)) (node (lf 112163408068740) (lf 1144034160575987784) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892581) (lf 828747003763834900) (lf 1892581) (lf 1892581))) (node (node (lf 1695919) (lf 119856096297032) (lf 1695919) (lf 1695919)) (node (lf 24741830492172) (lf 9150566939844758159404) (lf 24741830492172) (lf 24741830492172)) (node (lf 112713566560397) (lf 9371972930014716657754) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194321) (lf 7453277321781414592534) (lf 16175194321) (lf 16175194321))) (node (node (lf 84022336846697872777953286) (lf 1035913683047514136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 837769591081353270) (lf 12148170899) (lf 12148170899)) (node (lf 46734747664404) (lf 6272631650169745866760) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227913) (lf 7969732118148251156512) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 1053954470104891416) (lf 10805829783) (lf 10805829783)) (node (lf 12953510063) (lf 9150611983537613340730) (lf 12953510063) (lf 12953510063)) (node (lf 140202699612367) (lf 6272568601973985820684) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211591) (lf 936849888703545382) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7969876238833885413418) (lf 1138821)) (node (lf 106113677893777) (lf 1117018059967332376) (lf 106113677893777) (lf 106113677893777)) (node (lf 532512) (lf 9371864829330008408128) (lf 532512) (lf 532512)) (node (lf 7181459491) (lf 6272613637970259607564) (lf 7181459491) (lf 7181459491))) (node (node (lf 42334217707533) (lf 98965106786356) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450151) (lf 9150620974244193681436) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 1117004865827668044) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 828759098391920660) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11879587985) (lf 119856096297044) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 8043645206227906461748) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 9372026982006338224234) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 8781559988681230073878) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 98961684070424) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 8855355989767643299894) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 7305703361494888349704) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293461) (lf 7674728328156437577760) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 9060286488) (lf 7674755358550294872112) (lf 1409359877)) (node (lf 12013854883) (lf 810733699665920028) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 7969759128750899150860) (lf 15369789637) (lf 15369789637))) (node (node (lf 7526974222789667537028) (lf 100061195714571) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58826892337187) (lf 864785692092792876) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385855918090) (lf 9150666036628746534988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291503) (lf 8781559987581718446100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 1026940571136852058) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 8412634130898297126964) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 5534689829625983565832) (lf 7583965261) (lf 7583965261)) (node (lf 991350) (lf 828753601236353050) (lf 991350) (lf 991350))) (node (node (lf 18143888236565) (lf 102259413696536) (lf 18143888236565) (lf 18143888236565)) (node (lf 16577388695) (lf 9150620988537844842550) (lf 16577388695) (lf 16577388695)) (node (lf 1794139) (lf 7453376393276635529224) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 7969759141945038684196) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 1071965575314260038) (lf 11074183301)) (node (lf 125906229436579) (lf 864776895999770652) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336097181701) (lf 119852807913544) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911015) (lf 7674755338759085572108) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187975) (lf 918839882200645643) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 8486421102795223040044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1117019159478976596) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762366017742) (lf 6493992586751244533782) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980840616371656237060) (lf 1117024658043895920) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827497320592) (lf 9150566944242804670516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933395) (lf 6493947543058389352456) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 7305793443383040573466) (lf 3162371) (lf 3162371))) (node (node (lf 10805813397) (lf 112155286896664) (lf 10805813397) (lf 10805813397)) (node (lf 3959832602) (lf 1080966172667084858) (lf 3959832602) (lf 3959832602)) (node (lf 1794205) (lf 6493920523659648335884) (lf 1794205) (lf 1794205)) (node (lf 3326251) (lf 8191264186018032074788) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 1116978477548142603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 981870486714220572) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 1117018059967332424) (lf 1630279) (lf 1630279)) (node (lf 16712081637) (lf 7231844334202947633172) (lf 16712081637) (lf 16712081637))) (node (node (lf 2214731789) (lf 125353654517832) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 9371999951612480929882) (lf 14027432077) (lf 14027432077)) (node (lf 132507124760752) (lf 882806692101259286) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256632915856606773254) (lf 1144000075715018776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 8043645207327418089526) (lf 12550824099) (lf 12550824099)) (node (lf 14564352151) (lf 7969732104954111623176) (lf 14564352151) (lf 14564352151)) (node (lf 3178765) (lf 7969741125347505913888) (lf 3178765) (lf 3178765))) (node (node (lf 1302683) (lf 119852807913496) (lf 1302683) (lf 1302683)) (node (lf 17114341535) (lf 9372062984415078187066) (lf 17114341535) (lf 17114341535)) (node (lf 1144036915530023070) (lf 7453160222693544607756) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3342663) (lf 7453367402570055188518) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7674755353052736733222) (lf 286725)) (node (lf 1318945) (lf 136347495596056) (lf 1318945) (lf 1318945)) (node (lf 17114292383) (lf 1035933474257174592) (lf 17114292383) (lf 17114292383)) (node (lf 6308954192) (lf 6051225687487578062860) (lf 6308954192) (lf 6308954192))) (node (node (lf 79174032212100) (lf 918828887084204043) (lf 79174032212100) (lf 79174032212100)) (node (lf 15503515811) (lf 1116978477548601372) (lf 15503515811) (lf 15503515811)) (node (lf 12027736542807803314182) (lf 1144040757645852744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 6272631656766815633428) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 136348502523976) (lf 5435957257) (lf 5435957257)) (node (lf 96768634421388) (lf 9372062976718496792620) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 999900282413105174) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 94563637493784) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557179412) (lf 981884780365283382) (lf 3557179412) (lf 3557179412)) (node (lf 14564253847) (lf 7453232278088559411208) (lf 14564253847) (lf 14564253847)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3219847) (lf 7969930282029413957674) (lf 1335431)) (node (lf 105563922088080) (lf 1117021358502264856) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953526433) (lf 1080969471202066496) (lf 12953526433) (lf 12953526433)) (node (lf 15772475619) (lf 6272631652368769122316) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136398098442) (lf 981883680853491723) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450149) (lf 810742496564248620) (lf 1450149) (lf 1450149)) (node (lf 48933703852041) (lf 9150566957436944203852) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 909828289731313684) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 128652189450324) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 9150449850652492824628) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 5682227753418909384712) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 6272613645666841002010) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957988797898440714) (lf 1080962874132037656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 64874877337622) (lf 1035927976699134006) (lf 64874877337622) (lf 64874877337622)) (node (lf 5973385289) (lf 891813890416492552) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 7674755349754201849888) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 119852807421963) (lf 8781587024572645507120) (lf 4630618117)) (node (lf 1351717) (lf 8633886960198017777692) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 9371999937318829768768) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 882806691430170636) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 1053942377691824182) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 918828887084433452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1053962166686400596) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203907735787) (lf 6272586621870053474326) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 1080983766665396314) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 981883680853753908) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595533) (lf 6051207670890045292552) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708208312) (lf 7674611231267590848538) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 17594132414484) (lf 1080966172666970136) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526455) (lf 9150666024534118629430) (lf 12953526455) (lf 12953526455)) (node (lf 51683154018330) (lf 7969903241739952013320) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162407) (lf 891813892295540772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 918820095219302428) (lf 972891881070067792) (lf 73735)) (node (lf 15369412773) (lf 9150449837458353291292) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021381) (lf 136347495596104) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008828350631) (lf 828744804740546580) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 1144019866924613643) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 981879282807242796) (lf 1417261) (lf 1417261)) (node (lf 43985633099788) (lf 1117024657037197396) (lf 43985633099788) (lf 43985633099788)) (node (lf 9372022478413690945710) (lf 7453232285785140805654) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 98966516703378) (lf 810733698323546136) (lf 98966516703378) (lf 98966516703378)) (node (lf 3557187603) (lf 8634112153373526245428) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 7969687068957837836296) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 8191264180520473935898) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 128649974579224) (lf 2214846491) (lf 2214846491)) (node (lf 12550758555) (lf 9150503897146556252218) (lf 12550758555) (lf 12550758555)) (node (lf 8523604059) (lf 7674512144379207122956) (lf 8523604059) (lf 8523604059)) (node (lf 3326257) (lf 8781415882289246978086) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7453277332776530870314) (lf 286731)) (node (lf 35736342732825) (lf 1053962166686400536) (lf 35736342732825) (lf 35736342732825)) (node (lf 1144019870952112302) (lf 1144019866924679232) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 981879282806915083) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 8634058096983858167836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777987) (lf 1117024657037197384) (lf 15503777987) (lf 15503777987)) (node (lf 60480320978986) (lf 7969732111551181389844) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 9731940489) (lf 112159514853452) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 8043600170231632674868) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 9371999957110039068772) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7969876227838769135638) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 1080958476085461016) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517816152213) (lf 1080963973643829302) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161600663) (lf 828755799051681800) (lf 14161600663) (lf 14161600663)) (node (lf 3260687) (lf 891813892027105312) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 112159246352395) (lf 936849889374634032) (lf 1597579)) (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 8486484164185122619456) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 6272640659568023879692) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 1116991672963498036) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589961) (lf 819749695819005996) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 8855464088253328293964) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856897071) (lf 1071957876316946452) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 136348502523988) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 1026919677798449204) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 828739306377019400) (lf 1712209) (lf 1712209)) (node (lf 2089207) (lf 7674566195271317061658) (lf 2089207) (lf 2089207))) (node (node (lf 120409073885339) (lf 918834384642424856) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639127) (lf 1144014369366638646) (lf 12416639127) (lf 12416639127)) (node (lf 48933972287513) (lf 999900281473581064) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 7969930276531855818784) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 131950455947288) (lf 972885284000301124) (lf 9463472261)) (node (lf 55528894341157) (lf 819740898920677404) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181763) (lf 981896874993221704) (lf 42336097181763) (lf 42336097181763)) (node (lf 65427854647335) (lf 972878683977744396) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385035) (lf 981886979388424203) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 1035922479140896812) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 1035953265466703956) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735759) (lf 7674539171474529533974) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46731190542357) (lf 1117012563684425818) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 1080962874132299828) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360118928) (lf 828744803935240200) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523792478) (lf 8191147086930162090010) (lf 8523792478) (lf 8523792478))) (node (node (lf 88521223397525) (lf 105558753935384) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184565) (lf 9150449853951027707962) (lf 136902151184565) (lf 136902151184565)) (node (lf 14698504347) (lf 8781650052977196253192) (lf 14698504347) (lf 14698504347)) (node (lf 3309863) (lf 1071957877390688292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 7674737355146901635140) (lf 1122439)) (node (lf 125906229436549) (lf 1026906483658915868) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 1053962166686400584) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 5903651739295679725588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 5637734411) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 1144008871808499756) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432139) (lf 8634103167064992415834) (lf 14027432139) (lf 14027432139)) (node (lf 7584202800) (lf 7453250300183650320406) (lf 7584202800) (lf 7584202800))) (node (node (lf 1237015) (lf 85767544340504) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 9371999930721760002100) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 7453205256490795139080) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 8781650062872800903194) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 112155823800344) (lf 6375596059) (lf 6375596059)) (node (lf 12953542831) (lf 8855419042361449857082) (lf 12953542831) (lf 12953542831)) (node (lf 12913288357382577569822) (lf 5682272791614206427148) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293509) (lf 882806693175001126) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 909828291207708714) (lf 548899)) (node (lf 4362346513) (lf 1035953265466703896) (lf 4362346513) (lf 4362346513)) (node (lf 1144016572148727966) (lf 8633995066380284166208) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 7181492323) (lf 7969687071156861091852) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 1144008871808172043) (lf 1400971) (lf 1400971)) (node (lf 1368229) (lf 8855464061865049227292) (lf 1368229) (lf 1368229)) (node (lf 48933166964805) (lf 1026932871938080844) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 6494019607249497178132) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 1117004867103031372) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 9150422829054728552500) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7674755344256643710998) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 864790088797028376) (lf 48930482233353) (lf 48930482233353)) (node (lf 828761849185206420) (lf 8412634131997808754742) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577519767) (lf 7674611221371986198536) (lf 16577519767) (lf 16577519767)) (node (lf 3195157) (lf 999900283084193824) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 98965375057944) (lf 7453367408067613327408) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 9371927879724791709760) (lf 5570617411) (lf 5570617411)) (node (lf 6778798116) (lf 828755799320117260) (lf 6778798116) (lf 6778798116))) (node (node (lf 112711552835717) (lf 100060390408203) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 9150422824656682041388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979639883) (lf 8855491109851092566092) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 7674755343157132083220) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 139647305891924) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 1116991671688036404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7583965263) (lf 7969624018563054534664) (lf 7583965263) (lf 7583965263)) (node (lf 2023607) (lf 7969732114849716273178) (lf 2023607) (lf 2023607))) (node (node (lf 8043618172539944263818) (lf 1053942375476805656) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12282388631) (lf 9371927874227233570870) (lf 12282388631) (lf 12282388631)) (node (lf 8120901657) (lf 7674728314962298044424) (lf 8120901657) (lf 8120901657)) (node (lf 3178785) (lf 828755800930730020) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 810733698323546123) (lf 936857586492899398) (lf 10000375941)) (node (lf 12148056227) (lf 837755297430192156) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021443) (lf 1080976068271767624) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007335) (lf 7969876222341210996748) (lf 15504007335) (lf 15504007335))) (node (node (lf 647215) (lf 1144016568389681163) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 1144008871808401452) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 1144039658134208596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994799) (lf 7453205264187376533526) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83417800140907063963435012) (lf 1117019160754192486) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174817457) (lf 8486484157588052852788) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 6051225685288554807304) (lf 1728595) (lf 1728595)) (node (lf 17114783967) (lf 909828290133966874) (lf 17114783967) (lf 17114783967))) (node (node (lf 10537361557) (lf 1080969471201902616) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 1026922976333332538) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 6051198665889813790732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 7453376408669798318116) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 1035913683047514123) (lf 7969930297422576746566) (lf 1122313)) (node (lf 56628540203047) (lf 1116978477548503068) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 1035953265466703944) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081639) (lf 7453178241490100633620) (lf 16712081639) (lf 16712081639))) (node (node (lf 7600842271574581133446) (lf 125351037042695) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 9371927868729675431980) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 9150621008329054142554) (lf 13758980237) (lf 13758980237)) (node (lf 16175194289) (lf 7674638250666331865110) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256524826167014998022) (lf 1053928081825431576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 48384216432660) (lf 6493992579054663139336) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 1319071) (lf 1080976068271767576) (lf 1319071) (lf 1319071)) (node (lf 12953510047) (lf 9150620990736868098106) (lf 12953510047) (lf 12953510047)) (node (lf 140202699612319) (lf 6493929530858903093260) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227975) (lf 972878685722574886) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 7453376411968333201450) (lf 1204357)) (node (lf 864779649745649808) (lf 1144039658134208536) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362469408) (lf 981890277923520576) (lf 4362469408) (lf 4362469408)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 98960878764043) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515687) (lf 9150638988642703196188) (lf 1515687) (lf 1515687)) (node (lf 48933166964745) (lf 1144026463994544204) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 7453277320681902964756) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14027071633) (lf 125351037140999) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 8412580087702768582708) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 9372063010803357253738) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 7969930271034297679894) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 981883680853491736) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 9150503894947532996662) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004269683425430) (lf 7453277314084833198088) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3326229) (lf 7969876233336327274528) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 112159246352408) (lf 7969903263730184568880) (lf 2483101701)) (node (lf 15235080355) (lf 810733700471226396) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 9371972915721065496640) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 8191120057635816423436) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046280383705464964) (lf 100064886947894) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 8043645201829859950636) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 9372026965513663807564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 7969930269934786052116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 1035947767908483083) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 8633995059783214399540) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418129) (lf 6272559592575707807752) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121139288) (lf 7453232287984164061210) (lf 8121139288) (lf 8121139288))) (node (node (lf 18143888236557) (lf 102260219002904) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 9371981917422762115126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 7674737322161552801800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293473) (lf 828759099465662500) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221666949) (lf 864776894657298443) (lf 936859785516154954) (lf 13221666949)) (node (lf 12148121765) (lf 8043645193033766928412) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 125351037141064) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 7969903243938975268876) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302673) (lf 105558753935371) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 8633995055385167888428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 1144040757645852756) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762366017710) (lf 7453223278585886048278) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 1117024658312331376) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9371927873127721943092) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 828747002958528520) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 7453367395972985421850) (lf 3187075) (lf 3187075))) (node (node (lf 10805813389) (lf 5637734424) (lf 10805813389) (lf 10805813389)) (node (lf 3959767066) (lf 1116994970222919738) (lf 3959767066) (lf 3959767066)) (node (lf 1679517) (lf 828743704692031500) (lf 1679517) (lf 1679517)) (node (lf 3178801) (lf 8781559996377811468324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 1116978478823964700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 1026906483659014172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 1144039658134208584) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974501) (lf 7305631310497920057364) (lf 1974501) (lf 1974501))) (node (node (lf 3288473613) (lf 126452897726536) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 9150620983040286703660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758931085) (lf 9150666044325327929434) (lf 13758931085) (lf 13758931085)) (node (lf 974947) (lf 891813891356016662) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 810742494416699416) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 8486367065097252634678) (lf 12550824083) (lf 12550824083)) (node (lf 14967054535) (lf 8781388844198808289288) (lf 14967054535) (lf 14967054535)) (node (lf 3195149) (lf 7305676353091263610912) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 125351037141016) (lf 14966579355) (lf 14966579355)) (node (lf 12550856879) (lf 918839882200711232) (lf 12550856879) (lf 12550856879)) (node (lf 6376071249) (lf 7674521151578461880332) (lf 6376071249) (lf 6376071249)) (node (lf 3162443) (lf 7969876236634862157862) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 8781559997477323096102) (lf 548869)) (node (lf 35736342749213) (lf 139646433132568) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114259631) (lf 1053947873035092032) (lf 17114259631) (lf 17114259631)) (node (lf 6308954144) (lf 6125012663782550487052) (lf 6308954144) (lf 6308954144))) (node (node (lf 1138699) (lf 918828891312324652) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 1144000075715477532) (lf 12282355879) (lf 12282355879)) (node (lf 12027736546106405347334) (lf 1080992560946430024) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076801099) (lf 6493992585651732906004) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288604689) (lf 136347495497739) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 819754093060210740) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 9371981942711529554020) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 7305793441184017317910) (lf 679987) (lf 679987))) (node (node (lf 48929945346069) (lf 981879282806915096) (lf 48929945346069) (lf 48929945346069)) (node (lf 29140413874196) (lf 1026920777310076982) (lf 29140413874196) (lf 29140413874196)) (node (lf 16577667223) (lf 7969741112153366380552) (lf 16577667223) (lf 16577667223)) (node (lf 3162383) (lf 7453277327278972731424) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 9059893259) (lf 882806693846089776) (lf 1597575)) (node (lf 105563922071696) (lf 1117024657037197336) (lf 105563922071696) (lf 105563922071696)) (node (lf 12953460897) (lf 1116998268757901376) (lf 12953460897) (lf 12953460897)) (node (lf 15504007363) (lf 828752500785184780) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017453136196747268) (lf 1080962874132037643) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416491657) (lf 9150395803058917769260) (lf 12416491657) (lf 12416491657)) (node (lf 396360752573235268) (lf 9371927886321861476428) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 69826572574827) (lf 936849887495585812) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 131950455947348) (lf 1812111379) (lf 1812111379)) (node (lf 1958063) (lf 918833285130944564) (lf 1958063) (lf 1958063)) (node (lf 16040714439) (lf 6051162634893771505672) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 828750302701420570) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 1116991671687872536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639155) (lf 1053942375477051446) (lf 12416639155) (lf 12416639155)) (node (lf 8120901717) (lf 909828288926007304) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 7969903254934091546656) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 119856096296984) (lf 891820490707484740) (lf 2483200005)) (node (lf 29140078338083) (lf 8855247889082935050268) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 9150666030031676768320) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 891813890684928012) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385041) (lf 1116992772475125814) (lf 385041) (lf 385041)) (node (lf 90068884532267570048622602) (lf 94563637723180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314784459) (lf 1080983764853276756) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090831) (lf 6493947550754970746902) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29139004465171) (lf 1117012562409111559) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 1026919677798547508) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579089) (lf 6124994647185017716744) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089087) (lf 8191120065332397817882) (lf 2089087) (lf 2089087))) (node (node (lf 17594132414476) (lf 1116994970222805016) (lf 17594132414476) (lf 17594132414476)) (node (lf 136902151184567) (lf 9372062982216054931510) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033282596890) (lf 8191264170624869285896) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211559) (lf 909828290805055524) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 85770967351324) (lf 999913478834339920) (lf 188423)) (node (lf 15369281669) (lf 918820090991411228) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 139646433132616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 7231799298206673846292) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 112159514787912) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 1026915279752036396) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336164282380) (lf 1144046255204073556) (lf 42336164282380) (lf 42336164282380)) (node (lf 1974385) (lf 7674593214670058078230) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 819740897712504856) (lf 98966046916740) (lf 98966046916740)) (node (lf 3959873587) (lf 9150620987438333214772) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 8781559990880253329434) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 131948912115736) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 981886979388637242) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087583) (lf 7969660049559096819724) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 7674638261661448142890) (lf 548875)) (node (lf 2214830105) (lf 1080983764853276696) (lf 2214830105) (lf 2214830105)) (node (lf 1144019870952112286) (lf 918839882737614912) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 981879286095626284) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 8855419025868775440412) (lf 11879637157) (lf 11879637157)) (node (lf 15503843527) (lf 1144046255204073544) (lf 15503843527) (lf 15503843527)) (node (lf 58830449360938) (lf 828753600833699860) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10805715085) (lf 981896874993221643) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 8633895980591412068404) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 9372026978707803340900) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7453376400973216923670) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 1116987273641295896) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 1116992771199664182) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577716423) (lf 7231889363602151653384) (lf 16577716423) (lf 16577716423)) (node (lf 3293455) (lf 909828290536620064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 85763786211339) (lf 972878686393663536) (lf 1335443)) (node (lf 3422855203) (lf 774704902646890524) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 8634058116775067467840) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 828753600296828940) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552868493) (lf 837769595577647158) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515697) (lf 8043600165833586163756) (lf 1515697) (lf 1515697)) (node (lf 58829174317131) (lf 9150611993433217990732) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324327) (lf 7969876226739257507860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570224147) (lf 136347495596043) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 1035926877187407924) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 7305541231908302716936) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783927) (lf 6272631660065350516762) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073868947) (lf 100061195714584) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577405111) (lf 8412697182392592056374) (lf 16577405111) (lf 16577405111)) (node (lf 66526426865689) (lf 1071957875511640072) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 828753601907441700) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 999906881764573252) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 819740899725983772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734143692867) (lf 1026932871938015304) (lf 46734143692867) (lf 46734143692867)) (node (lf 531485236082262054) (lf 1071957875780075532) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 385031) (lf 1080966172666970123) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 1053936877918814252) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 1053967664244621396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735727) (lf 8781343815899115896854) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 1144034160575987723) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 1116991671688134708) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080978823360118928) (lf 7305586267904576503816) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523726942) (lf 8781442897289941483546) (lf 8523726942) (lf 8523726942))) (node (node (lf 88521223397517) (lf 981890277923356696) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 918836583665827898) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 5534689831825006821388) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 7453367401470543560740) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 7969885260326791331908) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1035913683047874588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1080983764853276744) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175128805) (lf 6051225691885624573972) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433759) (lf 9328820296) (lf 1433759) (lf 1433759)) (node (lf 26391299309604) (lf 8412697176895033917484) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912724082829) (lf 8855464095949909688410) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129789599792) (lf 7674611229068567592982) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 30238247673875) (lf 981870486713761816) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 9150666023434607001652) (lf 12550840499) (lf 12550840499)) (node (lf 48384216547396) (lf 7674566185375712411656) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178761) (lf 7305649331493499338784) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 981896874993221656) (lf 6375596055) (lf 6375596055)) (node (lf 12953542815) (lf 9150566947541339553850) (lf 12953542815) (lf 12953542815)) (node (lf 17114587355) (lf 6051207673089068548108) (lf 17114587355) (lf 17114587355)) (node (lf 3342661) (lf 891813892429758502) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 936849888971980842) (lf 77978150488493595035746308)) (node (lf 87045020344130017658339344) (lf 1053967664244621336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 8191048000041778364428) (lf 6913024067) (lf 6913024067))) (node (node (lf 1663115) (lf 837768490630152203) (lf 1663115) (lf 1663115)) (node (lf 12416589991) (lf 9150611967044938924060) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 1053954470104957004) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 7453250299084138692628) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 1144026463994478603) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 864790089333997620) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 9372063008604333998182) (lf 14027448523) (lf 14027448523)) (node (lf 135255098540210) (lf 7969903249436533407766) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 396334361072533512) (lf 98960878764056) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 99517749035156) (lf 8486421108292781178934) (lf 99517749035156) (lf 99517749035156)) (node (lf 1108007568621060294) (lf 828759097586614280) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3227925) (lf 1071957877122252832) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 100064886702104) (lf 7969876242132420296752) (lf 1089541)) (node (lf 15235063971) (lf 6715425576528734748700) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8486529200181396406336) (lf 13356277955) (lf 13356277955)) (node (lf 55531914428452) (lf 7453250294686092181516) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112711552966797) (lf 100064886849590) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 864785691287486508) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324271) (lf 7969903248337021779988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161191059) (lf 1026940568519524359) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1144013269854912564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436448841) (lf 8190984947447971807240) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 6272640667264605274138) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 1116992771199516696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 100617327796375) (lf 8855464076158700388406) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601361141784) (lf 7969876220142187741192) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211553) (lf 7453250307880231714852) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 810733704162213916) (lf 972886383511928902) (lf 11074117765)) (node (lf 15369281699) (lf 9150422815860589019164) (lf 15369281699) (lf 15369281699)) (node (lf 46734412161093) (lf 1117004865827602504) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 7453376395475658784780) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590002182) (lf 105557948628999) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 918828887621337132) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1053968763756265556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485263) (lf 7969714098252183502870) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83418980732527781374738436) (lf 1117021359777448042) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 8634058110177997701172) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 6125012661583527231496) (lf 6107603027) (lf 6107603027)) (node (lf 17114718431) (lf 936849887898239002) (lf 17114718431) (lf 17114718431))) (node (node (lf 10537361549) (lf 1116998268757737496) (lf 10537361549) (lf 10537361549)) (node (lf 32439015923739) (lf 1035930175722291258) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 7674755351953225105444) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852209157) (lf 1053928084040663068) (lf 7969930299621600002122) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 1144000075715379228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125357547602052) (lf 1053967664244621384) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974503) (lf 6272613642368306118676) (lf 1974503) (lf 1974503))) (node (node (lf 1187857) (lf 125353386082376) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 8634103141776224976940) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432133) (lf 8855491117547673960538) (lf 14027432133) (lf 14027432133)) (node (lf 132507191877809) (lf 7969786155846221561878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256632912558071889926) (lf 1080949679992307736) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388643) (lf 7527136373262611120182) (lf 12282388643) (lf 12282388643)) (node (lf 14967054547) (lf 828752500516749320) (lf 14967054547) (lf 14967054547)) (node (lf 3293449) (lf 7305658338692754096160) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 1117004865827602456) (lf 14966595743) (lf 14966595743)) (node (lf 17114341559) (lf 9150666026733141884986) (lf 17114341559) (lf 17114341559)) (node (lf 17114587343) (lf 828744804203675660) (lf 17114587343) (lf 17114587343)) (node (lf 3260743) (lf 999900283486847014) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 7674755355251759988778) (lf 1335429)) (node (lf 88521290514576) (lf 1053968763756265496) (lf 88521290514576) (lf 88521290514576)) (node (lf 4362469408) (lf 1026926274868314176) (lf 4362469408) (lf 4362469408)) (node (lf 15772459235) (lf 7305631306099873546252) (lf 15772459235) (lf 15772459235))) (node (node (lf 80999653353768227677749252) (lf 918833289358835764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 9150666010240467468316) (lf 1368201) (lf 1368201)) (node (lf 48933703852101) (lf 8412697194487219961932) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207784521898) (lf 7969786154746709934100) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14027202705) (lf 125351037141003) (lf 14027202705) (lf 14027202705)) (node (lf 1433771) (lf 8486367063997741006900) (lf 1433771) (lf 1433771)) (node (lf 13893198023) (lf 9372063014101892137072) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 8781623039076013375510) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 1026919677798285336) (lf 50031738707987) (lf 50031738707987)) (node (lf 30239925518358) (lf 9371864823832450269238) (lf 30239925518358) (lf 30239925518358)) (node (lf 1108007568620961942) (lf 7969786148149640167432) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162391) (lf 7453376406470775062560) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 9060384792) (lf 8191264192615101841456) (lf 4630585349)) (node (lf 12013887651) (lf 8043591149838238384156) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8855473088855513284672) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 828759097855049740) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980976582794) (lf 981884780365135883) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 8633941012189639344172) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 9372062994310682837068) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332567638062) (lf 8781623037976501747732) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12013756563) (lf 1053962166686400523) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 8855355988668131672116) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965257) (lf 828743704423596040) (lf 7583965257) (lf 7583965257)) (node (lf 991320) (lf 6494019610548032061466) (lf 991320) (lf 991320))) (node (node (lf 15944730714125) (lf 981886979388424216) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 8855491097756464660534) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 7969885227341442498568) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 7453277329477995986980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 85766739034123) (lf 972888582535184458) (lf 13221798021)) (node (lf 11611185285) (lf 8412580074508629049372) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 126450682986568) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 8191264172823892541452) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433745) (lf 981890277923356683) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 8855355984270085161004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 1080992560946430036) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 7969732112650693017622) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339626117) (lf 1144046255204073483) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 8634103146174271488052) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 7231817306008113594376) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 7969876230037792391194) (lf 3195139) (lf 3195139))) (node (node (lf 10537312397) (lf 119852807815192) (lf 10537312397) (lf 10537312397)) (node (lf 32438948806682) (lf 1144016568389795898) (lf 32438948806682) (lf 32438948806682)) (node (lf 14631403676) (lf 7231790286609372577804) (lf 14631403676) (lf 14631403676)) (node (lf 3211569) (lf 7969930278730879074340) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143286557491204) (lf 810742500255236140) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 1035913683047972892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 1053968763756265544) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040037) (lf 7453205263087864905748) (lf 2040037) (lf 2040037))) (node (node (lf 5435957261) (lf 126453166161992) (lf 5435957261) (lf 5435957261)) (node (lf 96768634470564) (lf 9150638997438796218412) (lf 96768634470564) (lf 96768634470564)) (node (lf 936861435992506508) (lf 9372063002007264231514) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 909828289865531414) (lf 974931) (lf 974931))) (node (node (lf 12282224791) (lf 864785690750451736) (lf 12282224791) (lf 12282224791)) (node (lf 6863008549520194945170) (lf 9150449851752004452406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716441) (lf 6494001586253917896712) (lf 16577716441) (lf 16577716441)) (node (lf 3244301) (lf 7453250305681208459296) (lf 3244301) (lf 3244301))) (node (node (lf 1302679) (lf 126450682986520) (lf 1302679) (lf 1302679)) (node (lf 12550856863) (lf 105558754000960) (lf 12550856863) (lf 12550856863)) (node (lf 6376071201) (lf 7969669056758351577100) (lf 6376071201) (lf 6376071201)) (node (lf 3195211) (lf 8781532975879558823974) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p39173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48161598ff08f3f04b40f5876f10461e7c8db51fd811647f2901c2a91f6148063798550a3ff04742a851fd834e1ec416451958ac2175a3d8d1950f61200e3f38802a3f71dec8fcc8230f5547de04480fd05da010c04f51f5812607f48f551f383e603d2846c095211947c60299094a227035c37491128b7f16fc384427980d209e28f7c71f0e911e363c680d6a3db047c28c80f4a3d7047c8f4c51b01e9479e1a080f4a3cb0d0c07a479990361e628f1c49b23c31ba42a151df886644e28eec7f10edd476e3d687f2a38301948e051d9837208728a7d14f01ad475e1879118a3ab047c8e851d38fe61ffe41287fea3a3025418a80f489a7025c26951cf80ca035c3c388230ede01f4002911ca39b0d4407a47f58236087a3b4c64b0ed11e2e06b87870f16208c410876f0fea01ec0038480a38f035c3c3878b104620843b787f5238e12028e5c3b90829135e04b84d6a39301c418b80f4a38f001c03e51bba376135a8e2c0390145470e3b987d4a3830ce48649118a37b140c0328433237946fe03291bd8936120a402c8050a8546ee01380f48f231e4406b51b981ae1e1c411876f00f946de032818902e946d634484bc8ed31da424351b387ae1c228c7c78701ad444e8898338a23b447413c47cda31e1f328d8c43708e546b603291aca25b44b43ea51af8ee61f82040c065010146b601e8078a3570624080830b225146a60329110a2b719a42d0512980ca456c40a87cd04ee00440029128a2b701943bb87a722b5453e8a7827ca34f01940c48178a34b45443d75135802e035c89a875ea34720543ec513b812a44ea8d0c0f30aa1467e09891828ff71f9c3fd519d8f12035a8bcd179042d466e03280f9013e01ec8ccc7730efd465e67584b319510b0e04682c2a32b206c3eb5193901a1f9c3c251918fb2463e40a8782a2df024408882fb22dd25d64ba89a316960534522497592ea052c0a78a8092eb28040a889748f1f1e3c06b50c786c20e123e8c7d1218e0cd28c6c1fb0829462e1b383daa293043c8a447958f2a20943b851898aae1c228c3c51d01e9461629485fa8edb04343b6510d81ba038c886518380de07fc1d68180a303109408a821ca2ff0d841c1517d90461f428bdc41706711f2641087c8a2f31ee43b9c8210ee545c60349170a2ef062410b476380ce1d8a8bac11d04491e8e07884148ec7035c3c587630f4605ea8aac7d322aa0cda8b9c04f215145c601d80788efb20943be5115a22a0cda8b7c057017145b604680690462457c16287c722d720943e9514fa29e1f228b4c06922bd459e0f281bd01ae02843c388230ef5452e07e82ed066d1db6048804d01711da63fd80d70eda1e423aec7c50f9a1d743b4876f0ff2452a8b2c78b01ad452e8a5807ca2c720843fa51618f9a20543fc515f846209e28aec4330911456e03c800302e5456604f833522af1df48aac8250fbd454e04b851701e945368a680d6a2a320843d1514f90421e2a8a6c78d217e05ca3f1c7690fc5452e0038482a29302440ec910ca28f208c3cf513180ce44c28a2c067007a04040c4911180f2035c888876ea287206c3d85125a24a1f128a0c1eb02e544fe19183bca27b208c3e247ad904a1eb289dc23305c51fc641187f0a273035c3c587630fea120289bc0d70f5a44d64128788a267109c20841b5812606d2898c12d225f035c3c5912d8ec61e8c0ba512b826206023d2c7a510361f2a894c17300f2449e3cf912590461dba3dbc21702aa1edc891c8250f29446e04a911aa16b025c85a51218ed21f3288fc6110d1544763e680d70ed21e3a88dc31f05bd06de04981b6a23308c413b41b7827206da88bc335222b035c889c7dd2223208c3c3510f854a10aa886c0550171442e06f8414a2131c643a551078e3e1d2a882c265219d440e04981b6881f1c6439d440d881e03bc206423d81e2104211dc23b047a1c5a880c53f0c0943fe38d8738a1fb066c0e250fb8e321d3287cc329083143de1b68392a1eb1ca41e38744a1e708dc01a50f18aae170a877c7210e9943b6109841aa1d7084420d50e987a21d12873c5470df543968718716868b0d641a280f4a1c700bc018862ea1c3090419082dc8aa70c7c16d45498a9203842a950df8e420e8286ec01d006211ca86dce5505da40da86cc3e9012a08cc18f82dca1af16442c48142a1ab07d410f50d3871a04d40b0459f887e167a868c0970a3e10fc26b50cf87960e42866c6530e2d432e19b90c98f8a431e41187dca18b0384078821ea17342e42ce50c380e61cc424850c18fee42fe40d87a4a17b1244329865d0e2d42ee1b78390a17307dc39685faa16f039c0768034846f08d411b8716a16b148426b50b38e8616e2042c06d023a0212858c52901e942be38587110b3542b62f28608a15704540f9821ea1530454853c06d0109089e09881628443089c06e8220a14b1c943a250a38a361542850c0ef0445427e18d86e28b3f025c28f84ce8b33167c3868598a127025c21c9092a13b146484dc073086e124284cc5190aa1425e03685190921425603681190109424e2758517099d42462b185650e2a0e4412dc26d04b600d239ec71d0b6a1cf2847c4b30b81423619082dea11708e416d50898966171a843c1410365421638e873ca1071cf43808382a1030cc4378507f86ce0f6283ec239063a0a3283dc33105dd) (ReplayFast.packedGroup 6 0x40c184808d05d200e43e940d7a47e040c6c282310612023488c927f01ae39fc7c7919f250e3b5406f80dd022607ac0968fa5250a467c76a81eb24fa08c40348309011a0b143d5915522d6105c374919d24ee104a7d8d1211f614a1e88c808d06123614118923f020649fc06b8e7f03be4a0a942c39b23b2475a93ec2e724f94a0e02a80b924f20bfa940c74307a5035e0348127007606140c98ed51f4e16142c08f9f1f5207b406b527fa23248fc7c7926b24fb0aa47b847b183421ec4164527b87aa068293cc38f00ae05aa93bc5071f561d5c7d4511983ea446293ac77300f949ce293909aa453040c2529228a4d7040c18482e72481495e118830924ae0b9c7458127241600ec3b7877122fa448c1649259a2fe055292bc10304620c2492082c51d161f543b9920aa47f361491f925701fa34c41598e48a4af08c40469259245e34c291fd25724d648fa938c425044949be206840b0e5a49b61938758a4d7043c934c04d214d499e19380f50a0214a43c781ed1b8d49962178482a4c7109491252618e5a1d6292fce21245f0ba4917525d83fe44aa92dc1eb025a05d292cd259054e39241748231011a48ba92cc2310836023491587ab05d238a292bd2571ad9455618491550589185e118830905ce207430b82c4a4af0acc7c752558eda492e2ee80bca47f489c6d35205a17e05d2901c757064e104a30bc2310faa1f043cb91a300d2023430b4fb18a221e3a7bcc02f02760e4c13747a5a3ae1e948a04ee5864e03d230bc0470ece09440ab861708aa18ca748c64108ed05ce09681e50efe1dec3c0915123f21eec0b981a1042e0e6c718c3d5082e102a6c2d2031ef2041c9028d851f6238c417481bd0072027c3bf8ff10ee648fc03c8e910312467c7724fb19f623fc2802c535067140063b980789ff707940dd803b0f0d3ec691f8e91233e3b940c48055020e492c17282e71f621e7c03c8081007e3fec800900524a7044c27c80bca003126c80092518c82493e21b8476a49b01540b5524b8312019408381e5061202349258005007e0b147fd87d522d61dcc3ef919d01020cdc28085330dce40140899210a497041c924c189248f04b4922c07924871dbc8a38824a48308b401e91c3858a470c03c523f80ca041c0f28309011a06ec0c78127007601e43b7877123f2206489181a302ae155c91ec5e30b8148ee1748309011a456400287aaa473010c1169237813e4644162512da25a0b1291ad15102e948ae04682e7045a1eaa901d22b24063fc2918c11d043d480e7189231240548ce8938078a46303f41748205011a08b4917c41b0f5510f621e843b0e2d48b60f68818a457489c7f852298dd214242a15227884a043c912c1f50449488e03c92218ede451c0ba521f861603f402182ed22b1487608e854aa43714e427151ed8aae478e22b856ea3b31f2c85f817aa38b0aa47db51c183b247628dfc12d02f546de0f691308f570c243d551598112456288ec0692239453e034914ea2cf03ec8b350bd80e642f28dac10b23c546ae18591c08ebb01ac3ae514583ce45128cdc08f23694576286915ca31f02248cd50d58bba43528b6c07323d920960f391b69047079c8d548218a0a46fa40fc08923892076187916c80fb019403e407980ca01e203fc06500fd01ee032807a8343022c0d0427780d209da051c0890145029e04480a6858b023416241a38116068a0d3c08b034d12160358484890701ac241409f8112027a25cc08f097112060358480891301ac244448780d6121a13dc06904f509fe034827e84fb01a413e417b80ce05ea0bac06702e905de033817682f3019c0bc417380ce05ca25bc08f096d12ee04784ba8143022405040a58112029240dc53b09c50b2604682c8897b023c25e42c7811a0b1a0d2c08b03491d8641087608f8320843e0479790421e5a40cc823231d1d6e411875a902f208c40c47fd90461ff23f3c7e7103d20563f38816901b1f9c40647ef8fce1fba409c81510391f0e40a87c2901f206c40947eb9036203a3ddc81b0f751d7e412875e8f7f20943f5476b904a1efa00bc76b002d1d9e3b380168ecb1d9400b47618ec2005a3afc75f002d1d6e3ad80168f0f04040328786a43301940f28103031e00ec0dd8786a3af01a48eb5141825a019c8a0521580b605828c0c1e5242945e60fa9180a1c302548704553812a154a869c05b21a545c608c9098a2bf047485144cf812e133a060c091018102f604880bc89a3025c26844d5812e1352146c07105190b8e04a82e285b7025416d42dd812a0b7216fc09505bd422e04a908a85c30254170449180e612420c0c06f030102ee04880ba8173024405c40bf812202fa843c093210d06ce04981b28363024c0d8507d80a642a23e8c07120f91f1619391868f571f4416243d7820e0794118808b061601a4093818f037600ec8b8876f10461d6c3d587c5002e0f5c90a511983ba47621ebc1a322be446430b855d07ae1e2639187088f0f45e403c447d8b0a395a06bc51101ae44743c38789104620943b7875f00fa11f400b521783e644ae037912aa42b022c09381bb0341484e3158034a42313e42a6520f87a60aa41cb520d8372058a905c10322e148261548f32a40f06e410f51d9821e087a3ecc06f03e606023e9c2c50fa61f6441288150fbe1e0c19a809f082e4762896c0672259)) (q (ReplayFast.packedGroup 6 0x207c8aa85390f5604747b04fd7854e45e479981b924713cf66c2830b00d20e7404580d71c6e03f41598d9300723cf47ee8eed233e3a5c0df8193204216042c29023203a07b428888190ef63f5a7eec18d2166408279ec2b31b2600e407e80790ee21df479e8eed233e3a5c0df8fd7813e0bb48e24f3d807201e43b78ebba28e496a6c2cf3d1b0a3f8a1cec2b3073a3fa47a5900d1b3a489c7c38fcf1d7640ec7e7810103ca022c18782311fae01e43b7913d22fa475c8b482c906ce1c8c1d18fd9825a488a7ebc113061e08c40348037007e40d427c80bd05ca0b1440e87d522d619143b9919d213a020423f90389f9f063c0c48e9d233e3bca75dc10103ca02447e78ef303fe467c74e803b02020794045830f1ff601e420b876f1d76037c9424fcf825a488c01e8f7f85523efa7aec175217e1d92784c1dd021e0872772c5190a953aee082830f00d201e43b79285103203ac81f439d85660e747f18f431b26040c75d8e97233e3bb40f5812d1dca3dfc8e28189244246b2772c1f523813aee7a181270076489c7bf81bb031e482c3b7877123f2448c75cd18102aa1ed61b083d88c2f044c0ef84fb017514ce3ea917b22a20e6c8a0439d8a66044c820823106120acc93381070c2e35847ec8e7500aa467c76581891046079c1ce8eb105ca02f427c8f5d007e01e43b7917d07b60b2230bc5330226499c08390410c2e1ed48cf8eb9032a062478b87431d760b9c93b4ebb84620c24162881d22aa1f5432286e70f821a0c31882a91dba00f41284eb9a33e01540f2811324d63ac417280bd09f249dc93581071dca0aa47e74eb1820e044c11880690612023416291550faa45ac373877322a2467403c8501000600fc2a684f9104a3c22734c03f00f11ed60f28107022608c4184808d0122495c0c7819503123adc734806f03fe16042c28eb91d62144488e864b0f8a3aea299c7b5021e4104159928724121ed40879287208214cc30b4fd58ede1ddc40c92850fc6105c8024ee5807e491a75ad2850edd14ce0f280f7046201a475a919f0a663ad48cf805501ee49ac7eb8ee5015a0aa49358edd0f3e01e4040803f09363f3c8d88fd49dcb467c02a81e501ee037406f823100d20c24046860124f23b747ed812d10460e6c92a87470eae3b947ee4fd7a4d63f5c1c781df24993ad60f280f700d20c240468eb524ae063c0ca81891d6e39a42c28eb10a0a126c8e3528781ae3caa941c4a501013ad61eb8eb48f6b410415992670f6a48266b08fd91cea467c765818924d648227ecc2310612063c905876f227a45f413b918b05911ed693390410c2e0794083823100d21ed48cf8fd90a67062478a853324ef0aa476e453386120234173803d058a45543ea916b0ee64674299807c9fb30aa493581071fae3b743cf860101023f6c24d84a51faa15f47ec47b583ca041c0348309011a024492b818f032a062475a8eb71cd201bc3da858510321e44758876f0ff6126c03e80070901495e154926b24ae06ec745526781ae498c79550419b0a3cf281fc5072082080c81f50418a02142407a83272081201640c8804a4bf0c9c371523f82ba095401a4e5d8ada055a30bc0d71b0a185c91f80df01ba04340898dc3233e35440968055020e079411880690612023492f878f2242468c3f1827705920e6c1ea92550816105c19c86e91b92180472e525fa33e354409681e504620c2428385050a12371c6dd8dc90eae495472d818b0afa371292ac41507aa0fa43d8836f06fa06e40b0524b84620c24896523f9b0a035c30b81df1b0a035c9418616a45f178c8e1c175234a068a8bdc1e50faa1f5c8b5915122861eec8ce81a3042e178c20b8dc7081a1d5c6e4851302ea36ec2c88d509dcb1424374878f0f7b204c35f47b58a023ad428385091d723aec1018ee48c2f079411883090c2e04340898d411b8606ec09387b107aa1ed40c181911aa237142c086011b8d1ed606e80df020e07940348309011a396c2058415082e085c3da87bd10321ba473fc5071b9239763ab8dc69cb70e6c1d687a51aa11ef606e80df06121ef43da87e322f64a1230bc2310612185c72d82c505ca0b9c72e8d7900ae492c05c4e5fa4da102a72ec04d24a9396e048810703ca01a4184808d22d6468c8ce82b31a82060c0c88d511b8a01bc0ff858124ce371c28a8dc88fa71e643b24617856635040dd81270c2e0aa46bc447d83b2087206bcd850462023491f810301ae497c06b923f1b0a1f4c06f811d020608c418491c308fa417472482e900720b148aa87d523461dcc3c1807d0a72207a23ec47d020608c4184808d084a467c91781f5046201a40468e5b1bf607ac0968e5d07aa1044205839b23ae44843c785070a1239fc72f4e5d85921f5c8a181a10372088223ec231061211f472482e924ee45f4162447d83ea040c1188309084a4a143b792771bc6396c01d8185032601f46fd8e5d093611f293bc76f0ef6040c1748039103e027c8aa807d037e14e475a51c3820608c4184927723854a0603c80391c9149de93581f502060c2421292850ede01e404092770072467c6fd8e5b1c521e94252838f07364a0472e5285846244f48be927f84ee0b241cd927d87aa102a93bc103241601e401c8de2a38739241748039238544662c690bc9cff1d5c73047d39b0a08c491f81f50f56035c9318e488f57) (q (ReplayFast.packedGroup 6 0x15761b683908a67401406b85330aba34c47088039061e08c403c876f22fa3d9a698c55d1eaa044418c830f08460a8479991ad1a621dbc0f192849a630c64187808d00d249048d682e50ede0d6c40c92851a62080c7b2455d8aba07b40f281e306320c3c1188e531b8647cc7108fa9007201e43b7913d22fa475c8b482c907360f5420a87571f56192c2c88f9e9b87394c157855d03c60c6418784271b85394e157855d1ca63dc4088809103da079406981e306320c3c8f98fa900de44b43cf8fcf0a4a3eac7d28f9f1cc3192c24d875d22d1394e0f281e306320c3c8d6876f250a109c7c747a58a1239822aec55d1ca61e926cec50710311e963d283291c923e3c20c8d9c9ca715743d28319061e109c0fa8dc3a50a1dbc94047a584620c3c6e182c907aa0c6421192210f4a0a84118830f1b860b147e3808d00d23ad43b78819250a080c7298edd201a3f6a7e3c03d05d637ec9248e209d6b46b403c80391c511e96910842306320c3c0fa928508160a843b7839b235a1e9476e455d9d6a0c3c7e3876f046245f416282e505920f543ba87bb227a475c1cd82af1f1e40742ae8ea4a03b0c640888055017206e410b8417203a102a896c06f03fe03d280ec1df22194036096922e9f8f46b415782a51f8d3ad618c830f084e07d475a91ad055e3dc68068fc69ecf0b141758f3305423d527b0c2af1ea939fe01c84a109c2396e03d8e57a3320282729ce29037a3dc26e3c2010301370e187808d00d21f548b587730f92467403c808122d2140401f803908fe1914729909b1cad15761878231011a01a4093803b037601e43b791f90eb6068c2ae901c8a67401406b853322f5350636b87589a6314542838f670dee3d82299c30f046214cc06e81170222046c08f8d311ada370c0de81e51b8e35446d3919f244235041ea81270f61371e0f28319061e08c40468069025a1ec41ea8dc7081610441cd9141217e1e342848e7e9b8f108c6d3476d8846102a299c30f04620ac42998d510eda369a6bcc6e70d791db60ff8423233e48846a083d505921f5c8a19181044a35b2299cda7061e14cc698876d1ada06f47ee82a11af11db621192228a67108c09681eb06320c3c118808d00d2488c6b6876d0f620f5429982c505ca0d6c72d840b0406371c8db85150a0e372437b8dc28edb108c911812d03d60c3c118876d05ca44b2911d1c1037207d4111522183fe0c6421183ad08154826362869ca3e707940f58ed4a38b0c3c118808d00d245943c787c9234649fa8e0c1f5084e0c64187823103d604b43d883d508160e6c3d2517b9ac20ab47aa517980de47ca858c04f214d1db60dc876d017235b402a81bb1a81410626c80a0a07f183c31b503b81f200e403c50398622459281ac0f30a9540ae2dd81a6a047080c205501d80ca48f440c500d83ba45ba802cff11ff70abc06b4fe988223f662098fd786ea0fa27eac3ef01e93f3e18c820323d53efe101879e9f63058c0b5813507213e1e37186e11eff189434f4eed885e12021c7c6c701e9035e1c780d720553ac602f84728f8b07fc03787c49cd3191424840d7871e035c80a4e41887a11da6cec039037a1e1a3d5c5290f5536161dd83b50e2d1e7e19390b08a63187c34f416d8f2e1dfa06bc38f1eaa3614118830b02da0ba416291a30f0603f40468069071e035c0f281bd1fae1e3c77680a5008a369c82491f120ba14c48aa416d871e3d541c78e4901ae0794083808d1b0a0c2c034838f073a369c0b6818f032a062482f8ea51dfe07fc09881810b020e6c2c2906107af475c7d8905282db0f5c0b68eff00aa1e7c30b905c8f3f180483086030b02417a0b6c3d700aa49ac0f281071f8e05b406f80dd022641743cf8079010200fc24d904924a2414a3cfc107011a0c2c0348fd482db05b41eb805503ca041c6ce905f1c823ac417280bd09f21e7c73490489c83041c82e879f0c020204830849b0afa414a6cec12d07ae01540f2810724960b9405e879f00f2020401f84a5209213e482e43d787ae3a923d5c75724bd0e760869268871f0e741c78fe91e9640347208f7f1f0e079407d8fbf1b3a3f3c01c87ab1d3a467c7ec8ef29fc747e40d147ab9f9e1eaa7dfce411fd20c3c7a58f87037a03ec7ee82a71f7d3f7617592389eff4034118830f1c8210941598d9d044206e477682eb1efd3cf620580df04493bb601c80f9246d1eae0df8127007203e4118830f00f21dbc3b8917d22460b1416482eb24b10e3e1ce8d8506161eac083838f1e86384411882e9058a1f543b98eb91cea467c76582b31ac200e40c480789d73041c0e080411e790e3e1c78fdd1c6e3ae40c781891d2e467c7764eb9807206f40f2810700f21dbc3b891f922463ae474b919f1dda04b4411907f03413ae60938eb89fbb0c2c1188fdd00723f5a7eec3d71bc6467c6fd818924d60aa4714438f871e0acc6c94db389c202821c7cfe31fba3fec7ee80370462041c1858183056634c46a082e9037a48e402282c51af236cc8d1838f0f06059c052803109b211ca7f1cfe31fba3fee1598d311aa201048cf8d409fc708c41858069056604b40f2808b020e34c417481bd058a1ec41ea85329fbb08c41858fd7056634c27ebc107037a3cf617492368f573614185839d1e7a3d0c7088f2b04620ba407e81f5058a1f548d187730f063f5c6b0803900fa) (ReplayFast.packedGroup 6 0x22c159842503ea0f541f08225044203dc08e810f0372348c6958d291a66019c0f58d5b0612450c3c685070a1234dc9018d389a771a2425c40a587363554159870f0e2a10940fa82250442037c07b811d023606e4209840b07aa0f841b7837d06f61f6469d8d3d1aa202946a58d991ab601143ebd1430f020282052c0f705d20c2405287d705864ae43bd823123f2356c6a282911a8d354607b81b90736037c20583d5082634ec69e8d51006e017c050877b22fa47e46ad8d4b1a8a0c2495c4d5b83d604b40d04d5181b2036c1cd83d3006a10dc6a4c7430b3934f66a481eb025a06848a18781014200dc02081671a7934ee0dc80e109b234ec6ca84dd09c2364c6c784390bb6133a69dc0df1aa234ec184830f062235fc6d0828d0eae456a6a8c2e905d60aa46ba4d3b89b203dc07087d705860b1c00880050d0a027c3bd91f9034a06842dd84b303d6134c6a847d781ee1f5c8d191430f06027c01b8003008206840f581671a753556159842503ea4b44112822101b2036c06f80f7023a046c0dc840b07aa0f841f1837d06f635646b18d5b09ba138417483091ac2357c6aa8439234600d43c18037013d4b4621281f5044a088406f80f7023606e420583d507c20f8c6ac8d5b05d20c2405291911aa94b3e18c840a8013143c344831101fe1374050877b22fa1ff425c84bb001200547fd819d05914b362ab908ea00340043bf5041a332027a7c7c0f900723e3c2a581b9208139760248e5ca597025418f80f4a5931a6c86852c7820601e2961c4a30ada4b0c03d52c5824a04b46e852c38f2a055a960c13f2205355e3af87709aab4ae41618d5504620a446ab512f80ce44ba95fc2e904620b0a95ec1eb246a1ebc0d052bb80be00d295cc22d05d60b0a95bc6270e661c5a95ac0e101be1d5c37052b3869a02bc18052b1861208b417382c4a2af137417680a322ae0cda94fc51f253d4abe0fd83e5063e102a956c3e50aa54aae39483c30e894aa637e8748a54f0c6420a52a58a52427a490c60f0c6921d612e839082d704cc0d8416582d600740b2484b8d4e1d2a0e3c92110ea022c044884b038d4a8e18f8412a543183434c484b841e212a94fc43f09214a76393874488f316942ba447188e2008423c529b8a7e1bc294cc3cf07314a5e08980bca52b01642799293887211ca948c35f07054a3e3898642a51b117c273528b86de0fa2944c089011a0bc2943c269072d4a161b78396a5031cd42d0527f8b4e1ce293cc265073149de1af83a2872b0db41ca526785a20fa292bc61f0d3149562f285c4a49b022c0479124a4971c1c1ef52498e321ce2923c3550855490618f8410a47b15c491cc6ff0e7148de109860aa45f1bf431952278c46188401a51cd867e4732912c6cf01e90bc619882f0a44705440e4522184ca0e4249ec2d10d352486045808f0bb62484892893ca4270d841ef51f384660b728e0c08f011246028dbc3cb21754636047808d2291460629d84e4a2f7022c04491558422071a8a4c6110d1d44962ab85c6a0c30c7c1f2918ca00b01a43fc91632242459400682789ff7023c28788189f57024408780f49f53016405d4f8f823a088a7b0c77d0fe53c6e2418f19a3ba01f278bc1f7023a47a278ac06722ba43040bd4eff8382027a76ac6250d3139d68ee807a9ca7013405d464d82721f6223ec1f9027206c221ac1f9030110a607f804509c2028a1ebc2e7045a455206bc0d71ec211f406b83d701ee394c08080f91f5644947fd8e4905f70bec0ec822087af11f4729842907ae3cac0c781891eaa39d48cf8eca87af10a47299005061e01a4046847d01ae452421a8ed50c9a04c48cf81ff030241847c791b7073616140f483d69dab4704101831923e63eac0ca81891e2e3bfc21191c51daa1d5c78d851322f51bde37b85509e1f18b49094ed58a36047c2fd857d0bb23c3c2a785130dee3c6a21ac43503fe19367d58189055e3bfa21ad149061e08c4034808d1daa3c54098919f030241847c7905d236e0ed41dd857b03d2141c2c287170f1e4594829860d2346458c24d84870c9a1204164843523653c5618c91f31f52062477f8f191e293ea618c8fa923013b568a48ed52383467c2c091b79f1e065482f4ed5863247cc76a91b703123c5477f51b7863246067c78f158846471276aced5032a062478b8f150a0a45ea7d2c6610cce1c5a76acfa51daa14140c68f9f0afa3e9a8bdc57d1e1d452615791489f533e942838fa8a2933a940c78f8e8853035c08d8e5308fa45ec21381f503b6087217dc4292292076402a82fb1f6145ee08d8ffba2823fec0f984270449450608d91258852489280ec11b0449403607782249ff73bfc0c28ea49e333c542838f189fb71cbc3ac44418886110438b4fc783e608927b8c7fb090111f606b847d1ec30abc80a453389f6077405d447d81ae3d842998e5301f2035c23e82af1c9111f62998e53020203dc06b8f711f56109c23e4f718a66394c80280d702023dc47d5c2af1f1d3dc608282af1d4a417418c81f5012245b40638427250a1dbc01d807f024e08c40628fab037247043d88eff07aa414c205849707760ed47b890489f5707d421380f704453dc602c84f91ecf10f42394eb58a32124223ec1f508f9394e06b82b1055e369a710c6cd0eb1370e2ab85c08a6714cc7fd90149a6308ac8d6912504ed)))) (q (q (ReplayFast.packedGroup 6 0x24c4a080d70b7a462a445c16122ae03940718097012a1a7434f888b0e4e178407380e5012e02547c387110e8a02942d04e7788be18e2738c5390dd523063078708917b14fc37548b981ca00ac33c828c916f14ec302483782c220dc460885981ca038c7dc8414906f20dc42c88bd01ce0364016801b116e177445c8e6f8a9611cc736c53708ae412a41bc0e301b200a400d80930372066c45e8837043e058c107814d1cd924d622f863290ef0d9c87d4843926a058443b8ecf108521de42c8ee1117a20dc048809310ee08140f085db1cdd21de04b80910c1617742ed88b91182155c43b856e9cdf051443588c0926b231445e88c503720d9c84289351df23b9a49ac09701263ee42b089351dba175a492c6a30e9523162d3873e91870394071888b9e921052440c5e10bad21fe73c8e73037a377243bc4e109b63922419c8531066038c06c8093043e083c793416182c221dc79e8881079621fc4198367111622be0a78384915b0514463487787a220d4456483986be20e2439c35f070905861e888ad02c220d641a88ae9073052c1c248358e7a20e20b0c16107961094968416182c2038c06c821e82c30f2c0b0883490af09348bf483590ae20d486344b1812e025404984b10a6221dc15e8ec51ce2060c79244b190ae0b9400d802b012609bc439824d1cde3c8c0c18ec282c30f4445683cb0052006c0b08e77057a025c04a88c50d3e1894461873a895b12b4258913491871c7438d88c2918b231438e89250e7141164378941057a39de04a904522b606f40df8e76a2b7411404880951bb206ec70d48c78b4e48f2421c8430e7a22f2451c4b30d1521ae2d48eca906b21ac451883502a2210a451c14d0296228a435c83110ae053c43548ad91a6231c456887d1262456c1b392d782a20e12456c3cb10a222b42ed8931129a4b562ab85a925a7053c2b852d1812200a400d809302ce078295cc24522fd49ae04880950601464604880950605456e1e588aca2af038c01481808ca3194438b50fb857a0f7a822c091012a024c7048f25038239c281ec2bd1e49403e30e87169e7b02540488f3c9fd71c7439d4fe5812202541a783009fbb0d9c7304fb9812e024c7a7c5610bde175a7a4c097012a482279ec34706013ce630886349e6b09741814f318aae17948474f2f8122024c7938e0d038239ca784c3671de91d6e118875a9df3169c4358ef583360f6a779c5e50b853bc601c807b2332207a777c36707093b9e2d3891a924b169c4924ee18b4e22f276ec5e121f53b3e2d390849d9b169c765c5570ae13b1e2ab856e9d331b1437d4e7580b202f2731c6af220d398615e83d89cb308fc12087169c671c5c12083e89c5b0234184878e9c17142c219848923a612f2702c06904561d6a700c50f0866192c2444dfd89a2176426b4dfb811e143440c4df982220bdc05e4df183f60f940d84ded8d0a0b726d0c11b1b3307d407a4d958236364e0fb80f49b1f413425090649aff3a9c2508ea09ac70c5417a8d6184660b6a6afc051214d35463558c8c9a93117431c46b180de1ac26a3c6110c6d34f696580f501260fa269bc331083134ce73a84809a47379c0c68dce8f6319e424846b180e61662297c5270eb10e9608e810f1bc90e7e1cf8701074902962be84430eb219842484009884a07d41cd80a51a46002411243d78d120f5a004c08b00ca109438a870f1a660dbc1e9837d0fb234dc1f083d50e2607d406f80f7023a043c209829d0a5e34f490185ef044206e40048ef51fd6411480781eb025a356c18782310f5e450c3c687b10f921ac48b44009801204b46ad92bd228606343c08d490afa4b24721903d1a7300e426e80a080133bac6fa8ee11df200e4187850900123bcc9648e611de11e962de84b68a5f10941e981f501be104c3a3810f023a03dc07087d91a660f546a892030bde08840dc852f1a7207ac3d24d399dce37f4777830b1a711e960328d5b1a8e450c3c08d5f00721e926afcd5b0f5e1f248a1812d0116398c7198e391abe08c48b4878d0d621ec23d2c09f05d20bb474c8d451f7114be0dc808b00ca1e9401c8d6103d6356c3d791430f5a1dcc3c0807d0142027c29782e9233a0c2c1868fe49ac300e46a4857d25920aa433c8491086e355403e87710efa028404f84dd05da3b726aac4a509423c323d2c1b900ca1e940f58d55259235223d2c7a51abe022c8b2919d0f921eb46ad8df31be238046aa91692592192c6fc47a58a0a14243d292c91cb1357e184830b1c591e9628187a49aab37cc6f88e011bf60c2411885090dd21a2416486bf0fce1f6a6a3c1271a8d354621283d30fb234f26a3c1852579351602d81669a4702941cd84250e2a1c3c699836f07a60df43ec8d3707c60f841ea871303ea089411080df01ee047408781b91a4634f63a1859a9a7300e41748231013e46441614d258cd20a32691c413240617bc3a1859d25920aa414e8d251a46382c7a58f3f1e723d3c798830f0d123f72691cd2306120c2c79b4d239a7238247a48f451e5e3d0c01c8d229a7334f401c8d389a7b386470a8e111c0a1a240c6926a9a730ba404f877f0ef61dcc8be80792572063479a4d259bda3b2c7678ec51d8e3b3476180390622348e3749156814b0e6c2128d3306fa1f6469b83e3056607d40528d231e12349269bc1f5203934ce0fa8f3c9a47) (q (ReplayFast.packedGroup 6 0x256c898c5b10b4a24b24adc06d120201cc0b785b91b7d240629f8901093205bc39f895aa08708ac822490182de24040368493093612642dc8db69fbf10cc25b4f1b83d644c24a9c0e9004617740d949278e2a1682480c027003219f423b484d849a18e20b6c0a102da055a3b4c06d0112023c4168d2d09e6369a23fc827225d1156189830b1b5e1bd46cb416f88fe410c3a1816f00e601b4013801908aa36948e192f688ab01b401380190936124c22a4741a5ee36920b7c83b20861d0c0b780e901b6008c00c822504121d047ef81668e8303a40b780db044a410c3a1847f00e601c4037806d00c620ac96c88b31f1a3dd46b38ed11f2a1414082817124063e5c189876888cb00540028f1a82df11fc0b784648a6b0d3c21544658d02213441d4455a386368a0b7d04301da03a406d807300e201bc01180190e861d040b783f71fbe0ef438a81670b4217ec970820884eb01b46d142738942061477d420980de01b4972416fa5e208248218027003211fc33f84770e8601bc03680630cf2119441588b311d623dc47e868104ea09cc48085410a6a35346d1817102de1152232c53f0d0201b4493895308ba368a22ac46508aa44d2104c47f020a4bc433f90430e86168c0378027003211dc97c882b116619e434088fd120209d429a92fb00c600fc03e876f1032082430352fb9df6062430352f980e64bde24d84a1208d4bc6821874308fe4bc497b8071004e00648e18feca5ef041407480db00e601c403784a1007e3b8c7f78189030a14142178f751d1e120410f81d90fe606e4717877d1b654bd63b787f109014bc6038806d1b013d867b080a0a5df053c2ba5043a5e611fc821929d07a203a406d822500e601b401380190d0219fc42691cb1b7e124c23b8db6a39701cc037849b1e2606247d1484d8a7e2132821d2f301d2036c037806d0046006441d929d07a20f3c11292d91dae35c40c281671d0540268d6876f04ea20627efc7290786472a424d1af066d11fe91e92f125de03b407480db00e601c4037806d044a0abc15486790d0215449798dcb1e3a402483a8fdf1f5a410c0c492d90616209c424847f22894bce979883b0b4a20fa6bdcedf1af606247b94f7b80e201bc0368d871dd206247bd52f38b5216cc47552f187a24bbe91e929ca5db1c7c975c6ab0e914ba66d5818b1a994b9697192e51a7e01bc03692e783063532972c06f25c601b46b352e3a5c606240c78e64a5c739e40c28ed0a3b3476413f52e18bb6087a96fc1851e014b760c48f94a5b7036c07690d50a954b6641d821311b11e563ca8078a51f1774239527580e601bc0368efd1b4a06247c6523d8b461812900c26923f74a3c1c851cb80e201bc1b683bca38719fc23b51bf81da036c900515b8eea1fdc24d8481000e01ea0bcd12702f1443e1859004a08b0c2c88e475d8eba09e280ac0ff03da06fc2de8db323f639b279ec42f092a1202797c22b1e470c4c13c4ef9a4ea2022773d0b709213b8629384909dbb0c8c8e54ec381c2037c3ab86e49d0313cc737c439099d39b609381bf034529f618680fd22c917462e89102948316f40d3495d83d646fa4aac06703de1e3a4a2c563088e1c5a4a0c5d30b3d24ee0f5812d0376060c8e1491b8a461a4422384d0922b245448d8971029e29f248dc14b02a227f248ac99f148205345a34911813a072a486c6cb11e71cac3ac48d18e6a1c5a464c72907921d12461c45d11731844319489188b218ca447c6fd0e75222e380873a910f07d4965488390c21c0c345456b8e0615ac31b48798c1e18ca43bc7350b2d21862f285c090b31a9430a868a90a702dc1804843a0a236bc24b905a906f36047f684971fdd20d67f08ff10d123fe21efc3df01ad20c6048809504d20c0a1efc091012a0d1c12e82fc82c309741cc40d781ae058441a88d282c3035c0b086811106234407380d91192154429f8091012a392c80b82e905d640b41528fc881af210c06b8893106e0d9c0b0893107be214c42c886112ae257407380d90aa20254418853f1211219639186150e11218604b80950d3e183431287090e46255242cc84301ae0f7c44988370bb217744a6887d033621dc461895690a7155c2ec894c87bf210c06b816107bd20ce1768e3490630af480b43df922a24c407380d9005a006c737890881af058406b83df005a006c94e85dd08e6039c06c854b0b46216441988531cda20c4488485391e620c62ab8830906723bc48685370c0920c604880930c0e08140f084b1828a15c21efc0d702c2039c07180d907be4a7410f85a30962154437c842a896318144308097012200b400d853f0a6e21e4432867b08ee13fa1efc16101ce039407180d90052006c42c821f02c63cbc0cd8415110e246c42388f31e92083c0a689450aa214fc74040d790b220dc0b0915701c6036404b802d0052006c04a83df1066035c43789410a62246c10f8163108e23cc23b893b041e053422e8e7a81af22e404b8093012a035c07180d90052006c2de821f02c63cbc42988310962443c1cc48338d0a221c7ee8853033620ca443c0e301b200a400d888f043e058c82243df82c222e441b80e701b202542ee888b0d02153c76183df111e251448882bd0a76405a1efc0e701b2153c04b83df1122221c29d84b320b90f7e1b38097012a0af480a82bd0b7a0f7a761c097012a) (ReplayFast.packedGroup 6 0x124217806f1a9a04940388d8101da036c03180250aa2115437c89531b2e357407e81eb23390096044807100da36040758063004a1ffc3be875f25fe12e41158d8d0d0a35dc16e82e505ea028c07e8d968a6703b406d84f91e25113e2278101020603e40b9849b102e40b471f85331f05205e07680db102e1be42a84817889e03e40b9849b00e64bc47838e4a889f399c01d8079089e205c6f68027003213c42394ded9cce05cc24d806f1e0204940388ff30ede00ec82e808f086638147488fc8902f113c96d88169b7709bc15a4817902e399c037876f228e05cc24d8f911e0234be0f38871824a05d240bce6700de1dc43be8173093600ec24e80ed01b6152c26c84f910e2205c4adc5e10c0921c676892f91bed205e733876f228e049440b8f95108707bc0ba481790e2399a227c173092e01c47f6849b20961ddc3f1876f102e44f407680eb01b601cc03680250aa246fc37386f91086409c289864b061a0cdc8b486bd05ca37b480941739cce03b406d807300e201bc69781731b763fbc77e818512b64bdc82a854b0aa246fc37386f920b640a4186810324161ddc3f18339082e113a4adcdbb1a5e399c03780731dfa0614092895b20b207bc0ba8d2f1b7601cc733803b02e601bc77e81851e22415408290bf0eea46b47488fc492b734bc733806f00e636ec77e8185007605cc78890550bc2256a788c07301da03a406d85330aa246fc72386e70df2416c07c807920520c343b887770efa1f8c19c84171f1d3c1e27e8ed3804e00642394e7d804e0064728c4eb08e514ce06d80190a65387e176809e9b774bec0b94d9b8b461cfa6c1c331084120b693a854a889f03a406d85dd044505ce03981731f1a113c1578f84889f399c039817300e23ddc7c681451a5e39f4074802324160c2c3b7917d089e06e44168e1f1e5237c40d88f7d07aa4afa416ce671a5e05cc0398f8d089e06e40a28e7d00e23ddc90587770fc60c2c08180db003202e4172841b0669113e039806f1da604940a28e7d00e23ddc905876f0ee2448c3be81030076055c6c18fa11b363e6422b844f0142387c1548f6f1c0a023c41684ef1f3d366e0398027003211cc26c84f90142387a6c1c0730206009c00c852d09424c3c23984d9014213f470f41739b0605ca6c8c1e70f0d05ce0b98d2f1cce01bc0398f111a9f04940c7810100764912438c1252485219e103833482e734bc733818f020200ec07680e901b601cc011854b0aa213646a785dd0bb213dc0d98f2910ce05cc22e867d10e105ce07580e900e601bc7288f071eb605cc97c4d4f81da036c27d854a9a5f01b4039806f1a9e399c6d292fb1ad6079c092818302ea1e9c3f187a11a5e36f46c1c60112b534be03680731ad603b406d854b0aa21b9c2ee8d830082012469784f91b61360e26c877d00da01cc0378d4f024a01c46c1806325f234bc27c8db109de366c6dd8d9108624bfa6cdc0db003202e4172807100e601b46c182f71b360c2c0838336a5f3070497c52ff811a08c43af52f981f60282887c041037e055a80ac049202905b602080fb02d9399e99390b301da036c97c85511cce4c3497f807300e201bc0368063003234fc6d28d811a9a368c28881ef085e46fc37c88431b2e192c24487fb221e185c69652f99cce4c34039806d266236946d184931b51443e044830b01fa1e42733d333264e443c8598e66a4eb177410f4e679cce01cc96d8f8ca21f03b499980db0aa21b9c2a5910f1cce4c9c0398205216649d48df86f925f2416a999d10f0942399c993807321664152981c2ed0145443e733930d25fe01cc823910f00e641b497d8601261d4bee07480db24e1443e73393270a5a168c2534e679cce126c24b930d264e42cc039806f25e23bec96d92fa9ccf4ccc24d849725fe144498680ed01b601cc038806d00c6399c0f7933125e23fb42a891bf0df2210c813864b0206443c9914e6780de4c0c73353338936125c9869327266642cc825533381da036c2a5530da61a4cc68599326a65f08ac13b532d8d56441a739c5bd1ce54c36039932f265a4c34751532f80da4c3469f532d804e006423985dd09ee4bfc2f0807300de008c24d8ea702d23a441c8932b8e2a1c3c2d053298422182a993d2ff264b1784358532382060c2c990c819225e1dbc0018078a63f126c75e531d8936419298dc4a520a94c66118911ca62f09341c45315861e45a2986c02700324c32789c54d004e006478953138f9209e2988c027003213dc239530f9f32126c7cd530da60611ca985c70107094c2638d873aa60f1fdc8b190bf22ca002c0ba53058e221c2c2ce530380460064980c5dd02c5459e0459166a5ff256c0b791310c094bf677d92fb83123e2a97cc4d900e601c40378063092e00fc7f78efd1f1a40a4189810103ce01e43b787710eee3fec3be87e320a60ce427782110142391a978d05525cb125c8254e91804e0064748510fa21e003c24451cb89f639128e1d001014105b60e0816c9e53470c79481bf1c3d470e0e081bb1c1d3c4e33e847492b7256c252816f23863c4c97285b923954b9607480db03b6087a789d1c312b61294480816f00e601bc97281850b723c4a972c90112b612940b780730b723aca73ec07300de3b4c0c28e7c92a717644a952e18e321d2296cc4c70d31470e4ad84a502de1cfc427495b82de))) (q (ReplayFast.packedGroup 6 0xbfa9ddc32905fd4ee63088934a76f08441f4819922aa107404c832906014ed622f93b382a246fa9d8c1130175231e0a888c6a75f0264181530fa61e190a9d6c24507054cf628b933ca757145c26853a981320c128dfd1bf0ae54e9e29b84e2a74b08449d1c5370c154e8622b8574a73f10fc28f84d0a73b098417f539b88724c0a7ecc1b31fb14e661f4939783f606ca9cac09922a94e4e045808924454e463968716a71f083c30552dba5b6297a9c6c0f108254e2e2d89248a713006448248d9803223629c3c31f270b07ec2085383806200840b3538186be0e1a9bfc56300694df60cc9124a6f70d2c18253798e421d2a9bbc7310cd92fb65478bed26e6331a9bac19b24254dce0a890c6a6df148c190936e9edf3dbc34753718e5619b29b7c2e30066135a9accb4526b22d2a9b6c5a721fd4dae2d39248a6d307e409c81b2a6cf168c2b85365881e33829b1d24919f54d669ac8b50a6174c2c39d5361928a135a9afc21103954d762ab8572a6b71d0c6b352df868e4b7a9acc88316994d5e307935586be1e229a8d35119bd4d4e3938716a6a31aac66b4c818d4e1abc640534f8d4e1abc66c497b82a2053c4bd534d888a00c439385a1128a0dd40c0534b8aae21829a4c03506fa4d1e2b28716a68b15940be928092d305440a78968a687084430353418b46165a402c10b1009363e6c78daaa67f151499ec5230df54cee1a68304a6731a9466e53378466190a99ac34706093a467488c86a66705442b8533188de09ac3215327855e0c12992c70507094c460f880f4a61f1834347530d82a20e22981c2610c854bfe00c889aa5f716942d38a74a5f316942d38c7aa5e316942d38c88a5bf098418252db841e2742963cea71cf2180475552bf803223aa95ec53f0c1549e610881c4a4eb084c4b2423984720c7417152458422311a91fc1f1044548ee1a48304a40715c48dfc707070946d619086e0a357169c2d489a6a33716d439f40a58b0602928c7c263247d3de60988f78a2b303f48ac4e058a46381241ec1071079456e082915a94fb022453e516988b221e278ac1ef1e293ae61848eb8a2bb03f491d51318a1246d2887c10323551e7e048879e909f07c442750e1824e443a845c0432605220e3538882948307b45204db381fe36ca6d0c3191b41410609692bc9dff010477f4e7f81fe39fa809c50f23353f6e035915c9f4300e48c744b78a0612da6b2c1fd1ac911fe0fe847e9dbb010497c4d2583fe3b72192c3251a493e7e1019202886b04e421a4f99879649e240fc0f9103d3e3e32581c68ba307f42e8461780aa185a7c2c69321c13e0e18e908a9efb19dc2484f778c961d727b7c7030b8d3d6e045808d24253ca601984d08f17185434744658f1600040078d3284f7119413d4f2382061d7278fc71507793c4e21784849e23148c19086950dbd1d76232875c9e0f14a410187570bf53ba639685610bde165a76fc45f1a8d3b4e7488c850d4a322a748c6ab0d4e31fa73ec3e905ea43626f6c0391bd917460a085d08f3f01b4086879e9ca704347294e678c5200d225bc43109b612da716c3e90829387e32c8ee09c0b1a546fe4ded81f2410403c4d8788223f6c2054d658a42174c2fd49538272460a480c62b098a1a62427c1d1043d1b7601d92c68db71b6c07986dc907f0b4417f4827a34a069a3e6c49f09c20114282842f1e7a1fcc3df85a908cd14ce217850508521dfc8b1848082e7014c853402786be1c22012c64b1e45006607680db00e201bc7338173004a00644138027093a00ec24b849b1dd23c3478e8533055e37fc77b80f90a9646fc26c8f1f0c960aa476f93030f9a3cba013c06f00da009c6a9483d8382387a00cc019104f42cc0124817839e02ea3b4c7c704ed11fe2e981b288ab13b42a5406383ce018a227c2c3234638b213ac39b255d0826186881880334c9410480191cce06140b7884e841300640b9849d0e7d006600c802780e601bc2cc85e102de44c200cce67024a05cc0368019004e35c40f382090a0a142c6e581751b8a1e8473e883f0efa36dc22b8049107a4be42778d34841300640368e67004e209c6b8802503ce01c40368d87024a0abc6cf830b00c7041c8974027804a05cc96d80631cce049400c806d1b96141421280e901b6088c0138209225e03a40368025084a036c11181eb03a23592031c07100da361c1858062841301b40858063855e367a013c089011634d40e78d64803301b40b98e67030635c400c8db709264b6c6e5401980da399c0c18d7101d2036c0138019251e087a012ce67004a01b40b9806f00c6353424b849b1df64c4496f40639cce00940c2806300da399c0a28025041205cc13a849325b636a2031c027003211cc0128e67028a082407480db24e900960b98e6700de01b42278d4d024a00946d48505120207bc23f8d9708aa254c3b4806d089e399c0378d4d024a00946d481730926368c40b87a100e236040318e911aee08ac3af843309e2369a4a9c06d089e00946d4817309263b4c6d14769889e01b40b980251b52124c6d1876909b23b4a23fc06d00de35340388d810616042c23f4901889e01b40b98025120236a240bc44f00da05cc0128da91cce01bc6a681251086240222ac047054a35da012c0ed01b6152c036844f09f634b4276817300da113c6d3850b011e136473393111b46) (q (ReplayFast.packedGroup 6 0x4e2e2b19390a6fb4d8c65d93e919194dae1e08392a6cb16a4a0a536386de329a910c52109a5329e1e79220813719fc04d836f220a329a978c5630e2d4a8e28b84d2994f177465350e189564df2798c1450725329e33f8ca728ca43849b294631e6212cc9c58c9a9e63220c9e5938b19b619bc6724ca78cfe329c9788f3126c633e2798cf31254632e2798d2f1249232249f48cb6994f19fc04d8f3126d6329c67f8c7308ae16c445a536b86de4fc4a3085a526d64924652536b8b4a115c9248bbd129250cc2b785551cc61c5c3988cf49e6319fc798936b27d2231465f536b918a3242798c5e51e6216949f492491832181c10989f69e633cc49b58c56a1c330748708c92a8cb32746338c290a6e50945035463a852312aa30d36b18e14d6659c8b45169612cc9ac545f86de0f34a2bc3910726075486c542386621bbaa0ac2130c0d4fc60af826d072d12be2578b4b09664d6433a93f0895f4fa459884b30aae505c2578b36a7ab14eca1152a3a7d2322a8f6cc990a7e312a8f1c53b0a6e318a870cc5b13f6420e29b9424a01f12cc84485c50e0617849ea4cb38d4e4de25dac35d27592e7e95183e8972f1a94a044b0d865e0cac3c64b098cfe251a555c3310d4e1bb24a3c5db013524ae29084d085a70b4c1f449078a5a256a458c6a30eb1186e59c942916a1156e948804706be009c30d855a902327b4343c2130841156e8478709211207b430c812728bd026e2ee809b2896156c5a08b35169e47b45ad455b81361774807944b0ab61a1c8428b0c8d0f1a1c8f69085160d1a1e8428b088ab7026c807944b210a2c2a04dd00f0bba026a257c5a523c5026e0dc809b0d0e1d1c458890718e22ecc67c894712962bcc65285a508ae14dc2b785750c16181427185590ab6054c0f484af0bda2aac40849078372155c4958907289e4bc42d2835f211e2b4c43285e10bfe320c1f8890d1816360c64649078aae0f542b88ec70292054c22b8451171e241c4818ad31912423c84485e703421ebc555c761048e4a42495c55715c232dc62b8b9d06be2194659866f197614fc1f89081183122c62d3892b116242142d38b8508ae22d691c856e916324ac2ab85a707aa3b1c842846108ae114445a88b117162aa42b89089211e05242f381a10f5e420c12387609257169c8428aab170243fc5cb866f173614fc84083f116ed1ade2f0890c8d0f026c3438bab19923194670892b15d624bc64d835f0a6e12cc27184e508b6113435b85b30fa70e141c1824705d63dbc09387d321c11ade6648c9b19c212cc272809917560d7c305820525220e1417581451ede06640f046878d0e1adc2d88feb17051ade8428b83155a14dc87f8ba50cde0fc45d4908116f11a1e5c994151895026ea2b8b9f0d0e31c45d98cf9128e252c5798ca519fe169422b853706be15bc2ba84e90c0a138c38185590ab6054c04d850d0bd60e0c12382eb0ec21a3435b91648d0f518434393e919223cc46444687996e32fc5ce94170e4217941af85bf0d0e1d225cfc5a7210a2e7c9248bb4973f169c8428ec7173e115c5c88f3117152e7e9248b9ea8bf06848a18764a8af515c6658c5b27163322a2bd46328be16c4a2b8c66a8c7338464d942919d1517ea2f9085174e50a45d6545fa8ae3272807c5dd288e403aa26c14f13d1403e20083eb201d4cde22b92eea01f517c1ba900f289a0b4e9fe801f00660b4c2399336a89b0664a308ca5186631c429b94251421403e1ba83e9033251846528c71289a115c2d2900f0aaa15baa30cef3224a32fc2598d1ca8bf33246708c9b0966505c2008ce8a8bb155c844545b803e00cc2395447918a1cfc2d8944713b951662598f6ea8af49242d88c4b18b650a463054558b621cfa779c5571de550ce31186212865222e4458382a8a716a4a2254518b6a281aa27c5a5171d513667f8cf91cc633d2a25d44b166a16945a7544ba35616c459454498b622ffaa23c5b50b523192a22c9e90b4a2812a21c01910752ef6049802b27f91c6638c871d0e362ef2a20c62304ae190aa1fc53b0a7e2c9aa1ecb6d0bca2d5aa1dc4d32873148429193d6a86f09941cb54358c2a1a943465433a86200d40d593fca8630dec1be8034a85f007c05e542d862a0b72a15c43909a150a62599416a84f12cc44154258b6648daa11c53715a1508629d86eaa83f0d741c1541d8d4e1baaa0dc6ab0dd5506617386eca82f179443086ff0e9950562d89084a82714ec04e84e4a8232ba46118c97281f0cc4a06c53b0de1502e355940986621bb2a03c2ed0711501621c84d4a80717943a654018bca43ba9ffc055022202e29fec3e9063e0b729fdc2b70d1d4fe602e8474a2ab02748aa53f78e621c5a99bd33705b94fc69f88b50a7eb2e8c9e78aaca7e73fac5bc53f1a7962d22629c45f08ba314a99bc623266d4fbe2d2845d0add4fb602f8476a7d7066415b83e8a3df1abc8f753e988ae4f9e2d28ec6a7cb117c2b753e388be15ca9f0c14d13514f7e39983bca7bb175438b500f8e6a403a9edc24d26194f663408b6aa3cb0d5c8f253d78e4a1d6281fc24d207d4f56392875927a71a8c34553d180ae03029e7c24d1e714f36126929089cf117c8a484e705d63b7a56dc67515b54f2e30a86af0d154f262ed8a44a78f027427353c588e6190a9e1c05701754f061af93aca77f084421053bd8696) (ReplayFast.packedGroup 6 0x262e4dc92d51759092e57a8a130496332a273c4e716d9251e5d893cd15e11f4e2ee87d28c371694880455b95da230c56a44e796a2230c59b44af802e026c2ed85dd095e139c2ad861b128e50a457b940f0d0234224a3c5e5195643bc8f78b9519520dd456182b7128e1a9c33a8cac928f4aa4346461b996231f49f48cd48ab7327c63485371731139e6158c13183d12be2ee80171316251c2ad89b5095e139ca14868121da288a273c4e70d0232d2273c5e523de139c56d8ade89cf4f3c30d9461164d12be00b898b1322005c2ee89470ab627642578ad527d22bb2257c55b002e17744a385db13b212cc27384af18ce093422c8d4693b32d0c65c8ae3049a351c62c845d193926d600b85dd0ab626d44ec94292822308a4ecd411181d26d6a088c2893231a0468d455b8bb6262c55585db0bba262c4a3855b13b226d22adcb1b182230bc55e824d18023b7c2ad49479316177400b899113e6251c2f28ab915ba50a450093e913c92b7610985e52852420c30385a918c12ae655c89ed0aae4fbc4ed4ab98426181c2d485b31895251e55c8add128e281a56ed3e72106322c6338ad98966139a55cc681197927ce4c8898b0bba176c4f989b495571a0467b49f393b243b450649d9a1da4ee44fd49b58d02328a4c8c98b0bba176c00b899113b226d460a8c2327d2301a4dac9b509664f2c4f98b7726f927ce6128675184126d63408c169323176c2ee8c11185e307422f900f1a8d262e04d85dd002e176c4c889b513e62aac2f2942515722b7429d86090426262a55ccab9049a41ec15b941f158717941f48199157f1d3455dc6ff0b852ae6198940d16792aae5558ae3160212cc40d845f15d92aae1988aab281a32e2555d3cf0dce2d0c25984e726b127ce04d80170bb617744c889b513e62aac56c8af10a765072555c3311556503465049f3802e176c4c88cfb15e926d64da89f31572509460a8b21049a39dc61149f3985e2aec58d49b598362b0c61a8c450966139c61449918bba005c2ed8abf132233144da89f315ba262c29d8213215927ce3538883117a12cc56249b58bca0dbca1290ef1b06084c4f98a01136a155c22f83c31e6215ca4c8d3671a6e2b8c4c893e7a8ae2bb29e9c53b0c152afe4ec93e727a52ae655c9427157d4f9e9f394630d4e220c45e84b317f9276660d8c3513b230a4a2bc5a926f94d962f29364a84b1794353874ea7e316a49f5c14f240533166628af10d4e22f45644cc5998a360c1098a0d1186277a662ccc50d4e22f462d53e798461a9c45e8bfea7a730bc35388bd180133ee67d8b5ca6cf2bd450983310d0d403e122936699f74f3c67d4e338c221c225d1ce3327f9005e2ee8016973350945044b93849a2e2e1c187050c692dde2d285a913952c6629f942495cf18443464abb957a4f3c615401787e2005a48ed457193d1f4e5a38b3b165a4fa45a9445b95ca4f345d0444d849a0e0a125c14f262d005e04d80170496333c125801727e2026c2008c5d168e307c64a844d0bb63302226c537284a12cc80784e309ca022c22d844d15ce24745d1835f0fa5092e00b93f10802092c5c5840116962aec22c884d15d12bbe4c593cd13692aee56e93cd1731092e00b93f10802092c57784591171156e22c8d47049a2aea125d3f1002e092c2ed8c5a84971004125855b15df2ce449bcb93279a2b5a125c24b0802519425993eb06ba2ca488f86a327ae178449b93cf070a106c0c88980926f181c10989dc849710045ff8b190496156e29b84590ab312cc271424b95724f345bb4017a7e2026c9f38017195631dc22b85a51d8e176c6764017a7ce51a4200874703720f542ad93d328d6176c2d28939175e2bbc49b8c9f06be4a4429b8457070a092c123860b0c0a15bc2718149041614342f68559102a005aa35c5db16a54f4e2ed8c688ab7155c2ad93e916762e541af88650cf232a22adcb2d189e23e447a8b8709660d7c84783850bc2156c9eb86fd27a551a660985db18554f9e20093e728d251ac2ed8c53109a2bc2a35c5db16ad51a620088c3277251929f3d46918a64f9c5c5cb8b159e4f345985469a8c2155ca32845f0966423c76394678bfa138aa32cac517024f345935411a822518e62993e7180d5046a088bfd28c3169422e8ec6a8af4b544f84c1398264fa46015437829e21caa19c5a9130150469f484b309ce2ada9f5c4b322924fac80753f186de0f3ca2b537d88be3b1a9b3c3cf21754d8e0a293669613166c2ce85250bf527e602a8166928f27e49f489ea8137176c2ee809a85a716cc632409b85a6251c33d809a930703c42a542d386de0b4c0ea94368137026c58448118d4617849eb409b86de44144c1881101364d8ca08409b8136337c2d3908508022efa408c98327e220449b18ae51926503c60e4811a7e2260c9be943315ae303c1988810a86712cc13290bb078250cca078aad955a1cf44c2543390b219cc61053f19306026c9be840117521cf4501537d93064d8e1b78265115b22b41cb498386de44144c19363194a2bcc67e940f1865329e2d4923693070dbc8828983194e4d8c5024ca793064df41b78ca7184e326c29d942518c9260e9f8943313064fa44c05433a7e24df49b1941593ee503c4eb53f1a6fa4d8c2d4941518ae4fc460c54158b524fa429d923718154fc629f9236a6fb0dbc9be8ca719c9))))) (q (q (q (ReplayFast.packedGroup 6 0x3ed6049809507d120ce80588331f69390e04b939a9c77080c2fd4e2b9c56404472182eb1f8138ae71582e705da38ea715ce2b05d23eeaa0fcca3283b158446854118b7221da18ac31506361a6aa07c31505b5260e06e8982a7eb3b1c67f4db3808a36ca9f3c23305c14f161b78392a74707ec881539b887200d2807c5a7201d4dae9b58ce89daf007c01993c49cd73b5c7418d43031239aa90cc34f06093b5e90c8d53031e3b5a90cc183030a35c27afcf9d1b6e40dc75792191ebd4dae6488cbf27d233fa9b3c5450df54d9618f82e2a6b33cc455353238d120b12954c445099d49de037813d26fd420e2d89082a4a70c9c37251ef8a4a124273bce77160946ee3909276a36f168c2cc518d86da2342880c5650285420e5c185a7171d096e12d8cf72105436e7638c70a15b1ccc6518716a10705741c95041824a079c8975031886e33da807c5b117a13f561de813d0e2d3e5606f80dd08213cc658a82bd16d539de68e82bd17f5399e39a93469a371a7c36482da99f7057401a4cf786e20dcc01a4ca386ee328a676c05924a533161d48716997b2b4c2d28aea997303c42484cab8b0e15ec38b4ca981be03843724ca386f200d2650c51b0a9532762d385b513b932560349322988b084c9d14c3b9fee36b48188f0510463e52169d45305a6511261ac53709d1308e39a856506f21c5a609cc130b4e514260dd44f1755305660a8c0b0b4a309a60ac5a72891304e64885a519d1119603584649823323c29b8cbc980f04d409b8716978703840788224977b08940f04bb1827616725d6c74320952e8629b8ba0967f2cfc29b8b329743115c2d29070973302ac1804b798ea61c5a5bbc5db0bba0b4430f869f0d36148c9cd84ce96870fb47ea4b0181560d341804af7942616b46394af5854a0e4225ac4b50b5716ac2d789808747169c1d14af194522bbe2d68c9095db16746e3859695d30bb46f64ae3a42e167256ec0df01ba104a56dc28307792b6638c873895870f2c9234aaf8632104a556c32f0721262e22f898a94472c0c1268b6e93e7436c7e849d9852a0ef24dac3d10855262e22e8c569293117c22e8c4c926f1a9449b491d8c2a1a32458c34508551cf639887170137189c7334017802e103c04d455b8bc222c2227c5e10c0d0cbe12a82630069026e04d88c5002d026e04d8017065e0fac503873d1759026e00b832f118a30a48768a06802f026c00b844f065e344468585db19e250a44f9444f802e0cbc2ed844f160a2bfc57994291315113e00b855b123a176c2278b6b136a33e2227c017065e156c48e85db1292113ca148edf049a2d6a4a4d3cf16e1247648e83eb0ab624744a4832f002e27645118cf928022f02511c017065e156c48e894913b20dbc51191b721b206647794a23802e156c48e8949236e091476f85dd1949276667f8a2928ae177465f494986de276248ec55b065e24741b7801714462ab44a48c4319f24d94512494986de2ef400b8e6312923bcc0cc8aae9293252467a83c107220e4c8c78ab98ac64ada557d0d9078242ea556ccff155a4daa511c36f035a436485d83af0ac22e8a48ec32f002e176c48e8b0515e65004558491d802e0cbc2ad85db123a2f045d98ad90bba2e7248eca2312392ab60a2886b1451288e2ed8a23048a3ce2511c36f072e05145118721155a106c3a682130bca2842556c9d710d630ca511ca2921da31222adc01715d6156c5118b4f279a2ab2511c55b002e0cbc6748a2319925004556c3eb17552aae259925494470dbc2ad89d9835a4364867455b802e156a197c9d901360cbc462919b13f9276619783f10136005c4ec8c3a93e7177465749d98836084c50d49b98b5e1cfa227d3cf089d26d696a8a24889f17745a0432f865e0fc422749ad8ffa1dea227c8c5089d264639c86fd0c69113e00b844f131e113c00b85db15e6515c4c5c5dd15c1251e2fb8758889f005c48e844f1172117c20d82130abd113e2ed844e926f3ce437682e715cd2476621841b042628922afc5dd13ed113e61985dd15b23062197c09b123a0cbc22744b58b6a2612227c401089e3fac5d3444f9fd64fd4585432f87e22474200832f15590e7e184844e865f0e7c1979085074716d4500439f96f2106c10989ae865f176c1b789370e5a0f5438e873d231a1ce419785550e0e157c4e68ba307460e8420c841b03320c2c2ff8063096a1712197c6110e3a1c241b4918d0e7a06e439c9309139a106420d832f041617fc2e185c1208212d4822839e926f2e8484285b513f5247600b83f10ab51f4e15b8ae68ab7309c20d82131409139e69b8ce4895f117c22e8c5488b716b4763424b812e46ea00bc09b095e517c125801716be285c2ed8ced25aa333a00bc24b013612bca2f83eb002e176c3e9845b09ce50a42ad85dd1239156e2ee8c9489cf2ebc50494371981116e6798a1d25aa3352125c4af07d6176c12584e708b60fac4a3855b25aa2bba2adcba7279a2ba222dc45b0bca50a42ad92d521de17744d6455b8bba24da22dc45b0ab609345579437130d156e1c1838906be053c4d844e78496005c2ed84af28be0fac273943d21de2c3a273c24b0bb612bca2f83eb09ce1794a1488b90ab611748778b068ab7177459c44e7968a230c595424b802e176c257945f07d6139c1258b01279a2f0a125c24b13160d7c1c1824d0ab5) (ReplayFast.packedGroup 6 0x1d1c2f783d5044206e42ee84cf1bc652943f987f922c61eb44098809034a1afc2599130a34b079421a8dd0a28310d46e881e52282374a8bbc2b31bb93e4e2c885851bd217f46f34d5b8c9610bc28984888caf25748d28d5a8ca3195c32846cd81ea1b34710851b0df5327664e8db7093641c264ec493092e372a169c2d30b6316c464e4f03872243dc02d81629db70d2ca90487f9e0621fa2c7c5830af21c5a11dc5890b1e08ea6facf931ace06347684def820245da552caa505d60b9c6fa4aa59bde0ba476d4a31984e29940a88b24896b12d465e4a2b92f6281a2cac5950e2d25f64be8aa51462053c5154aa582960534552497d930a258c0a8897ca97f4bf46d14ef9820a3be4a5f554183b205a2778c0f91de105a602a8168aa7f01740b454bf89b652fa7c3cf870605464e8c98542a7c344bc98380130901290e0fd83e892e725cc53f814f148525ee4bd93e1149554f638986931c5954ee38b83e10d3d54e609f81b0aa6f046485855358ada12544ee54dd89e21724a6e5533803e00cc23b48a38c2a228aa98c21121f954be04e815103953cd604880951e694a2e7f28fb5002e1c4c7ed4f87803600ac7c34fd790a2038c06c8091012608940f0814510d624c27c3c34b04dd3a1e15e8ae69aeb0bac1748e8687bf362c1ef4d2b9f0e1a72694c09501263f5a693cd291aea349c1738d2a9aeb0ba41758d74a3b70af44194fdb812e025434f4d8b812a024c9454d739fb6476c5204d299a5235cc1768d8aaa5b00cc018837eaa570bdc18c83e903f603d2a94c61f00620b441be893d0a620fa429181af099d549e04a80970a615496168883f2a470c0c08880baaa43097417f43658bde49820a3c365028e0e12a8fc52324bd547629d89f6aa37466440f5517aa2e2d3a893c1151abd264e893807892cf264c4d7815112cd19b63368682aa333f9406b5127824a449c0bb551788be2d02a8ac4251f3d544e0928176aa2301fc8eed1dd2949543e27781130a2e1532a86c4f91f513d8607f94a509ba3d82a85c28d056951f6082947caa13054453a55078bee3882a40d481158d54164d3824d1435540e542814f14915406510814f16cd444e0859112a9ff189434d54fd8c4a1b4434d54f9a9f21ed2a7dd07f29f3106415b93baa9ef02ac18254f589563b52a79c3292901111622285cf09ad53c672c82dc975b2eb483854ef80aa0302a76c115043d514ea298034a8db14a4a3654eb8ac24aa2a72c363070946be8d791aca88b3f3c9eb53dd809a5112805d3dd07d13c9e312900a9e0753947818f26a9d31bd4788461385da005400387c70efa1dac84582510c26114c319455d87821572a73c6c31da953960e08f269eef144c7bb54e381f201f255dc5e515761d22974c2b108553c9e70e81bb1c193c0e0df8f269def00f403d4d9fa5d206540c48f029a97352c0ca81891ded352e6a5818b1b3d538601c809e825b04b40d154df9cb20b6aa6ec5211cdd536e72c8552a35f46bc19a54d9807201eaa15c5172855535e04e898ea9ab02340458e08a2270c3488954d3806600c41bf843ca9a3060c6ee5117811a0c241739116a99f08ac13c54cd8fde1e12530c973042629827e3c1151f8d532e0278166a993045411254c7a00a120ca62c00f2987005488e54c1873a0ad2424c103109201f2a5fc5030a8552f639687590bde52ee29084cea9731c54387859a8d8f4cf43638698a96f0d1c41f54b584ca52ca1dfc3bf21ed52ce1df855ca9031844a408634a963017c7214f2386163c8aa57c1f1036152b608591e0a26707d489954ab83a606ca8dcc06523711f9608583370a8620343f254a98076049c0dd8101034650a403d54a783de21c279ec5051e7947a608c806d040647a2a52c50b08661202a51c12703ca068a72dc4a309be396aa50c2df05b6090434c549f827211fa961c03b258546d634a91b4a93b044c28b84ef01760084267549b8c3e1a6aa4cd0f90df5525e29d8608a92b1b1434d5493820601f2a48c625127917ee2ed85faa5bb3c1496e8daca91f12ac34c548d8d2a1342a45c24d124104be09781250ae152261b083daa90f05442ba54858ac217bc2d054838e261c2c1de4d579aae01f2a40cae7048a51fe15b82fe907b010441e515b8a0a456a697c1831a5d4dbe34a936e8f3f080c3cf508b81fa422a77fc0fb1dfd40260349008895b023c2565235830e48d28a6c06722994c1e0339306a2c3192c700916104f951f6250803f00f51f2e3e5877500f2001413c4d338312456c24d90bf104a004c0018d32a8f7022c78d5407a80e108219ec34d067a03d2a3cc05d21ba058a936c72524d951de35186eaa8eb0174239547386e60e4a912c4db1f591b363669224a8e3155ca37c14d0ae151b618d8d94a8d70fec1fc80f4a8d33aa46d581851e054cee055933aa8cb016402e81e0a8c740bc7e58e4d243e3fd2a2fc17d0b3a47bc2cd545782fa0ef2a29cca31ccd51460498bbd812203640718bbca8931c3438781429fd3024c04a80e301ca3fa2a22c10d017950f631182570506090aa14c7ad0ee1420e28b854a9837420c60d500d81be40329e5c05d02cd4e6e0fa81e09daf188c76b52f18ac61122136c73525e1096e136825aa5cf07d45cf52e3a5c6359c9738d3ea68f12cc9e55011892217ec2d0500b8d861a6a7e0c731268d3eee0fa8f950449)) (q (ReplayFast.packedGroup 6 0x559c28f85171bc2379432595551def03844108ef6aacf04e46e8808b05ea140432a8dd700d21e348a1879110061ecc6f5916522c60384091801d005e378c24182e307aa29046f485250a3637846f2864b237a3bda241cde31bd6140404582f500d21e44401916522c61e3c409868524ae551c2de8de90a4a146c6f08de50c9610cc35e84830a7212e2aa3c5010062007425e84bb0862136423a8dde8f671404091802f0a4e14a42918de11bd2378c2de8a4108661ecaa61c0230052325407b95a501ea14746f252b5a98612228eac13b027214542898de921ae378232ad5610ca919ae14d95468ccb199433587168f6712f432dc3d52ae9195609e813b005e0a3439886550e2d0bd618387b31bd600bc17a91d50cb60a328ead55f05e90c9601783250d22308a3d9c7b305e939f61f28dd08f670c34ac143579482378a1a6c49b2b210c3e1ab86de85eb031c1838123006200740118029005e32546eb831306160c3c6f58ddb1bb20bd46d080f52ae2374c690834d07aa50c41f28dd10f660b7473e91cd1baa4ad436f8de90ca204f42b48dcf09ae06246f191ad285229023d9cdd7061e37641a683e5006200a4011801d28620c4c6f5802f0d261ecc6f485652692164c0a147b39bae0c2c6ed802905ea008c6d08dd323aa18046f2434d9bae0c2c6ed8c9500520c1c17a802301ea0c3c6ec83131bd600bc17185530d260d34611840a85eb008c6eb91d51bca0c2c6ed83131bd60c1c2948de905ea1ecc89986011ba51ece1898deb0a46378c2938de1086614a46f48023061e37641858ddb01aa033c06681230062007401483d528620f946e885bd14821ebc3d98803097a1a1473e8dd504561d8401e956685eb0c4c6f585231bc6149c6f084330a5237a41878dd90616376c06780cd060e048c01786d705ba0b8c17a83d507ca37546e8822b14821ebc3b0803d2b2147561898deb192a14748ea49538ea61a4c38b4297860e141c64a8953075a460c6e88123027615942c285871bc21c5c24d82971bc616f4a5287f30fee1eb44078a410bda0f543a38414852f460c01895ad1bb656c46f58313052e375aad8c5232b5f1a446fe55ad861a0c246f58e051bb1034606881a5875a0692ad5c5090a26143c6f28de11bc6025c8b651878636461aad4c101032a01ea991c31126454c1e9838480ab4f008485355a5820a5642ad1d09b1bbd56863008de8ab3f124c776559b85665342ab3d5671a415666288959b1bc13256ac881f503fe07ec6e98dcf258a3254ac7d0bf104932561018de92b1e07ec0fa8dd3020232546f0959b1ba2022caa18dd700d2078c3ba91ad1baa56643c6559b8a2a14346f5959d1bc55666aa18dd70616566264ac1fb1ba2022c0fa8dd30202080c6f481ff1b9e4b14ac795431bae078c2888843192a42fc6ed8775235a566aacec43f1c3d566e1528dd4ab330a946ed55979cb20b8a815c2e309ae0f548155595a53e378aac9c1032b2345dc690558fab1e07d46e9558f831207fc6e7558d8a2614546f0857d1bd1562e14b8ddcab1304148dc5587823645e2ac2c503086212e2ac1c29b1bb556066ed94cf855e37728ecc3271c3e149c01680f4a193002c00691d8903b1ba4085830706460c7c6eb8dd92a9a375498a90c92ac52016046823120891ad63748804874737ac06f85090a2614542878de51bc237a46f1857d1bce53fc86885ef214619d460986b5074632242d28ce0863b373c0f78de903d6374432283191bb60c9c6f5873101e603ac072859d091a0c74aa78de30d1220746ea8237006a04fc85e4ef7a14e348218ec2b70daa53fa144c6451bce0c1c029805f1a4237546918105094a3bdc3b7913d0512376418e94cf1bad0a266ea86452b020a246eb5581845a0c3c13c557f823e379428285072a9637828d7c4231f3d399e0c48e318302373a161c30905ce46bc71882c28cc70c8c017813f0cc61c5c73387310519198e01783230cc6557c146557d832a0202abdc6e9066d1db63b68ddcaaf337741488dd4aaef15f46f355758d0a0b8aab9c01104f109ee24d827b0c8a1bd4371557180da045c07a54e99e2253a43798120a3ab0c2c1878ddb23aa376295dc43d257555be2c08de68c9b08ac185850500d6042c07085290a4637a46f1808f0c9a374c0f4916522c6529424981731bbd1936047850500d65594a5287f922c644848b2827703de07b41cd8dcf0c9a3742ab6d5651bb6042c01e807d0ede1fc4aa38deb0a4652946f151e98a2247a46f4556b9ab6192c3fc91211e5d55a6082807caacf0ab46ee55658936124c690907d1bbd558e1738336aac30ec46ee44458a421112aafc3ab1bb94c660469318aabb3764aadd2af1ba155662c08dceaa9b554caa655578c96144c8b187c90906555600a8024aaa7042c189849b1eed50ae275942a903b0b9c40e51e98a1614146f18de5012e47a2aa8c4eb1bbd553e2e990d0a23b0c2c034911d0f1e4454114823110260b946ec86bd255a154c34283e127f9553669082a71bb9552e2c88de8aa930a446ee55479bb60c34085849b1eee55166eb9543853a37728d2c1ff0302160400e8de7093212746f290951a41450619387572a7a494a0d2c1e3234a374c3ec8031024604ec09c91411ba2376c0f68de921ae160421292631bc2379c7cf80df01c204541d28add093237ac2058d210dd2) (q (ReplayFast.packedGroup 6 0x7409e800505ea09fc3228175105a0e6c64a8ddd0cc2376c211840b286245b46f295a52632376495791008cc304f46e78ddd22ee348413f864505ea048cac98661084a374c0c492050f95198613f8a410cc2199c17a81750c8a0014416839b006200740118029005e32543604a4185ea564c0ba827f0c8a4c646ec8005105a0e6c6f58e69223a290404584172ab539a613f865d0ca637ac018801d004600a401786e70dd237949a482e30a9213b476a4a41ab26447419c800d26261f82416c319063e376c6ec9593263105d6ac8827f000a0e6c09e8dcf006200740118029005e32540ba8d23031256346ee8dd31bd6199c3308327084a1b069a4840a82eb0324069827f0c8a04f46e782f502461b040ba47b3a59637623d3d0bf0eea01fa13fc03104fe1242332c6e70dd21eac6f5427f827a373c17a8123003a038428085250a3e14646f48de31bca07bc04795a51bba44bc85392631a4206246e94005827a373c17a8123000a1404292851f0a3237a46f18de503de023cad28762800b564413f8ddb000a37940188565092204f46e78123192a1e9c2be8de903de05ec85f86650312374c1d2882c8ccb564c322813d1b9e0bd43e58dd70cca19a409f8deb1ba21454a3d47a784fe376cac98031092219142b290c3027a0bd42cd8d230f661b0685f87cb061f197c6eb427f800a37940188491004600a464a86c1023e45b48c391d10745001601884910c8a04f417a95a5148237a42be8de722ee348473487b31a4612946ed87a7217e0c3c89087751bae01ec002827e9cd329046f4857d1bce04f43d990bf1a4612943ba83169483569401884910c8a159409e8dcf05ea048c0f785070ec6022c8648dd11bae04fc3324317ab260202187c029192a1b0418b91c922da56ac1878de4901f203c03e495da926203e00282768f6704f46e781230afa348c0bb46c1863204f46e782f5024600c40118029192a03d4ab880f7023634846e9818903ce45340458dd10cb704fc0a090bc864b562c6eb430f8a0637ac6f18669064a0c3a241c5250a3e37a42de8de2834b0a341cd895c827b069409e8345864e37aa09ec1a5027a0c646ed413d827a375c19181a4827b564c1a28de90a2a120c03481391ba2022c17a916522c61e3c890813d1bc2192c32ac65b004904f60d280f3027a04ec01890bc8b2b473c8dc8645007e568a1a2d1d52b26564424180690272374404582f522ca16446f083452aad120e0d280df0272374417a8023005203140f68de91f7e45dc1918deb1a42375c2c88de11eee0d1624e956e834b04e46e887b31bc206940f6954a834b00a40118c95034a03d42418dd3074a0d146f595871bb61ba428480f70caa375c09c8dd10116203c88e4483868a37ac8ea81391ba2079440784831bc60d146f58029004632540d280f501ee19546eb806901160bd40918031005e1e343c791431026165498c86c11bb21a14815480f8f6637840d280311cd1165609c8dd103ca06943d98de100621d1c73486551bae01a409c8dd101160bd40148023192a069407a80f70f1a450c3d98de10906378c09e813b024600c48a793190736376420a83d5034e16ec26b86970b291ece1a28deb0052008c64a81a501ea03dc32a8dd70272374404582f50c96144c4078dd303ca401495a465b802a1222241c3451bd600a40118c95034a03d407b86551bae01a409c8dd101160bd4091802f0a1e120c3a387b31bc2192c4078dd303ca1e343c78ef72632450c4098de91bb2290432d86c0901f03dc8bb83a50fbf55947bb8d208f67120c3a383451bd6143c0148023192a069407a80f70caa375c03481391ba2022c09d82f521ae37a40f687b289070d146f5850f0052008c64a81a501ea03dc32a8dd700d204e46e8808b02760bd409184831bc205f486b84151bd20f540f691371481120e1a28deb0caa375c3258eee868b325409c813d0276203c8d283450e2e05f4a9e4345901e06947d286e30dce325409c813b027a46942418de30052008c07a80f71ba20bd409183bb082a104c1ea8417068a376c19c87df0f5a29042c98de89f4b325409c813b027a46942418de3101e19147d28eef1bc1120e348869509061c5a8d2c80f034a04f409d865124a53bbe0148023192a069407a80f70caa375c09c8dd105ea048c2858eef1bd23bdc0f28dd322ee0e94ab2875d1a413bde045914f298e0e6c8d24eef80d2022c0f6914f0f1a0e6c8a1841507aa2902407c029004632540d280f501ee19546eb806902723744045813d02760bd401887470ea61d5c38b8de903da56bc6f1850d0f6716f43c6880f0bd9120e3a983bb1c59069632a8dd70f6606946ec82310a0201a409c8dd1011604f417a8123192a3bdc6f085250a3e149c6f485d71bc637ac0f685bd0d121e3c3c8848323fa4714890880323ae551c7cc8eef16ad3bdeaaa8de50caa375c3d981a51bb2140403481391ba2022c17a8ef71bd614a42918de91bc607b41a691deaacf458ca524ef78462140409c8dd105ea0074012864b0f9e4c643fd81ed1dee37a421985211bc555563d981a51bb2140407086551bae04e46e882f5005214643e2851b1bc237ac6f4864b03da4c623d9d1771a42040cac041a58a020bd43d981a51bb91ece28086551bae01a409c8dd101160bd400e878d0f1e45943c891432242458c40187b31bd6) (ReplayFast.packedGroup 6 0x14746ee831b053a375c1858dd32b261a8c296819504fe0204791876f0eee566489e87e3068a37a413e841707363e7a1abcdf11ba10d1637583388637047417ac6f3055b14742a8427f894612746ef8de10cb2426a0bac4371c3d04f68818dd081ab07a46fd40c99ba634840c480c901a6035409e807102ea375c6ed8ddd235e0e6c894413d8056325409e831b23d500ae002802b003600b404b8de30a16378432c8ee682eb0c9c64a807100e6375c6f088230a160e6c6f187571aca10549628dd107aa05d209ecddb1ba6348409e8dd70a021d5c13f8d651bc6142c6f086690afa497c6f3868105a509fe64a8757064e4b146e8817507aa557c20a413d864e3254411839b0eae10541ea813d258a37440bac0d31e0e16ec4138824827b172c7834005806200146f081751ba204fc0a0813d0a02144c288850b1bd637a46f185d309ae1a4438b87511ac904f60ba8dd1027a373c17a8123004600a464a827f1bd20d142328deb0bda14a407a82ad1bca0e948fa81191ba6376c690818900c50ab61a2827f1bd211946f585ed055a00146f0813d1b9e0bd409183571ba6079c699912f2b3634821abc34508ca37ac2f6827f1bd20ab41ab8dd7000a378409e8dcf00ce0bd4011802922ee51b4ab28d211bb6471c32d87f90ff644843bc895d02e2020232dc0051bc255942328deb04fe37a429481751ba200c4a5284811bc610bc2e984cf09e2377a232c34504fe37a401181751ba211946ed91f51bca00146f083571bae192c156813d1b9e0bd418781e71ba645dc3ef4465800a37841ab8dd70c9609fc6f48345055a04f46e782f5004600a418781e71ba645dc78b8d212aa637921a2c3571bae00146f08345064e37ac3258319063e376c6ec881d262a37943e787fb1c02356c6f190931bbd0d161a281751ba209fc6f485d31bc616ec1ab8dd7000a37843258e0b0d120c7c6ec4357864605d46e8814106ae198c6f5435786ae0a7c69080050cd637821abc27f1bd20ab409e8dcf004600a464a8de51e2e146c6e980f503ce0464690818904fe37a40ba8dd1000a378409e8dcf05ea048c8978465011e125c6f18ddf0ba6424a156c0230052325407b95a501ea146c6f2427faa8a09fc6e983571bb600146f0865b1bd6192c09e8dcf05ea37743308101055919860f7830e84ff0d5c6ed80051bc2196c6f5864b06323254333866104fe0e6c3b6466782ea37440d583571bb6046c64a8ddd08460872330c0051bc2196c6f5864b027a373c0f782f5061d196e1ab8ddb027a373c0f781751ba20bd40918c950636530c2f687630cb60e6c6e984270236102c0d5821c8bdb05d46e88031005e02340478dd90bda378a32dc3571bb60c6ca61813d1b9e07bc17a8123225e0624a6882ad855a34821abc3572b211956325830e86af564c09e8dcf03de00146f081751ba20bd4018802f061e192c6f58357011a023c6ec8de3064217b6291869505c606bc26b4357827a373c17a81ef1bba05d46e8813f024644bc3b181891a460e6c6e98743084a483a187d005298a12220bac0051bc204f46e7806705ea022c0f595431bae17b46ed81752b2619141878de90a221e443fd92b4861f00a42f68ddb0caa008c64a959306ae03d41878deb2a86375c09e8199000a37846e78031003a1d5c330850b0a0a47a46f18de5074a34846e988230de60e6c8da865a8cc30c3c6f58757005219540118c95027a0664018801d0cc20e6c20a94312201198604595431bae04f46e781eb0bda376cac981750c8a0bd48a745ed861e37ac09e8dcf011600146f082f5004600a464a831b29860d5c07a95710236047c6908dd31bca06242828f1a86af0c3c6f5813d1b9e07ac04580051bc2019c17a85010a4614743c88de31bca1fec1ab4175861e37ac09e8dcf03d6022c0028de100ce0bd46ed95930cc21e443fd81750a4614746f18de506af10cc1a6848082eb376cac9813d1b9e07ac17a808b00ce19843c88815233a45ac0ba8ddd073619541878deb03325124018801d004600a464a86671bd20d5c6ec865b2a86375c118813d1b9e07ac17a8031192a1d1c2f685bb0b7a378c26b84cf0d0a0b241ea840b084a374c30084ed1bc90d5e09e8dcf192a0664a24830f1bd6376c32a81750736199c6f48029004603d4ac981eb05ea022c03386610f2220548ce87ad024600c41ab87470bda16ec2de8de30d2a135a1abcc951952105434a83d506ad199e014802300620074017875722824d2420a466182ea0e6c32a830f1bd606640028de1006200740118029192a1404288850b01ea37a46f187571d861a5432dc415286238b20bacddb0caa550c6eb80051bc204f46e78023005232540ba85010a0a47a407a83a51a42208c6e941759bb6564c0ba4655868a0c3eaa18dd7027a373c0f580051bc20bd43258513105a00146f095431bae192c091802300523254187865501ee5694ac980f51bca376c28d85171bba37a46f1842324fa35ca32ac0051bc2144caa18dd70c9604f46e781eb0116019c17a878f0f2244843fd8654861f00146f085132a86375c325813d1b9e07ac04582f50736453c13fc0051bc204f46e78123004600a464a80f72b4a03d46f2851b0a2e37a478a8de282eb04f46e7808b03d6048c17a8762800b09fc187813d1b9e00c400281ef03d637a46e885250cb5001601880290046)))) (q (q (ReplayFast.packedGroup 6 0x3446eb800b01ee036c06c800507361cd41188de90b1616046f3849d0cca01f46ea803f062e08dc95d8dde84630c2c8bb8d210016144404081e91ba60e94ab2866b12ba001c7b887ce8103002c07b91771a42019418784bd1bca126c04040d1800a3254ab081808103471c000866a805714443f8800b01ee45dc6908065090e122424d800f074a08ec40c400b810237840158231001614940688de88017002c6f280811bc201cc8bb8d212b02550c6eb9593192a4b2c6ec827d0c8a4c5489e876f051216146f3866125050a268bb8d212a86375c0058de5192a02046f080732596376413e8645262a44f43b7813d1bbe08c46e781eb03de37446f480930b1215f407a8289063909f6118800b1bca02046f091771a42560413e8dcf03de37a42be8de72136119213ec00b1bca02047c98de0846308c46ec802b0102378403995812a86375c18591771a42564c0328c9504fa45940478de30a3e4b2a13ec2311bb202046f08073192a4b2c3e491771a420194ac095930056550c6eb830b0102378428f8de3011e46743d685251bd237ec3ee800b1bca149c6f586e90672105c07982311bb2325413e8747082649041cd83d507ca09dc6e880110906069a13ed5812a86375c185959322ee3484032802b0102378428f8de3011e1e443f3800b1bca149c6f586e9222a0b942928de901e608c46ec85fd0d7e379c34285790b0653c2118c00b1bca00ac0408de12b02550c6eb830b22ee3484ac98065192a023498c91650c8a1dcc09e8ddf086e4a7c77084911bc637ac07986892226105c8e2413d807e1284ab4400b801602046f0851900e645dc69095812a86375cac98c95068a4b2c6ec813d0c8a42746ef803f046220043b987c900f205c48eb42318102378428c813d0c8a1244216827d1bc637ac64a807325963764344802b09721364772413d84fa378c6f580811bc2146464a8073068a4b2c6ec86892a86375c118802b2b020c2c00293150f8e1f3c8b587ff0fce0b2435e83d50dce153426c84bb0b76067409e43458102378428c802b00e65604aa18dd70616564c64a834526321eca1a2d5812a86375c185959304fa378c04791771a4201940158791100637ac7fd87dd0102378428c8595192a191484e8491068a377c2168de7007e16148888dcf03121db46e94317800a32540c083a91bb909f60408de10a3200ac03991771a425604aa18dd72b2632549658dd9253e19143c79315100a377c89e803f0ede524c2518de70b0a15f46e781ef1bd100ae0408de104fa379401583171bd6143caca427d84fa37a40408de100e614242818deb1bc6025c7df4317992a02046f08073005637ac2878de322a6140496583a2805709f46f480811bc201cc0158fbe84fb02046f08073192a141c28a850d1bca37ac6f1832722a5020632a8005192a02041cd8e31062e32540f38dd324e237720b8c39b000a32540b88e30810302046f291771a425604ac995431bae0c2c25e800b1bd61d7424b8ddf04fa1f3c3f391611bc6145ca1586c10d0a35e225ec64b0979195628585111bc637a40408de50a3645dc6908655092e55442a5465581023794ac095431bae0c2c8bb8d212b263ddc25ec00b1bd50c5eac095431bae0c2cac983171bd6144c32a43178102002c6f2408188f65604aa18dd7061645dc6909593192a554c18b849b0a0a37ac0408dd9012a0c8407a806f1b9e1fe441587c28103550c6eb91771a42560418585052b26126c3ae86452aa637ac23d831704620c9c3ef87f91b9e44b404980971ba2378c0f684331bd21d5c2c0925301021a143ea88010592067425e47f9800a32540f581ef03ce37446f48dd303a2172e2e581b28fbf550c6eb808d0a0a45dc690849b2b020c2cac987c380ca471a3c7c6c11e4e50aa3b6c30d22ea105c19c86e70d4a152426c84b881a303446ee476385ca0cda3a8c3092ac5034606881ef1b9d1b06275854c8cd7126cab446679cce374a32dc22b007a55a412887c30eed193603980f5005a12421d8c30d22c90d36282849324c90c5e6f08dd7069a375418b8deb2aa656421a6c30b00d65694280954d1bd6148c2948de31bd2023c219834d2272001464a81ef1b9e45dc69094a50ff21fec89087790cb6203a18bc30b0652148c6f185291bd20d3404795a50a021934690803d2ada46e411dc1e91ba50696ac5857d1bce12942928071192a376c2c8823b1b9e348c18b876f228e0c8c0d28dd1012603d433385a3000a32546ed8ddd0cd6348c1d881808cd71dbc8be80df0522375407b8c9507560a343e8822905863762333d5790ccb00f4331c0f700f919862d180051a46460c6ee40818616564c0028c950ee61f24040895d1a46196e1cd818088cb377c01f84a50cca3be4aca4345893a128c6f0909d1bbd09fe30f86428017147437994cf1bb6564c6ee831b1ba60bd406f81191a42019414e8dd706160aa46ea800b1bce065413f834501021b7c3b7868522fa4ac46ec94e90f56378c06a8de8801704646908dd501be0c6c6e986f30a3a119400545ed8cb2426c70f86830886190a005c7430616564c0028c950bda191436f86830c3e196c6e78189228a46b400592428cb706042bd8587198917b6115830b2b26001464a8279227a1dbc8d681891cce0eb46e74465ab3237a40649558868b19646f0864505ea046469094cf1bb6) (q (ReplayFast.packedGroup 6 0x344a309cd171a3e1a9468e424f8a3a1bda034c22b00d20bb402180890f8e184c3be876b0ebe47dc0a3824e9b331cc42ce4d938da23b526c8c69f0d320c843714aa580ba11da413c827154a37ca6bcd52d088135ce2ce813115d9356e16c82429a770d841c34d35835a4ff2699cf751dc606246c04d31856a0a36191828c9a47083487e474587221c3c3a24d218c1e24d2662cd21198a50ca212c4250d3534865638cc58b4a16cc4c24ca9808a119ca6680a0895f12bc6318459193132560c4818b1a692d262828d32948f176c7834a41831236424b9c18f295125760a5814f14b520b603990308017143c005482b80ba4e0c23b482781322a9476c82ed1dd5209604c82e91065207600f802f02c5205606f90a0901f2cb4402cb2708be2ca204dc15f02ba026a3fcc05d1c811f9e4b987e7029a05444d047e793fe052c5a447df83fe0c8c20547d98a2e133a3ebc4db0c091f2e09392c28f4b14343d247c38cd6141497a47b380ca0c2c8884791857a50d23c7c13726fd1db6168952916ee4e623aec3cf10e91b2609981b28d8701549d846bf826607c40d94669821e199e02a80ba8ccb0f0c87b46618d3e0c0c2918e808cab00cc16d82e1064224022e8c04501f606f43eb81a28b2b0f942e8458d85a20c0a2a6d3c50e8a05142d18574897b097c9bd448582be4a12241c6c329210e3e364838e88cb52cc02d83be884b0adc1ec442384ba15721d8c3b1029a053c52343b19506052c5a643a9960614ec57043a58a2e13bc26943a3812e14846c94357953e052c5b743459e023a9c0c28da8867307c4a764325a8d20c9473281931a990c960c681871a7d0c764f685a713ed0c5e7908dcd030a3b02187cc9d094236fa161c1f1043d0a5e044830905d24452144c11f214509f66cf8df484f70dcc0ae928684f31a9437542758f2e055a11dc70b0e1e0b4411890e107d108c6168869e834b131c34f417987220e6409a805503be058a0b8c3271b3104260b292e281a304cca5540cb820e0ec2064c1fb27350206277929700424eaa015c1091b39002e2188d3a80131b6c37185230d3d00161698ea8800755146ee800306160abc6ed4003801600140688003074a141c2848de91bd654546ee4003800a45dc0b8800b024202046f18dd3019637840158dcf1a4200246eb80030ede451c89e929f0c8a55cc41240818056373c8bb850f0a1a0322001cdd30012375c0158dcf22ee34840c481710016048406880050196378407b80790102000c6ef909d0c8a563c3e54009aaf200ac6e791771a4206240b88ddb01a2002c07b80df192a46b43b7917d02f200246ec417981a200140658de10cbe1f420b8c0d1000a002c06f8c95023e56ac6f28deb0a0e37a48d78ddc81a300141cd80d11bae05c42838de901963784069802b1b9e002c07b91771a4244a42be8d2282e300ac6e7800b22ee34846f283a5023e374c4118dda81a30e6c069802b1b9e002c07b91771a4255246ea80d1074a374c0c48179235903460658de122ee348428385091bd237ac33481a4819700ac6e7800b22ee141428985111bca0e94064cdeb019237a2002c0052a89002611682c2800b00ac6e7800b01ee037c8bb8d21000a325413a8dd5045600243b7877522fa44f43dd8277073637740b880d11bb60b0c6ec80cb082e10946e981e71bde45140dc808b06ad032e8bb8d21192a09d46ea822b001603dc06f80090ede44f413b839b02e245f40688ddb0586376413c802b1b9e032c957900903d637420b8c02b1b9e09d46ea822b00121dbc89e82771bba002c07b91771a4201940c481711ba62064212823a801309d46ea822b22ee348401e802b1b9e002c07b80e100f201f469181891bba374c1d2811b027a19ac6ed8ddf1bc208c421b909b0af2191485e90450012432213ac2a91bb908ee046808b001a37646e8827504ed08c6005802b1b9e079c6e983a503de37a48bb8d21094a55da065c02b1b9e002c07b91771a42023404580cb1bb2374413a912881a300ac6e7800b01ee45dc690811b1ba6079c8948ddd0736108c068808d01165572068c02b1b9e002c08d8dd303ce03dc8bb8d2100ca4c82040d1771a4200fc00580f722ee34840028c95027a01e41d286668057002c8bb8d21000a3254015811b1ba6020473383ad1bb9020613e8081227a002c015811f1bca03dc07080df22ee3484118839b0e6a03446eb83530692475c11d8dd906ea0a241898deb1f0a100438b827b0b1a3782144c0d11bae020489e82310736475c6ec800b00560d4c11d827d0236374c07b91771a42019413b800d1032079473e427d801655fc015423b81a2375c040913d04620e6c8eb8dd9001600ac08d8dd3023e379407b91771a42358c6ea8d31062637ac7ca87572b4108c664a80050301020601583250ede002c015811b1ba6047c6f280f722ee34841188de70b0a16046f08de90a0a07a404082971bb908c6252957c805700ac6f085911bd216146f382310bfa3792118c02b1bc216446f485851bce002c08e85ff1ba500ae6ed80d11bae0c2c118876f0fe244f4015823b097a09e400a8484847708c43b787f10056376c0688dd7061645dc005913d000a379409085050902005413b839b0fb100ae118876f1bb603446eb830b22ee348424d849d1bca379c25e8581005637a2118c005192a06048bb8d211bb6) (ReplayFast.packedGroup 6 0x2364038801900da19fc33c88f711fa248412290f90569432603980710c4a1b449b84d9d80e601c46ce9376a1430b641f450758e2e0f9ca6f466d852a19b2837ce61159541b634c869f0642537a6f3c31f1bcd41ae079903097c72f8c5e7853b17b52f8e29b853f17c5417e8428b729aeb35d437540238062008c7b8918f0ab932f626e881e968f024c9884b3b901e2d1c22b8b3a8b5716ac65e5045813a000a713c2e71c4d40c63ac8414a0574f8400793069c2302240478e108b9f173c29092a881c7038c6c58410a04309b4a2945698e2e159e2b485670069405e046808f2041402608d842706b5401690a953f0c853fee118852312793f7e30f930296d72daca1486dc9fab0b441804fa98a4652327d2c08b24593e7e0fd83e32a713e4e0818065061a144c8884e7d81ba03c42a84d7589b61a2a6b1ce7d215d353e2b0859a95df4f1487b840c8fbf0ec44bb815113491ad628486b48f6f35d4001479995de33a23adc40d28622e7a03fd0f707260dcc03f81ff030101fe03f839904ba1d6a03fc39904ba1e649e2807f205a0a3c0fa842706323464205836d0e5e0ef203fd3c500fe08cc2a9407f9c963a9c3cc807f278a0e0480b87b7037e3d5ca57813f07251ede17480fd1d4e01047808125013e1dfc3cb8155224e0d123adc07f00ae1d6c05c47999d4e3c047c8807f278a0e041cc83930e2a1c3c3cc8e4b00ae1d6c12e80b88f33079c0c181250082070407d81550f6e1e5c3bf809f05ca3e7c20c479583c2176c9d1475b80fe043c7c88ea7021a36a40c7803b022240b407b93c507021d6c780847d1eae049c0dd81e502aa1edc3cc84170eea482c3ef8ff28eb7043c0868f911d4e353c6d446dd807604040c7807880ff0e64155839306e60e640dc93c51d4e0e046d4806500761e547808345024a05543c987990eea01e403f86dd018603e400c902d1c96358c1478091202e3fcc3ad832e8f2b43dc21a839306e643dc7538f9321ee4f148ab806f1d4e3d5c093808b007601941c98373073208d40dc838102aa1e4c3ca80f90206392c8168057051e358c01a8ff3202e1d6e216875a8f2b3a9c1c0803b03723d5c093879502a93e7e09280fd008205543cb877f013e0ba4a6d90169f27063c0c081f31f213e16046830922c91bde08f8550804b41ac7e5906520ae00947fa46138dee184a7bccdd923a652927bbc2d129353dc61e090f69e7f148c7374f37898e3b52797c62d04853c8636287589e3f423c25994669e371c7ca014f17879239e278ac5a928e13be677c89970b4a266a77cc5b30b522ca277bc4910b413bbe0fe81b49dd7155c0cd90f10ae217fc87e4ed98b5216944b54ec5829e3b2a760c72d086e14bc2484b518c3a190a515c09105f925ee4bd8a2b150e052c5a84ea982fa050a73ed1ef26091dae0cd876a9cd3167c954859c9c7703946518e3a9ccf017c928425384a6097c01a4e3b8e6a44fa718c19b02960712716c557266538867109503029a052c5a74e21940a25e40a889a686af0d5c5134e0b88ae14dc2d285750c16070427448af86c222ba6acd53921ca06c2411cf3f1e4a3cdc76288231ab138062d285a913b537ee22e94869beb19e494f4df393aa08444bb4defa48a2a7a6f5c96b042629626f4c6c506c9379e38787152b2d14be2fb852e9bcb03c407980e72862328c205497383ca25ca6f1c4472b6137860f391a69bbf07dc1124ddd8a1252b26ecc50b1fbd375626d9584849f047c1274dd38a0a567a3efc3b90fbd36fe07c94d89b7b0d3c17f4db18072538a68cc319226532760c394a696d706eca51466983b219a235fc1cd0d7d2d7e396950696970224a6a41b783f206da59ec1132a1914ce24985329663049491a48218a4238ea40bc3791fa91f3e21f934c8f9300747bc47638a3248721a6c10f1f510c4e087881684e3016c879410b85d25382012c02502163932012c22b004a44f43b780430cd636ac03482b1205d042e11580250f9e1fec325834d209a1f243f08313048a09c4598905f09e6208481782b502161ba43b193dc966308ac01287cf0ff6192c8de839d1b5520863258f2f227a1dbc41080070cd62cc2410c64b1e5e1f3c3fd882116630ac46d546c18a2e1b022e5c1fd026607542e54b2186421a548f944958e1a3c7a187c30f193a127424c84951b690c3e1878b210946127c6de4b21a0da12946d8430f861e41ba3a0c74120a929162d387d78aae3b1c3eb85c093471c1c1ed432d865a1ab4376495b9346256c8cd8b6a92b7291459e895b0a6e2cc24adcb31148a2cf45a5895b16be15245d0867f08e1256e4ad8d19164129162ee8a4496d315bc3818632948b1a045b48a4512b62c846df8dd32651374629f8dcf8dd6156c302495b92b6373c4ad85a316af1c9c8744b0f86a6086c215495b9baa29142ee8dd116d22cf45878b6b16ae256c5b6cdd727ad256e59e8dd116d214ec4ad4b5796da2cf46e88b690a7637645ab8ddb8bca18126eccdd52791375e35194209bab268c1078dd116d2182c6e9c53f166137469ec8dbf161f492439c8b6d0e3a0fdc5874dbf9b7e2cc26e7cb6b0b4e2d2a6e6c5f31c4136fe2d989a29b3f1d0c7c84d9d8d464b825b2c19b0b852d7e33d867516be45a45b24d198b46182c10989a2861f0c3c83a4d15868e4e723b5c15103891bde37b8d150d5e346237bc6a70d56))) (q (ReplayFast.packedGroup 6 0x155c4568b13116a05442ee8a54916b21cc2b88b730b460f2485248ad8aae1d1469b8ab28e8b09743a2488fa5564d8c332478b9e1229a20b7c16f00de118ca238c7107ee2e3c2ee8f0914e91e262ee8a6a8e571774526461987ee2e1a2e2d27f0e3631d22cdc3f719f505be0b7853da88e31920b7c16f0a7a31a46388c6d1fd62e1430c8f39165609141b688ac8a7b01bc0b784630a7a511c6468c891e720914605872b171e166c2e2472b86ce41fc8c58e61056e066c5698a75016e0c0a354d4f30dd9186630c922f0e751866985856d0e7d14f663d92f90e7d05be0b788c518e105be037816f08c614f430c944719061b442e2468b982a1cfa30cc4630a7a248498486191dd619b62ee8a748c3309140a28619166a1774475461986da0e5a2e2c72f0aae1d642ee85e116ca29d22cdc6a328121bb4569832921ae0c1453a80990846066c9118b348a7b155c29e859b20fe0adc7f594fd1905166e5c48d930da212ac2e085e111e514f62ab860f0a7a0d9c3c4453da6da2e3a231cbdd08c3403c39f416f98d22f542308c7502de066c2ee8a6c88c34db463d4121863e52846a094da80df0484340806e867b48242cd9494824301bc090833d1895114e1b383f717010cf633b8c5726da3142160d13b06010afe1228dbc833f4c2462f4121824231a462d8c71129206762d388b4824301bc0ce8121033e318463284b32612317c48685e10b821bfc39d419f833e4ee448685e1148a32220cfc45f277221e463f4121824201bc0cf8c652612317c48694e71e4e178425582b70b821c1c1ec419f80de19dc0ce845f126a21e437e927f19050676090806f18ba31ec2ab819d18ee12cc844908f0bc2243463a871b0c2a46cc3c5419d98f6155c9b68c75121a539c2f084ab0b8104865ea8bdd17a62f4422f900f1d8d01be090806f189a312c33c90c880df19b4037819d18b62524556419d80de04840ce93b918c612cc88f86a50cf2317a0cec06f0cda04846308c5310f219e463f406f8cda048419e8c5d18ee31a4259855718f223e447a9089211e06740cf85e110b24f5c63a86a300de1a2c16082bf0c32206c2f19181281a118407e9134867b2f645ea93b917a104860908c57118a312a090c66d111e316c5e888ed18c2318c4748c5d0966366c62f872b08a62ffc8a4911f057a1a8c56387590bc217140cd8a69003223bc3ac85f90bee152419e946b043602ac21582b30241114e25988b92292447c229846305820afc354853d1b3a268c8444d9d833a067c89a453d8a7a0ccc3784d9b90b2318a556c8b918d9223e336888f155a117c45c870d19112ab663b8c7b18f231a42598557211206640cd8a6d0b4e3b349e99181028a081404c81e0911f2f649dc8bd482df43c42f0816e8e1b223c49a466d8cda35046c9866d0e1a1554556901518952ab6336870d1a821c447bd86990d3e1b5c04a8aad1b363c8c5ff4d9b98be31747878c62955b19b43868d411ef6367422f8aad1b3536766ce8c689ef72f547bd8bd08e1b19b434186d11b261c4438692a90b3e173c07980f126e20a2c8184d418e1a4aa42e78d4097af07fc72f466d8cda19e43368bd718963134864c557202b313c628860f124209143a28b2726aa2e0446485a325a6276a3a2c3cf07324d8c3a24bd78cda2f5c6318c5d18be23bc5e88f0f17fe3c8c36b85f727ad3c3e00c8921048a177c29d9421281a42043518329158e4f5c182820301563c3c17f852125953c3e34e8699056e1c4c3da875d16512f5e787845f1b3619b47878aad9ef62ab45eb845f10f2301476386390b46091446494fb17112f5e5eb85a326f93dee22f892c9e1f19b45ea8c690aae31e46ce84ab1e1d3c8e00c83d128d60d4c215821b0bbd3c3e2e08ecf8bc22db26cec55718ea31e46ce8c0307ee2e1c1b387230a761bac38486a32541367663c8d371596375c34e8699056e1c4c3da875d165919b600c86830e5618943688d9302de1a6c2cf852104064b2c18f94db26e219b4145840b2676177a6cdc87918d53666a0488110b8133ee7678b86955b117c5564bd78e4a43a2556caad10f22b344268b2e955b3b1c2d183cf214924b643c8bd69217189436886a0862b0c54088835a920b31944c58c7a91fb265c12689e091ef006478748ebaa12319244dc6d1292120ee00c8aac8ad3006412a832f0c5615a22cdc62b297512c60558fd482df1b4447940ed921a2f5a039c5ef0b3501be39587590d460f64382868c80db00640af8cfa803301b447b83d1003223dc0b785e110764bcc039806f0e4e168407688eb0aaa12c41c9483ba5e623dc039806f0e4e05bc2f085a10aaa006441d88eb25a6226a46cd1050d0522ce102860a8d63359c6d686011b51092e69f8d5d1a5a368c6d390151b5903b6039806f265503ae3578ae681d344f43b7949281b7141424040718b76133a036c06d003222cc47e406d803201c46cd8019116623f403680718cf22412036c071003222cc15780ed01d603a406d807300de1cdc46c8d990d62158448590c9049601b4a2146b180e601bc35893050bc2367246cc01911f901b607480db044a22cc00c88d9042601b42da85a9125901b6039806d1ef635c47d18fa71f12142c79148b3a61201c400c9389079e0f2445992bf25fe50dca2150d7816e0c124dcc0c500f501c603888f7a712510c4dc92be80e3) (q (ReplayFast.packedGroup 6 0x166ca238c8d18ae241463888791036320c25584b31b2632222e2c8f71279166e0378c7b25f215068428401170d114e63c8c0314da313c20ec21127a503b66468c57120a03b20e2cd3715a505be25585d680df0714340806f0bb200640e2816f00de114c4778c5d083a37a46308b5f06ca51ac351835915ce0af4a40441d98ca2ffc2ed8a6904220b4c20e4453838a01bc2a0859b08a6158439685ef121a0fec6ac85d7273e16e47744541838a05bc037859b0b8a114c2b0872d0bde0d9448686a30d9e565c2a0834b05fe0c049e180dd24de3564a088665a73e175a2a0c5410cca3a1c644466585a643fc84286d08b8b31ec2f7890d0b89166e2ed806e8a832b149dc8ace88a701bc6f481c580de17640e243db86624efa1e1d3f1079e2cca0e2c59b0786071462591e307b617841e8923d21490f6e0e28c631896478c1ed859a838b01bc2f783c3082e166c0b7806f27ae1a8c33285610bb61c745338c551c02276c229820f029a15c49c787030a8207141ec81990bae12ac3768635223e48aa38ec06f0b36176c332845f0e3a42942d183c713ce29cc0a685748e3b166c1e883c28ccb19942cd43dba8ee4f5a1e1c59b00de1c741ed8c63095e1cac4f385a927e215d42b78b33028a15ac1e1824507291cae2f783650ac21c9472f81fb03fe175cace85a087b701bc2f7859b27ae1a8c1ed942118950f6e2cd93d70d460f6c375853b0c06106c5fe43db82de1c741ed8bfd11ae117ca0688b727a615bc2ba881b020e07a4383856b0a1a445c1ec43db8e3a01bc0b783db0bb643ac53343db88be15bc2aa870707b606642eb84ab10351c762cd806f0bde19966278b6d18f1166e03785d900de166c63186651895166e037859b18ae3234332c53b28ee0d922cdc6650b36169c1fb86b78e721bf438e89351701199629e859b0b5e199464684af03391996037944718ae14ec2ed8a750c330b4c99445af97fa1c34605459b80de176463d8c5d0b36300c97c90850c31166e6278c7925f24f4c10989e088c7108c56543c79d9e22da0b7c06f0bb22f542318bd1179e117c33c892c81db14ec838406f80de1a040b7406f803201bc0b780ed078e166c5e888ef18ba2b1c5af946b0a8e0d6437d86a30d8a3a1c630459b85a603b42cd8c7107ee42145c2459b82de03b42d786650f12166c3958557210a1ada365c71306e2154ca4a46b78e8a2d9436285e121fe1ada2d7cbdd07ee417a1e3c0ed02de01bc2ee876b05a60f1c62d8bd118ba319453492390e890f1e037816f01da0b4c2ee834f078e16bc63890ff18d61b2c48689070df516be2d7878994ea3c544f445af8b5e1cac2ab876b0e8b0fdc3a2472b87ee1caa3b5c0191fca0d3c36286fb0a8e1514a35474596ca178487f890d171231fc1b3871d1c651cae8428a4c8b5f29b478a89e0878f01bc5e98bdd0aae177452a83c7137503b6037816f01da316c5e88c650bba29a40cf819b121a17844d185c2883b181c2f090ff121a317a076c16f00de03b433282d3083a31c460085af14d51b4648686b7159a31fc3518e868d6f24343ac872f171119962ee806e8b5f084430385e121fe2434635441d8aae177420e8c0b14ea066c9948ec70a5a112c2d7441d8bba107452c819b21e2178448690ff180910762ab85dd1d8e112c87f841d0a5a4ca453786b70c0910762ee841d033616be2e384ab272a13fa20eca6f0d965262076c06f02de2f745e4900f01d90f1e2d7946e81db177452a82110c0e178487f80ec82df01bc20e816f17a2316c1fb8b830bba1e2a0b7c3c700de05bc20e86650da21cac3a28b2b1592277c1b0814f049a0e1a3a2c06f02de10741e386650da2155c3a290a50b4617743c494710ed51e264c0899712d623f40a88d3a8e8b05bc1e8841c8e5731a44f085dd1e2a29b2368c06f02de10741e386650e560f341fb90a50b461b445648b8513be0d9c2ee8a6b029a083c2b887030c6a0f6417581ca8da30f341fb90a50b46155c2ee8789149a0d9c2b88745028a0f641c98399056e1c4c122869b12421b44537474586ce3c245178e6114e11cae1fb8c69170e0d9c2ee8ef514d90f1e20e816f00de1774332872b0e8a155c2ee876b078e0fdc3c443c78aae1dac1e38f0926e62c1a3b5ca3b1db21daa395c06f02de1cac20e4789a14a168c2ab946f1e1226aa395c3cd0bba09740b09335016a3ec2332c5dd17a629542ab86651626054496b857106be168c87a8b728ccb26ec1e690a50b46177452a947117a510760b7806f083a316c5e8866516521cac2ee8a688e570d8477a466597fe01bc5e88c5b0bba29a40cd9531231605143328b82883b05bc03788ad083a1774395874596564dcc535472b8bba10743958c09166629cc3a289e68e5710742ee872b1e1228eca1b896a8e57155c395819b0aae2d942f093d70d461baca448b170c02106a395c5dd14761cac46485a30ed74b4c4b54745841a1daa20ec7450f1231bc6008ac906621774535841d041a277a3c4c789111e22d45c685dd1e1229ca45ad2ab0b460f0c2ab8571028a43da447c88f1e12223c2ab85dd06ce28bc52c94091b32398483f86a3095629c415b869c911f155c45a819b16ca17849eb86a30dda0f6c1ee87050c6a0b9c4478aa8916b155c447872a8f1331e46018d3715951d163a28c0121d61e223a2c5570e8922b65e98bdb1792) (ReplayFast.packedGroup 6 0x1b8628e86e097fb1c4438981ff02852fc62fc926096d716f45b544bd816212f25eccb5f0786037410d873882d73e7c0fd816b07252f3e5e8826304aa2f3a5e9c71506e62bb25e8c3910732057c3ae4bcf80da1d741c94bc9840607fc2cc44bf86e212fa594cb2905fd2e263f18766970b05940014b839fba2fc25c0cc0702c52d0e2b28b4284cf09942ae425784ce095c01a4b7384ce00d25b6c1372795153e06f80f30a9d29c62368a70968f187c6114b438e6a517a595c21114c12ca69e18300964f17946354b138c42358a2a2c5470a8a03d2583ceb509fd2b3e8718c06959b465c6804acb86da3c0c8718c229593528434e447d8bb611f48ca4ac7880e03d2562c05506092ace1fe83ff01e92ab678081891b512aa610180f494e70fd407a4a718e8a23ca536c7450e2d026e1e593c506de433c12a826313be29b404d862514d529b63c793f68e7b158c39e4a6b86de433c1e58a6984c643649e28a678266058a52cc4cd0461277e1b783cb10e90afe106841a82df277c51d806f192231ec5c78bdd14ce296453a8c65280231c439082bf15a61d342f085d90ac2462c4c58c57033205bc9e342bf8bb2262c83f82b7057e18e2533ca3b181616bc52cca3b00de32445c78721280614f252ad2d718c929360fa910b043d29161a394c12669277e03789df1477103c0378feb172128be353911e93bf32446468b8f17ba41fc15b93790d461aac3538c8329fe32224ddc5dd18ad1b4e36986d501e9244610889109357110485e41218d8a04824d1c35921cd0486090833c904f209c0c68d2692930cec1a480f4925b0384078821c921b17dc07a49078a3a13fa47ec8fd031a062c6b68d6909b635ba47ec8f9031236dc6e584db1b8923e67ce92251f4d23d647a88f909ba136c72248f9a092138472448f59c96417426f904a833f1c949eb926d033e397a440cd4b1f111c3665c912a898707fc2d0419f81e21b7a037c06f07e2067a25fc81d072d0f0e5af881084770d4c440419f87861a0411d83c318ca19dc0cf4453822202fa11dc453047630546058c030e1a2ff42ee85d91802155c52c946f139508ee1e186810786130c25f944b0b4e08ec2ee85ae803300645a345678032159a479c019204109c600c827084a7006412948ed803238ea3adc0190eb523ae00c8de491d300648f243a380320e8a3c7c0190f1d1cf600c873c8137006404d438f80320e3a46bc01923b1231600c9152916b006495d48b1803252c20b8c01902e11b3600c86cc915b0064a95488f803242b2443c019244d220600c91e6909b0064a224811803251aa407c01928d91e2e00c8e428f130064a0f425b8032096a3b5c01916851d7600c8cf68e8b00646514739803222c2197c019065d1cae00c94308e3b0064443470380324742368c0191b291b3e00c92ca8d6f006469e468b80323682304c019239916ae00c8faa8b3700647df454180323f3a263c019212103d600c80f4806b006401a423b8b4e4be4037890504764ecc53a423b98ae176c63885571e3e322411d84010b564f3460d44bf898601bc2638b350a82177453a88eb04224ca42968873097d150648285751d8e23ac29ec5db18e1131e03783c30a7a01bc26385db210a10045c0854117090f1e36282d1078d150684290ff148a17842a044c385a6130c2ee859b0b5f43ac53a459b80de0f0c261853d8bba131e84290ff0a8217849a184011499130e16983c300de131c261853d0b362b4c62b890514ea4f1c8aa93e51d8e4d0c25581990aaa2204638459ba1fe42142a085ef0bbd15064868401171114f61b785df0bde15841b293911236175c1f28eda898f176c263890521b5131e261806f08021ada261c06f0a8231ea229c6810785107e15286fa84771b14168823b078f0cf43ac43c380de0f0c6318bff083e14f45348bff0422277411083c7165205940a588391cf20f245c1441f98c614f42ee8c4b0a76277410985ae878f0dbc1068d830eba2b1a1e1c41f078630242298a59139616a41e38bfd28de155c2ec8c0088a70f0c604841f0bba2ff44e585a9078d0f0e1e184530b3512fe0e580990aea3b2c225840109fe2e1426384bf098637f22d7c60910221baa2cdc06f044205942cd85af132e05444398401135516be106814d0b5e4fc443585d9165516be2388e7b27e2203a2cdca3b27e225aa229c3c308a631e453989e7029a16a42cd85a928de155c2ec8c6e8b3712bc2ba4453a1d60f0c20f806f1bd6114c6c18a2e8a9b19e44f143c3883e01bc2ee859b0b5e12bc1e18b3327e2279a1e1c72513ce0f0c2a645af883e01bc2ee859b0d1616bc36786d108be2134a1983c68da3265ca1f8ca68d9f2c9c56293cd08022e022d7c68b0bba166c2d78b2727e2276a2d7c06f1a421b3c36893f10b5d1b469dc895a8d9f226c2008b8913c650dc597468b883e01bc1b78453002e186400c8d8b079e42ec8c793c48c3318ac9c545afa77227922cdc5dd18f2313c29d8ca713c1118e22f89da88a70dbc3ae441f883e1a2c605441f88c6114c2cd806f288e32341698a7504224ca420f85af166a23ac76585d918e116be108836f1b062b4c9db82d1056e2b9c644441f8dd2107a231cc0318f6166c53688c7165a084497c8c79210a360c2318b8688a7166c22985af0b36511c6468c5714ea14ec30c4453a5f2114a2cdc5db0bba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c15a409b84e601fc1e58f03091e026c1cc839322de0dcc41684ff087e0cba04dc07f04e63c0c247809b0829123e00d8091012e362c06b84ff1062493a20ad29f06820d1c9ff841504ca098c92784ff1cfa45b220ad29f07960e4420a882d160d026e139848f0dee0f2c1a0834727fe2bd404d807f04e61cc41e587150e2620b4a6f84ff0cb21764964427380fe0f7c13985f10bb20f2c56183551f12095413187b10bda0e4a3d8c5b921e6485c3c78f0726ce42e22f8c3df04e623642f6c715204910561e58f090d0509ce39883cb082a095413185ed04e60e4a2f6c7310f1e16e46b944158e620f2c1c882738e2a335a03fc3cb21ce01fa125cecd13b101fe20a85ed0be21ec41e5929d0afa161439385490cfe19e4152825d04c611c494f83cd27a2431424880310882058c1b78f9f149a01bc03f824b13ea09cc6bf47b187964a742be872721760e647d880211c3e1d643d187b08be317c412283cb0bda1c9c20a85490cfe19e4152825d04c611c41e693d115c60dbc9e28a6b1702058c09983e90d2e1d0447a8c4e95c70f2c84145f1879617b420a83991f62008400d83910e261c5425f90bb0e4e19e480a834106a60d1c16d85f110220fec2fb912b0b4117c639387a301ea002426885df0be2168421a85d68bdb2b8c15285ed20ee0f7c20a83cb07221c4c41686430d0541de2f68ae307be10541e582a50d060e4426390258e1e335e1b98aec8bdb2b8c20a83cb210a0d0404d8731068e152415286730ca617b41c8847102de1c54a6f85b905a61a6c625939f174241e4838902520ee1a2466b5085882a026c2a483cb0ce611c48424ae3882a2b8c7cccf9904ca1a0a7ccc3cb1f112b8e1ef84150a920f2c04d8ae307320e4c7cc826308e205bc3ae848d0e812b8e1ef8ae300b60e3412a878f0b724332571c73107960e4415a87150cbe10ac2dc8ae2a1ff431421544158d020d5420a50f3a42e16e42cc482d989a20b220ac5b90829092e125807ea1d300fc3e1441587961054873d4b3077e11941b689df844e1cd44ec4415879610ac0fa8f0f13be105487180730bbd438e90b94730301277e1e590bb04ca11c41e5842b218a487437d86a303ea087c06c93c52176016c12a878f13be0fc41b78f0f0b56058c0188133217a0fa41878b2111ea315c8848c58a1c3194c2c750cd8e6243346b950db8c4a433e7e0873d00693b4e94f8ee124ad1c3638887130e16188458983970e1a35ca711c4f702ea1bea6ffc03108ed355658986429aa73c746aa8d5295ff3b4c57f4c959bfe325471140ed8a9203b2864cc8d0a76315a857c5dd08e142b64f3853b13b5403e4f1892113c13c06780900ea01340246c05091830a3bf2844cd8b01ad42163a0816ea1072934719c74100dd2e365c68e3293eb14dc29f89f4a0e71dac2a9869ea0d727ac92489e8831b3fd40c68ee2a0af11c423b8439120200c4315869f0642415a82fd3c50829415e16d816327894086ac491b901f2392a628ca3b13d1313e6288921189d405633c8d30974314fc65d8ba119c9403e82b931d1b5540267f7849b1fe50026004869a9f9f1a6c34e809711ed0f361e6842a9f7f01745c04fab88e21d027d3c4ed21053e261c883711a613e1e07c81011c393dee7d78e2f05d63f8266bcce108ae32da50fccd7143d3c8e018802102c53c7e7d883989e1f037c077821e9e1311b48fd4f038a321bda769caeb11862bea640c03b0072000a5c6ced319011d063a08b8d25ca36a2780cf011b5212646d24f01893a4c6a77ac549061d3ba63898448991f2a147218a04990332046474ed9857a2baa767c53719752f6e37b91ff08552e3697b84931b452b465c68bdb1fba2b423d1c0f30f453b361c8839300b6089a66bc921142d333e66b8921199d3a468518551063641aa743c05d154a00c40b14e7ba18a47fa72dd20104d231fe63f83988ab722f42ad861a9c8714fc9c74e3b88ba2da2719ce91191538469ad8d709c0319cc38cc7190e7501ce2b0872d00e537ae04883029bcf02540488f870601379693b85989bbf464430494f701e93716389837306e2190c6d0c46d08de00d26cec8e90df5366e1f48a430d91169e2d3873e992f1234576c5b915d925a648a8e7892bb25a44ae89cc98c3438c9c84acf99ae325c8b48c608fbf2b3c0b143b18fbe0ec4501490d8bf224326ccc34b0fa136560378c669adb084493a4d69848a1f4617f83050fa253026abc21314c525c64b8821125b533de07c8cf6814b14bc0524b138c3a2c4a04dcd8b0135042e07c810a969304045a44d4b86324022297c72d0a5d350608e8dde98fb01bc63e4d3d8116384269dc3e11bcd349e0ed81648cc3198434d4cfb80ca355a14bc0fd052d1ece08187b28bdb149c2f646b5861a1ad2456c091115933de0228e5a94bf115c9d347c389361f0a412c32910491f2e0c987ca805707a4015425b84b62f424b8ca5f042625c2653c5392101328e3e483bc98ff01747d84c7b815e48ea63cc5b9215d104e521841298eb0c14181833b05c531be83890370dd241ca636c43d27f131a622e845913d9316e21e94748c4f189c9c540e381ca038a62ac55109fd3136131805d07311fe61b78e410ff2098c9424c4b8e6e511a534ca692175169e7f585a6982b17dc4084243850a0b3412145a78b4e16d44d74c098b4e2d32600c6a71a0d) (ReplayFast.packedGroup 6 0x176c410843f0a8e1662567c5fb02f20dbc43a80171b162f3c3158ad1159d2b8e079938c95a3158c9a94acf8bf642ec1328d8b06de05e412a8263179e21d400b862b219e1a0a20acce926f22eaa13ec27d0d0201fc33c925f064e4e3213ec1790bf60dbc16985b9278a497485d82651b162f3c1558acf0de6177420a847104fa363c8354acf8d06196432885dd08763bd40764acd973a2b847ee8cb691cf23644738ac390f222e46894a6b99c23b645f5499193224d3c9a84a69959a340468388831a05293638a8ee8943f099413f48d997e62ee446c8afa8ad715d42b5856e8cab18ac32a834093bf037c07086e287971b6c47b869301ca0f2a4eccfd71299272e15587409357077c181499199ce4ce46714989931233242f28ce88b97080c2e58b9e931333a48778baa81db11c4076494799ca1a9c6744937aa460bfa477c8e711de334a493cf390c72314c56748ff8b4e184c68b9379177523ee47389211a8e344a477c45708ba32ba473c45908ba326a46ccfdd1a1519962be8664906314fc86447c984fe1e2c836453581de037429a47b185563c7a3adc5850e81160e2bc858313551cc63988a7882f301fc071817910ea0dbc2fd417982f217ec1b78a688e7b263c4e389b71fba2892398cbe5194a348c60c46918422272a0bcc07f02f221d41b7840c8bf701fc20645ed84ba19dc6cc45478d0216e2247c36f0eba1954247417982f24a742a3826500fe05e413182550e4e17b42fd875d006a0e4c86d8565026610345cf80f104063bda32fc4911dc24a7c0798ac88bf701fc131803102c62bba2f6cecd0f921614232818082f3151c13185b902f2095403f85ed0eba00d41c990db026617c63ad8cb9179117b6018862b02c60e4c9e2870f0bda10fc5e940ed947603b20bcc54704ca098c12a868302f21d7486d41798ac605e434145ed9a361a622b3cb2b13a5151e03f90bb081914d61ad950a898f1cb436b8946898b17bc1b28567232a1334348875d2721123e38983410eb912360f78f5888cb1c3c38a820309850f7e16d8008879b3f6c47943cb8c563f3c85b86e28683131434f43178a421a7213dc6a5180109a66688ecb19dd092e22f8ce481372a7c6728cfd1e2a289a03fc3cb00fe0aac03f839922e64ba203fc07f0136092c1df81db1585092e04d94b501361cd41e5836d08ca52cc720824b005a024404b80d901ce154427f82690cf209ec3a088e711fe23ec69088ee84d31cd472080d901ce1544016824505a616e4134830f04f71cd414a9119077909a6484899111f5092e04d846506da01fc1e583bf02ba52cc18b82a50799026e03f83cb01360f7c1a0826904f6480441884c721760e641c88bd1267610dc3878aed03b6092a1efc34f0a6a3f940ed81dd0602086418f8bd920bd0d061ef809b00fe0f2c5e7825d10ea0d1c01980310ac61c3c2a3409b813619fc844807f0796026c12d8033098e12340bc834104ca34c21a0c07f0796026c84485b90432438c10d8341220a03d438794b90a4a2f4a246c3cb0856422403f83cb0136096c31085b9054a44143878bd3105a190a0bcc0310e62325a04dc09b0d0205e220ac1db278905e61e5807f02f2026c215821921c642245ec841507261c5438785b90bb62c2220ac3cb00fe076c215409b80fe0f2c04d839302be05740bc9089062e0f360ed83cc862f1a0c39e8bce81370dc41b783730e1e1c540bc908900fe0f2c5e78547048a0e3404d8679079a086410d90e31d2242bc94e871306ba12343d1841524be17b4807843f0afa41cc2ed8b8d062e123c2f88c7720de2f522f8c5f1190a2b5449b8c8a8be32484593448d8e261c5440894390a5e112220ac7130f4617b421f90730be2105429f8345091a287a2f8cd491e72333a2f6c70f0e2a17ec2d04547a02a0ad4576865f0d0505e61528178882b105457c448d931226cc7ee89c0882b12345db417986aa0f2c03f8391211242ec5e8839902ba05e494e85a306e2503c38983290cf20d041a985471e0620b4245843f0afa161432688110dc61a8410c8415171a1bb4247441583be13fc20a8f8b175a27d430092dc882b4a6c20a84af091a2be22a3c3cb00fe0e44387908921762f441cc815d02f20d4c38a84270495123e5688c86891b2e0c6844415976e2efc4618ba8849749742d08203182a10520bcc70f0e2a026e576848d0d0501fe1e5809b0e4e01fca59836d049501fe04d868100fe17640bc4415a54e0f320bcc09b0cfe05e2139c4c50a6105e61e5809b04e61c9c94e85a302f210546268c7f0ff209541529057079a43fc1028f0f149a1b7c227875882f309740bc9334882b0f2c04d827300fe10541f883f907f6123c1e690ff1cf616ac27f929f15c5123e1ef872706a60a9407a8399072217dc297912b124d10561ef8727082a0dbc9e290bb14d63b3440e8263054a1e3c5c083cd0c5643141f79010882b1e8c5ed8a4d07be1c9c1e6834106a60a9484f92a7225a0e641c884bf221a080c38a8713281e13fc96485a084e719e404dc09b06da11941df94b30796277a06bc091012e03640738c548137026c1e580d7085601fc1398e23082a4a7c86a8547021e13fa20ac6770135035e1aa809b81363e6404d80d704e60f2c246841507320e4c1b9832e81af02540488d8b0602035a20ac27301360f2c20a805b071a095432990ce882b)) (q (ReplayFast.packedGroup 6 0x51415982af05520f04075807f29de12fc2a485b905a6088403982810d921b2c3618b070a7e372c78e81890c151b2e5139415131d1b0e6468a75189e2b4a167c0ed05520b3c3618edb1a760e5a361c3c101d60b3c33e80ed079e1b0c36585b900e51b2e1e080eb05524a1462583cf056619f403788ef0e5a446c5af84710dce0a7415784d3072e16e41698bd31d5e36dc7fe8fd1206e406c80b8f0d1efa011c032822b02061d44092842d17111b0e56c918306e63182242d0eb12f10b3e15482cf072e03b41578d3b2a410b3e154928501da0f041e78c4b00fe0e5c1b991830e7a0acc16785b905a639aa167c2a917861a0c389870f0e2a2bb484d864281db0abc1e080eb090a49aca9082cf0d861b2c1c580ec8d97121415782a9060a1b0c05583c101d60e5c38986cb0d8a1a644c5cfa70df51b2e1e786cb0d051b0e15782a9090a0c141e080eb17421b0c74c8ba113160f3c3414bdba6be2f6652b94fb14a52efe5328bcd186627cc87e4ba1855212145d082af107e01fc1e080eb079e23fa5d0c2a9090a0e5c38982af060a0f0407583cf0d9620843414b9f94ca275c6198f15184d208636286fb293a1a62365c2a9072e0dcc3898820890b12142ed83c10d96121407583cf131637a4341498ba8f2287a410c70f0e2a2e7a365c2a9250a0f0407583970d961c3c4104485853a0aa41e080eb1316362c1b792850bbe12140ae88f71ab603b24c0cd371302106a5cfc3c1079e287c5d08aec93170f04075898b082a20861e788210d052c1e54f8bf7144e2c1c6234821943e187c5d088210716316a410c61f0552287c1e080eb079e0e5c1b8837310412c9e5608ab5131e28d46918af2960f348c67e4af18d361a7431584ce95b315948c149f583f606d24c5c3c10e5a03aa4c0cbbf131d23fe2dc845a8beb13342fa44c9899223f636b869891d3408c3ac45f58bea05ac2eb488193ea42b2335c03d0cd52086410872d0d361a6416d8aed01e653aa410d0dd28b61cb436c86d705b614c4a758aec8f931edc742443b80ba187ca93945b21ba1e3c3e4425b8c3e549c12d8391087210ec387906c8e330a54131825506da01fc39a83cd077a18ac0be80e3065d18a61c7869a8bf72fc447445f1885e43a222dc5ef0e5a2f5c03941218d8a1cb46f48120882b1b14090c1210eb1074e6f485de81db186403640eb8bf603b433e8179079e1c6420a8bdb00fe169c22d85db04ba03b41a590d706de0c1494281d30be22e7c07884d303b23b6c15b862905a616e4238936b073a260c41080eb1906230c66d4821944a322465b88fd1aa517c66858caf1a0a34449a38cf088b7105412e928501da0d2c18280550e32362c0bc83cf00fe3c8c53385b90be11056076867d082a005c22d45cb98fa32c450e8c45187910560bc83cf05a620840bc83cf08b6177438c85b90b961a8c20a8881131615d40a29285048a15aa440cd05220e3442410c71915b1172e22d8179055201fc2ed871906de18a46c59285090a057447b88210d31116e0bc83cf0b7201fc22d836f0c520aa494285cb1e46387c2cc445b82f20f3c03f80ed0e3219f415782a9056623fc11085a7250a0dbc3148e87097e0b4c2dc93fd14ce01545938b0708b62602364d3fd11021b2247fd28506de23fa4f9c9d7041e299247fc6291e4616e46b18699253e16641018d65173d2086410929f0b31220607782dd14851c6633b80ec88b727cc440898913d10a064eb8881158103b622d8179079e0a042d380ed1a3e2f14309937881db01fc0bc83cf0502169c38c80ed04ca116c47f8af1189923fe47f8bd88e331c6414085a702f20f3c22d861315e2345c68e9409160a3144600c2b728692bf66448c57096631c2578c17905020f3c22d88ffa65a23fa38cc07f0502169c0bc83cf188631246598b7e88b719cc076428180fe0a0420642bf97d653ec5d5428181da287c225807f02f20f3c1408719191a289c62382bf153e176c67e845b19c91c6670080ec850303b450f8265250a017403f861f06de0a0422595270ce605e41e7871915fa300401a8ce91e46176c5784c018896437467485d915e32bc49fa4afd82f20f3c076867317b61c6462a8c01281205e41e780ed0ce62f6c38c932d15f930063558c0098ab01fc0bc83cf01da19cc38c932d1881314e355874a98a309741b7807f08260cec17f4c4f841a360a626cbfb189253ec5e34c019a6e2bf25edc36f00fe0974168883f0676104a140cd5b05b20a042094629886a07fc5cf42438c52090a5ecc5a717f62f1c73b907e97a337bc20d4bbf841a28d2142cd8b00da18941424ba1a53e49cc34c4285850a356a5c1ca1b19a633c4a388a96965702d401a4881992a35ec1768880964f2bfc583898913e52c1e6bd8c9511020bb451a82bf1581262650d845d140903b60bc83cf0d0605e41598179079e01fc15782a901da10342ee92850bb22b7457185511312314451d8a75057e302a4c4c2211d0e0b4c2dc830f0cb21cfc4c48b0712e237bc22e8c6e960f3e747d684a11ae103b60bc83cf0a920b4c2dc847101da1cfc57ccba111de41c257ac6e50df5118e4ee846313c12bbe2ba8a6a879718b41e54ad197e60af457d4acf85a638ec64743cb91ee0f2c04a8fce959b2b345f2427d94421aac51441798bf60dbc0bc8d8b179e4f1492e8875002e18ac13e8acf0d32) (q (ReplayFast.packedGroup 6 0x1cc076816b04b6097443a8edb06961764389837126ca2084182425b80e605ac076825b080e10245af8343159619f40b543438d8a3d242a28d9c84b705ac1a18c4b0cfa096a1a1c07f0e5a099c36288e92412037c1a1898a84b7236412d806f08ba2b0a12dcbeb175629ac83f416b81da05ac12d4373959e01ba15fc81d00fe0a345f88f1f08160c6402782b482bb286c2aa8b8281db01cc2ec807f01da09741e08c4b06e605742428bd9029a0afa1b9cbbf0ea22f6c134c329275103b615480ec82bf1584317939081db01cc2ec807f18962e7c03f8c4b0782096c07685b90e5a099c242821305a608840af8f7305ce3e02133d11b063e23a20afc68702bd03b625a80ec84b701cc625807f0bb21b2c5328bcd13e630cc0ae90fc82f316cc721415f94ca275c61394711865057653289d7029a309a076ca3515d6263ca388af280e703b4039815d2176098c12a836f10ea362c5e7815f02f223cc315801682bf03b4039815d06de21d46c58bcf0c32005a0aec07302ba05e40af88c901da176c03f807302ba05e42ae8f7102be099c340825b028a168c122892706e6172c996826886e729a4675415f84b601cc0ae8179084615749f38f71028a099c625828708e216e41698aef2035057612d80ed00e6057412e887502c234ec4d5415d81da01cc22d867f0d024294392806f0a9242bc0ae836d0aba0a54155875b0779057622d867f01da1a048578073214a1524037815d0556057c1c68741014a163a0afc45b0cfe03b412d8681215e176ca1d8073214a01fc1c983732746057c5de8bce82bf1c94526857d09161d6493686de82bb116c33f80ed04b61a0485785db287601cc852807f07320e440af815d0e2a1c4c1b887b10892119606c90a688b7116c2ae824518963dc412d836d0e5e446c1338c6d050e0b4c2dc901b15a22b3222dcc4b04b6116c122826500de23ec46c445b84b6312c22d88e700dd116e03983910e2619f46258399028a096c16988f884b701cc12d817908771c642ae425b80e6096c21d812084b71cb4076807304b6108c12e887502c20d743898f35179e132422d867f214a152403787d10b4626ac2ed832905ee252415b8bf10d464dbc23884651c761bb41ec8be888cb23d45f0907f1729116e039868306e61c5450f882d15d9096e03980ed04b601bc238854908b605740af846504aa0e3415586191dce1d02232c46501da116c0ae807f0bb601cc85285a304b601bc0af872d07221c54a6d8fcf0d46131471d8911158a280c6228c98898b22f46568cd127d233ba232cc4b00e603b412d844688b701cc076825b0e5a0e4c1cc87150e26176c83684c7099e39bc21f82ab0a9238ca223c47100de152416985b915f1096e132825b143d10ee21185ec81db01cc076836f21764f1443a82630876299c86c443b81da01cc21d81790e3242ea13ec27d144d10ee03980ed2176098c2ef8265278a1cb43ef872d04c609541b78d8b0ad206bc26243df852a111a076c43b00e603b40bc83df1595111e0bc836d1d9a0ef221dc07301da05e438c80ed00e615740bc43df80e603b41338178872b315c9a38c70850f23bc482428185060a1c1ef40ed80e601fc076842310ea177c22d85ef0e2a1cb42638e5f0bea1244232416b9cb61a0a076c72d00e601fc21d8b5f024203b42f7856102d646549cf8dfd088e16848c68bd681db10ec62581210d020a041b6872d072a19f4636814500fe2a5c03788ef0e620884169854701da084c7ce4395989610ec09086810cfa2a5c0398281072a0914568c8fb00dd1cc6620916918310a06625843b0d02048433e8a97050201ba21dc07308761cc433f8acb087601fc22d85de9397013c3d8445b8e5a17bc5eb845a88931cb401a90a7089203742be8e5e8e631a0c133807f11fe2b5c03f8c4b0876272c2a4873091f32b443214731828a08842dc82d31e4651e407684d5042623e43984ad784ca01cc1cc49cb94ca30646138e0b18151ec61468535259e0ad221dc0730f620db413384c70c32124421d847100de15244e583948f63131c56b843b9e461244039843b08e201bc2a48741009e1ec256bc07f00e6177c2f7926f02d60e4c232929f232910ee3968265143e10ec1cc4ad1889615d46708cdb14d650d467248e98d8a23a2125c24b19752a5e6578d0b17e62a5c6788acd03365162566cad11a15244671d891118492b1671d94090dd64f5456b49119c7639c46074827952a3344677947114311a1e34384848ea32f64242820f08411cf640e86c88ccb1594630445b8e5a17bc2b0845b1cbe16840fd86648d97260404d46c395d6326c04e8a848ae72ff40a185811cbd0e2e5028d21143503b607689d6859f1c2ca4a40ed931e27dc488897880e70b3c07681df00e60aa499340ed859e03b403982a9078203ac39682af07162b143ef45558b52334a1c5c2cf05520f041e794790c8616e4386407381da0abc15483c101d60f3c62580730cfa01bc1c5847111de16e416980171fa240dc57f911b05ce406a1c5c073078203ac33e806f059e467c62580ed079e0e2c0a282b3055e0aa403f94ef11de12fc791862f272215542b086c922362c9c361857314091b0e41385b91c550a06566889122d218446894073859e467c1e78683078203ac39682cf07160aa4039815f1ece16e46aa4073989603b41e782cf0716) (ReplayFast.packedGroup 6 0x11bc01a863b18450bf617e82610cfe4b7c1fb86730a921a1c5228283105a0fd405885db0b72111c32d8887076e23ca416c67f05a638842dc81651d790bf696f80b504c20d1c86b867f07ee19cc522828305a638847d885b91042187c5388fde84a7094c17e47198e6a1c62413d47f0d19197e1bc865e8ff31fe44c748218c261b6c75f481d8896091413f47f993ee059471080bf208a25e23f2cd1d1cee247468b46558caa00d412b846f04fd1e5600f802f017a059c3ca406180c2221a3efc46d08de1d123e8c6ab1a190e4e3158a5907251ede2a2933f09fd1ec600187b705da3a523c7c57b1b0918a61ba834b1faa499c16880ab07fe1d6c31444b186ea100493383fd0eb60f3c1a484b08eb718ac0d588f704a602c42c647518616456239eca350296263a0cdc19b16b51cdea268b348e630b4c2dc828708e21a1c2a490708e330de4a2b428180120a046b082b48e1b4bb44e146d981ea0e3c99e8ac88dab0ddc14182371cb23cba369c45b10f11b2e22e8b388d9316b497746b7997e117c674468790623b3c64646678a7e506a197c375065d19867e7869f0a4605c232fc5651d51196e39a84471612158c01a46278812151230cc45d08b2303a2fdc295047236f22fac6c51d321d6410185448bdb025451545d180a611da2e5ce990d8a2d7c7a485fa8ae746646d8456b9faa0a942c6456993be0ab2246c569091a3b222b4c1eb03da3c121fdcb010ed50c7639b85b506390fe61fd83f910221b3438586c68abb0914262441385a2104a2aac6c513460f0a29ac2d11ff64acc3b544c985a2524436a84128487090c63a44c780de3162262d0f9107d12fe312888e891f103c4bd448b8c1a0dca231c9f113fa115c4f0445b98d2118a224c6e90fc90e663188398888f00c45a143418c560d0221dc1e50ba1108e08888ac87bf163499d809101621dac7fd871311ee06ac93343cf85a224f452186d300110f1e3538d7487831aac738439988be11646ca4397aa5a2512180d41d0ac20c021c8c73502fa159458443739ce2486c19fc6a3291d090e02a8242865f0a0c6ad4301876a168211ec0f304790b3e6039004857f3c3c862921d15e90a16168866084cf546c81d4265aa4a01642c642639f963fd4832865b1b5509763968bb127210956255825484b7495c94a830484ab1a8c92b4243926e199c06f82e2843b526c92b82db01e639ba0cfd52702b905fe2048ac682d7284425989f682c337942cb415f85a20b3c1e3415d8db21b5c07a40ed8a924192075ce5926c9038e64d85a913ed026e15b84ab0a6101ce06f833f063e2ca418084fb0df501b636292090d321c2c1334023804601cc6c580ed004619e4075807306de362c011862701c6026c0ae825d048601b4942415d804601cc1b780eb0c4e038c04d815d250a0a1400b415d80e6362c1548bce81c7008c039836f01d6189c2f780e307d2465470285d92979038e075807306de15849c885ef086a31e2039c0230cf201fc039815f02ba3ee4071415f804601cc1b6807f07822ae4625815f13b22f3a0afc07307820db4011828b27be06dc0bf8423189601fc0ae8095012e0364071887d1126234c4718851129a242c10e820d033640f44ab415d804603b61b683c105164f7c55c817d1075026e01180ed01d501ce03980eb00fe23fa039c0eb0046312c33b867300e619cc33b809a81db19dc3398c4b0137026c1b9815c80e71774223402380e6177401180ed02be100439383cf07be42ea0afc0ed00461c9c1b78d8b079e42ec12a93c504c61e3c38b867f01d64294202806f05561fe42d180a5225616842f087410a5a1812076c15f01da008c39383cf07bd057e0b580ed80461c9c1e7867f01da057c211836d02c2098c14a8ca302c505862ae815f80460f3c0768f23103a19fc743806f0e4e1a04039815f048a097413182ab0fbe2e042ec865f0c1a42942d181610aa61a74276874082c31a8c3a0852d0dd618d4413415f80460f3c0768f230cfe3a1c037815f0fa20afc158824f1c3e1d020afc023079e03b440e87270d0219fc03f815f13961f7a0afc023079e03b440e8727051a3c8c33f8e8700fe01bc340865f02be013c29a82b51cbe0a243a0415f80460f3c78f40ed80460f3c87b8023079e01fc85282210b4619fc037868101da0914155815f033e17bc2fc85810afa102c97180df21461d042258161104e15ac50141618c7225c495e415f81da098c12a8023079e058485287270d0219fc039807f0caa176482b89f501ae0cbc24785650ae64e42076d299004703b46c5836f02be108c2ae825504c623cc12d802311ee005a12dc0ed02be157412a836f078243dc211807304b61764364425b81da057c200825a82bf03b41b78d8b00e603ac13285dd0bb21cb42028b5f080615141a1936101ea19f433287f9036613fc1f480af23e6057a132c0730bba03ac396826501da0dbc6c580730722097463d9285072e1f7c05a805d060a0c0c19d890d0eb2101435b8f11120d0e5e2ec839385a2366a1c8cc4b00fe01cc2ec8391173d057e1b79285097e3c8c0af873c8723312c03f898117a1099607580ed06de362c0398265072242ec2dc872d0e1a0abc14e8643272211bc7df878f21ae356c00b40ed80e61774076439184ca37141cb40ed81da05ac07583c10e6a0f7a12dc3c1087505ae2ae80ea81db)))) (q (q (ReplayFast.packedGroup 6 0x3fbc1f0843f217911b63b8877d0ede08347f6811f1fce0c3408c8d8100ca044c7178039011204747ba80f708da20640f38ee30272161c26f8ff10ba6527c0db81b90216194e1f28fe08b0f028c05082e9037237c47f0446d81ee047c08c81131c5e04747ba820d1fda0cd43b8877d01c20364289850f1fde3fc421f894109b23b7494f90c31d1e16243298c0704e10cd63bb87e30ee21df43b98fe7061a36040328faf107a422c8fb82ed1d1e137c0dc81bd066a3fc479d8207026629f423f85151fed083608f8fe7061a04646c08065022638bc01c8089023a3dd407b846d1fde144c1068ff5093a56a43b787710eee20643be87e303d207940f38ff71e763b8c2c38faf23ee0bb44334587827203646e38735076a23fc45a420d823a3dd4106856783d214ae0f38ff7091f1604771420d88da3fbc289811f1fce0c3408c8d8100ca044c7178039011204747ba80f701ba036453e919d10321dcc3be87dd23521b7469983bd041a3a3c2bd858702fa3ebc11b88b5071a4f2a236c11f1fce0c3408c8d81022638bc01c8089023a3dd407b846d0afa16147fb8d330a2a07a48d4446d886e427408f8fe7061a04646c081131c5e00e4044811d1eea3fd40ca846d0b223b8c247850f1fe213ac84982ef0b763cec2a4893b0cde4fe4747448f83ce03dc8d4446d823a3dd47fa85ff1fed111e6c08ff32012128484d8fec877b3dd46c08d33031e44ac74743bb842225b219dd02327ad0b3647d86ce828724b440a801922f2050a0b0c9271be5018649b8566804b177433e8673004619fc012861f00c2058416683f105a616e40b28e211041058603080250c46187c33f82610bba19f4339802302ca388416985b9000a2084157816107a50b36311861f26ca3452030c2612322009431086230cfe19cc2d38061060a02d444385b9088d018613091910046177415882af05361c6401a8165016a01820b0c40126ca0bfa012c2610c8600940b042638dd60a120cfc9d91a85058627e8304804b05841a4829b055e0984321846d0cfe19f4339819f0922098c0ff82030aa246dc2dc802484c7067c1a482610d9e37ac4a4419f82c2123c14d82af068e0984321846d266219cc475819f04c61cd41de4263868e098a0cfc161091e0a6c15782610c860d1c339819f04c72b8c76084f70bee14aa0cfd33104c2190c236834711d603c419d83bb102e42dca1e82cd248217dc6c3416186920a6c15782610c860ac419d846d0cfe19f433982e50c62387c0b087b10e2a12540ff819f0a3a32ac131419f8dc6067c36f47b186760984321846d266219f433987b10dc61b7c397952714d91ec6130864308da4cc4073874511a10586130864308da387c14d82af05620cec33f867d0ce60b94318816110fa16e4131c2d304c50586130864308da387c33f85b906920cec33e867302c21b7c5e4819e82c31d5c3a9833b068e0984321933101ce03c420584fd06060b340b042639e02098a247c26109e2190a139cb7704e50efe1df8c41091e43ac54d426984221084134935e8f4b46fc40e930c8f2b0914a7d4781a2fe0914a7c45ad8b5a1d2622e92ee877f008c5b3848f15360efc5dd88391441123e24785db19b633d496a8a20867f17949a5833f0e910efe24783bf07d6431c5fa43bf828a0efca808cda8dab09141a382fe8cab4c94346448f80462d9a243c5a71c410e46391871f178d0dde320847085fb294c0a88baa85df174ca5d42b98f02143404780fb1dfe1e3410b824705722c3417742d58862137c3d289ad01410a0e28d8aa885031ec43e4423b811a40e2076c0ed0cfa549c1e2802318960bf2076c67f2a4e0f141f58b470cfa08ec32a80ec84770f14a9380230cfa19cc5a387350cfe187c1f5801f00660ddca1e828328821b541c88ed305aa15ec5b682d307ee00147fa888f050208ec24740ed989616e416980ec872300d43a28ada800b16e400243539dda121c828864b1fd908ee1fa83530bb60fac1c8823b068e0d5401188f713ea21dc38a83cd1a3217743ca49f5a54a1484564448f891e38824f9cfcd20660bb472749e7a9223222445cd69124114d6122888a84e7187c99885d905a224f411882730e56547c93385351486132484384be850b318c4f3802327e22cca132c61f16ee0b4413f8285034a09924f8c2211cf1277e6a88c828827100420949d9a63e3aca232c01b08c91cee39d840f0e3632124e5c2d11fb1270e1358259006926ae640807a8f131e240c0498b80d6023c285916493030c2c997420d820e0bb48fb820d0669255e1098c02926f083c5304927841e355a16fc01705bd24466d38dad0b7a3572486c233004609ba485d2670e2608c2483c6a50d51104e2ec861f1eee0b4499883410e560c9c9338a430826421c5bc4905849a008c58842bd931e0af44e348ff8b16164c11b48fb81be037420540619b42018247cc0fd1f0923be08c810d09fd239e1f1837e91c70f8c96048d98cfe01ba1ccc06f18fa0e6462c48d3803a37fa456c945099d224e06f9034911f0e6c1ce82b1055639348178fcb10eb0c2c43a484d849e213243ec51d0dc50de61bc90e481db1a1c076487580d24cba41dd505131d14467f785111fed20c61d8897b28361f9a416c3b112f61aac3f3465baa3a289a030c0610c8511be710910912f5096e37586f10d460ca412d43b788da) (q (ReplayFast.packedGroup 6 0x17bc9c2444784c60ed409d8dc68877060c7478023026a4f2a19ac6031fe909c62be865d1fdd098e1068ff304c63fd41388e2f021e085a138c43b1b02098c7fa85eb041a3fcc1388fed088e06343e68334888f09c47f6865101b203842f580df0afe3dd43688fe7087636041318ff5005608347f98dbf1de21dbc3bc82e505da0ba43fe880d1f5e3f8491491f31ff21a1434a8dd51fe109c632880d901c217ac06f857f1eea1b447f3843b1b0200ac138852b1de109c632880d901c217ac06f857f1eea1b4421d8d8104c63fd41068ff3031a064c74781310b2616442c5843d04e2111c7f746518bd608347f984dd1fe21384a6e8fec8aff098c7fa8577841a113e3018ff28877098c7fa8297841a0a5c7f942638bd619447f786631c5e113c131804f1fd909068b18dd2809f08347f984e1022e3f9c015804f1ff23774403877d0481013e783820d1fe6138401585bb009e3cec2e98f791fe1013e1068ff309c204547ba843b0246049c7478a47009e058a131c44f0cc638bc1068ff300a6098c22781171fce198c717820d1fe619447f7802b0aee3ebc8458785101a3774021c0431ff115de22785eb00a615fc2bb87170c7e3902227c6511fde17ac33585a3089d111e7f38faf088e4664845466b9b02083432e8ff28cc708347f985eb0ca23fbc0868d81021e3dd432ec58116923b8a328c57d0bd708347f980e11fee17f47fa85730b063fba2b9c0dd01be03841068ff31fee18047ba85ab1c5e04546c0803902363f9c015865d1fe215cc29d86511ff20c344248ff309c23fb47f3852b85ca0bb41748faf1fc2017c29545738cba3fc406e80df01c208347f986011eea16ac7178089022a3604032811b1fce141c015857305ca0bb41748faf1fc22c848f98ff90d0a0c3437486b5226217ac3de880a8ae7037406f80e1041a3fcc3008f750b5638bc08a8d81005615cc40f465d841a3fcc3008f7502363f9c06e80df01c216ac71781151b02141c01584330cba32f4ab3877e8cbb08347f984dd0056037c17282ed05d23ebc7f091f30d0a12e422288008ca3046c7f381151b020224035820d1fe6141c01580f701c2037406c84d909c2159c48d8fed1fc210e4737830909a21a1432887d522d6468c3b9919d12aa111c0f68ee300be3cec09c87888ca30ba4184806b058a4ac41148faf1162111447c81ed03de3cec09c8ee28acf13642708fa908723fb2295c6411219111e6c0866b1f5d11163b98db086a716147fa402b841a3fcc0158ff5094a360414bc115042f180c7ba402b805608347f980e1042e19642be84470ca23fda10bc02b041a3fcc07082171fee0d4c7f6909b086e1914870865d0b0a3b8c14b8fe70236135a14bc0dd01be036414b8e2f00b21cac3a29030852f08347f98ff90dd20c347fb81ef00ce142407b808912aa204c35e86851a760a5c7f04353842e3fdc1068ff3094219446c042178afa00ae1068ff301ee40247f78117021a0454035850509263f9c7178f751fda02241a9877b0efa010c7fc830d233a00ac2954043822e3f9c035820d1fe614140868e2f06a61dec3fe917d00a6159c3318ff700863fc46ec85bb1e0d010e08b8fe7022a3dd40868e2f087211147f08043042d198e1068ff30ca3045426bc6011ee9111634a8d3b088a19447614043808645f4044820d1fe6038418492b122ce00ac3428f3b1fee174c26b4567841a3fcc07084d909ba3fc421c8fa909a211d47f086850c824ac47d7435380a60904131c4d909ba4a4c7f84241a116085e1558fae841b044c08c8e2f1b02090481d8241041a3fe408c8d81023a3dd40898e2f023e3f9c29680f701c2037c3b787710ee61ff43be826306a611b410b8e8f0ace3fdc33181751fda1bcc32c8e1f253e1b7c2168ff10d0a137c28684b88cc736040328039106e144402e88f91fc2198c7d7908b23ee13640dc81bd21ba37c479d466386ee190426c890d05ca028a2b3cd810072159c41b805d0de6152426c908b01463ebc17282e90c82161e4868fe08acf11b42be8ff488db128c24e8fed077b05d47f7435383d2079c2b38ff71dc63fd424e83358b223fba131c20d1ff214b43798262842f1dd43dd87710efa1dbc03281c1107a3bfc10b810b1f5e0b941958fe11642181406a8ff0848304646c08065022638bc01c811d1eea047c7f380dd01b20654699818f077a3fd474781310b0a16047f785111fee07a419a86630ede1dcc3f888f91dda12047f08fed085a1e3c120805d00690cd608c8d81023a3dd40ca8ff51a66063c7478585026220dc01193ca841b04646c081131c5e00e408e80f7041a0cd47fa83531fee161c41b846d00f61b8e2c08d3288db161c7f7851306a63fdc08f8fe7061a04646c08065022638bc044811d1eea03dc3b7846d1032079479d4587866a3fd41a9857d1fed0d4e19a8ff5041a047c7f3830d0d4604646c08065022638bc01c8089023a3dd407b851503d229f48b1877306a620dc8d48119023a161469943539b0236fc699858506a63fba19ac20d1fda047c7f3830d0232360403281131c5e00e4044811d1eea03dc25195a90ede0cd47fb851503d2206219ac0f7023e04640898e2f023a3dd41068fed1b0200e425195a9066a1dc43be8773032a01947f380e101be11b479d81bd03ca33dc08580a1013e29f47f88fe109b20b9428985cf1ac2) (ReplayFast.packedGroup 6 0x1c640d38ff51626166412e859d0bc21c9c60d90ef182508263ba8029093a456c6df8ff309f238ba0d3c8d30b721c9c31d8c06826b0174927843708e613641048f3b043608940178123026a04c477181a70c3a3f020d3c1eb086e00a494f849123de49cc7698ff101e614047fb925b0b7a1e843d687ff034e12ec1ea82e310690896011953e8437017421b928e841b20d44f2420980ba493c0498133110e10dc23985dd00ba493c0119004832704cc0e6923f00fe40120c6c02b094242c46c041699f5e00a46c086f91fce0bb413341639b7e01ec717810305f63f9a051c49d0866142c97a8dbe805300ac0518f7502c636040148ff5031a064c0f98e8f242e089487a82d28053058c6c080a31eea00ac014821f03e63b8c0c28e8f044201fc6934029805206447f9416380523fcc0518f750056058c0b481918b721a040c3c5dd0a9105a610f85471cf9058e0148ff302c654dc74741639fea00a47f991f11fda028c7ba802b030e3b8c85585dd02c63e9c7f841639fea058c71784df0b6a4a74071416381463dd40ee8162805300a40b1c0a31eea00ac10f80a303ea3dd2014c029014604f60ee8f748053028c7ba81f50051045e0158172805300a40518f75084e4072028c1f31b0a18ec02884d908e1010e09893ca805300a47f6802b02e6010a06cc0ff23260282021c0291fda0ad4320805f1b02010c0118e2f01463dd4015882b1d1e061477181f300a2136426e811708e9014601c95690ee21df407f92070141010e296802b02e6402473382b4805338bc07f802b09c200a424984a11fde360415590a705623ebc0108fe705da422c70f87831ff21f8c186957a805338bc2708045089614b402881630086036404b8ff109fe10c423380230052006c44f8167029e3a3a06ccd8109c203fc0518f7501b204f43b887790efa203440f854305ca1b9c6a5404380a2360471787ef0085058e0288d811fce38bc22284e10efe2004404881f2116377417282e91f5e3fe47f0823316420c8416e8ff10d0a5612028ce2f025a00840288faf09c20ac47f3908b0efe1e148b1880d1bba3fe470f8dd31fdd04b601590a681b314242838ff9101e3fda051c02b0146360406c8ee3030642c4747410f89c232a206cc0a31b02043c09c812d1fe6058c7fa819101b23a3a0b1c02b02e63fb42c282ab05623fbc1ce8faf1fce38bc1768532825b043c04980a31b0200ac1559537073a0ac47d78e8f1c5e3f9c0c8808901f607048fb8ff50ef616142c087c51fde3fdc2888ff900d607a4104410f81463604015810f1d1e06447fa812d003a429a096c5811fee3a3c01581731fda012479d81bb1abe0e747d78e2f01f60b547f882b11fce47dc3bd81ff030216143c78fef0a22378c0358fa5061a3fe2087c0a31b0204c406cc0232995028e1028075032a34cc7fa858500ea08140ca8ff50dc614447f7818f1d1e34cc098810100464f2c7f68837007e3c6477640438ef236c2015c0431fee00ac7ba820d009f18047f9402b80863fdc13180e101ba037c2d5811b1c5e3f9c0878e8f00561ebc05182e505d2013c7f08f3b03da08fc16d81bf024e49ea051c02b0efe037406f80e10b5638bc08a8d81007203641068ff301ee10a465e80a31fda3fc426c8e6e8057043c74780dd01be03842d58e2f022a3604021802b0ee636fc0c281931dc63fd42c285731fdd043e06c80431fee1afc79d81ed04c6043c11a80dd01be03842d58e2f011204546c0803902363f9c1068ff300863fdc283802b1b6240843b8830d06121df47fc8fe11a760f8416d869505ca32f47f8410f81ba037c07085ab1c5e022408a8d810072046c7f3820d1fe6010c7fb8507005603dc7d78db120420bb43b8830d06121df47fc8fe1197a028c2b38ff081b316ec09681631e76036471781bd037e3dd474781150236043c02d82b4821f098c2dd812d02c63cec06c8e2f037e3a3c09a920c81b3010c13187150b76058c2ec85d71e7604b40dc80d9021e3dd40dd8e8f026a0154a778169071a0dbc3ae8371099a090a0b1c263025a06e47cf412d841a3fcc0218ff70056058c717821b1eea04546c085fd0ae63fd47f782710b0a3b8c19a812d052e3cea19ac4450f5d0a5e08d8fe7022a3604131802b1f3e013c0e68fa1030a3a3a138c0430ae63fbc7fb820d1fe617f47fa81ef0b0a3b8a10dc20d1fe6010c0c5c6011fed058e1068ff300863fdc08784d6822f10e47f8404f84c61c4c387871501be0b941748116808708347f980431fda058c0278d8128fa1dbc3f88dd31fde15f42238ff4809f08347f98115009e3dd47f7857d0669058e0b181151eea013c7f7857d0b223fd40c58ee2809f010c7f6810d009e38ba0b1c0431fda08347f98d8102c617c47f741638afa16440c64043841a3fcc02185090a0a0ef47fc4117a0ea3f82021c263041a3fcc06e82971fea15f42c08fef1dc6058c0218d8104e2456c7ba90bf24b63cec7cf83e311c6086c2f78fba8087058c7f7802b01ee045c08a8fe71eea079c815830d0085058e1318163022a10ec7ba416384c6037406f8d810dc60614747813500ba058c0b3821b06de0db4205429784c6168c14b8d810a5606540c681931eea0ed490b8e8e8a573604223c4470aee3dd2223c2630056038406e80df0b5638bc6df876f228e111c771925b1e763e7c1f188e30436))) (q (ReplayFast.packedGroup 6 0x76410082270f2e06ea08bcff5012e001c747802904e2360407c81431fde12746df81171e7606fc3e58163002608247f6411784e236040148ff502863fbc24e8dbf0eea1fac3b787f10956045c7fb80071d1e174c12e90931fda15b478993090b6d097625581171fee174c0a181f70a42004c0dc9087293e42e20a1c4ab04e2045c7fb81f7005614846c08ff5012e001c12e8f3b0ba60a5c00981b9210e06cc0da813f0ed6050a14bc0971aca30546a0425d81f2001c74781bf0f9609747f6427184e23fbc13acff5000e3a3c014802b214e014ca9a8fec84e33fd494f867905a5098e01584ef1dc90906080810703db360409bc2b11fcd045e7f8810f9fea03fc2fe8ff281ff00ac7d340dba3ba01ea06cc0f92385004e06d8fe7022e3604087801300be001c74780d9024a3b8c0148641026e3e8417282e90b0d036e1528013822e004c6c080291bd9004e0d08d81000e3a3c06c81251dc6049c79d81f90026043c7f980ff00820264014802b1ef61c0c03c876f0ee21fc43be8d391fe207b428f80db1fdd03660038e8f008200a47f9810f04823fd41318271022e360405180d90a760a12138c49904ba3fba131c2411fea3fcc07f80071d1e01040148ff109ba02843bf879702ae16940878029000e3a3c0208ff31fea3fc426e82631b02014c2fe8ff71ec23fbc21b91ef08e619e42ee92fa84c7129405142419fe603fc0038e8f008200a408b8d8104823fc48008d38848301440874117822e043e7f980291fda39fc6c0810f0926127c7f782971fe9043e7f98fed005239fc6c080071d1e043c7fa8241052e3fba120cdb304821dfa087cdb30efe1e5c07f856d1cba004c08740d99fe603fc0038e8f008200a41318ff501b23fb424f856d1b66043c3bf801304e903661318ff51fe6036421b86770bfa47bc7fb40d99fe6098c7fa80d90bfa3fda06cc6e71fea3fbc28280071d1e010424c80d909ba53747f842638dce3fcc0038e8f008200ac13182971fde09c40b98fec84e31414138429781fe001c74780410afa3fdc0e687a10efa36cc0508fed09b2014c8d8427189c2124c06c42639fe6001c74780410052360473f8fed04c6028c26e80511fe1098e7f980291b0239fc7f680ff201209742be8ff11fee34e410ec77f22a207360038e8f005216140e641ed8056097480486f90d8106866c08faf00522ba47f3405184ba01447f984eb0435014602881171b01014607f82631fde14140038e8f008210e4014915b00f6450c3b787710ef21fc43be880d0902004c1388ee30b023fdc3008f7500a23cec0f681bf1cda02847d081a10b76136417283d5280a516c2388f3f0439014621c8fef04c603fc01480071d1e010403d8779101a14143b787f10902004c1388ee30af610d4015805084e300a48ad90bf0a0a025c0158b4924b6210c7ba8f3b1fee0e8c177859b063213647fc91e11fcd098e296802b02e6402212ec4f1253e00ac77284711fe619c4625866f0d0d058e0038e8f037e049c3b7877123f21df40d180071d1e06fc01581ed1fee148438e868b02c5090e2ee9368847f079c0038e8f024a019c0e08041011e00a40158d2f0f42454485f877d22461ee476e815509b2137c7f6805308e632842168ff705721d9211acd2f1dc5089600386dd1d1d086e28b802b0a9506ee0038e8f0376049c0148ff5043639746c082251fd9089e01588c5044e0c647f34227800e3a3c09381e50f5e068c2dd802b118a0c9c7fc831f044e3fbc21f90d12592189475a422783ca022c03585130195089621c80531ca1086e0038e8f0c063fcc0ec81010bfe1f2c7fb8fed0b22424c7f785bb093a25ca0ecc1e5000e3a3c0938ee303b236040808b310f961ebc7f681a3041316ec84941d9800e3b8c7478127005247c47f68e5d1d761e4a0e6d4a71dc506f626c84dd08e6016471741a7807e56a20c9c1bd05a90636339924e82c73f840858fe6826f3fcc6c084a506a64022096cff9061a3f9a051cdbf01f2395a02ec6e70df21bcc7f38ff9061a452a003c0290056001c7f6805d216236040518f75025a3fcca3e876f0fe2451c6e98fef0b0a3b8c92d8f3b039a0b0a096c12d00ba028c7ba80071fda00ac8588d81007e04dc7f781630ede1fc477694a50a0211547f841638052058a09bc5190a8e1542096c0a31eea00ac85880071fda063441b8ff321aa3b92051c02b216204b40038fed026e064c0c6883701463fcc33a8f231d69064e0148137032601fc348896a8327059409bc02b216236040038fed005206e409b8ff303be39fc7174137aa6e360408081df000e3fb4a9b8d81007e06e4014802b1c5e04d4050877f0ee636fc41b85dd1dc904d601584d909be260c44988c51fe104b62dc805c8147001c7f6802b031a20dc84c8ff280bb4a741698ff4800f001c02e8471005216e433d854911023fca02ec13700ba4c02003c137026a3fbc014802b1fea04b46c0849d034e082485f80a31fe6141430181051eea001c3fd87791b7e17f47178ff703b255040fb807f0445001e26c8137026a3fbc02e8029005652942408ff1085a001c94a878b154a01ec71786230ee2064c3be8f3b0142496c0dc82271dc5028e01484f909d638bc0518ff0834f04d47f78029005651d421c8ff1014638bc3348f750bfe3fdc3018ca11fe504b602e812c826f04d409b813111a6) (q (ReplayFast.packedGroup 6 0x4672051c0a31fe902fe06380071d1e00447f6804900a23fc401480bf1dc603146c080d30b0a3fbc41b80da81a736047f680071d1e00a4067cff50ada128c4ee40c5817e3b8c09b802b06120c347f08ff9012a1f1205fc0cf060e01447f880111fda10c40038e8f0092002c28681e9011e00a40928d2f1eba1e843ff80bf1b0208fc71780d31fce027c06240d3809a08a40288ff105463ebc1168fe105ee37e416e84d90d0a12e2062c02b061a0ab47fc40bfa17e1dd4112409f8df21bcc0964011800e3a3c0088ee31a5e42fc3ba809f0dba360204fc0111dc6027c0288ff1005608fc71784f919da15242a5834b0a3a04b204fc00b00223b8c0038e8f024a01447f8850d03d2023c014912f00c604040f6401180a23fc4005850d03d2023c0038e8f005247c46c0803b0202004479d81f901463fd404f85bb036e46a4049802b060e03d428e8ff90622194a051c5ff0015027e2c28fef23e236040088f3b03f2024c08080071d1e00ec0288ff1001614340f4808f005200ac36e91a90ede0c1c3fe80f51bb2147426c8ff90a920c3437c8fe6802336040038e8f00a23fc45b5800b80a23fc40038e8f1fee028c7fa800b0a16143c7f78ff9013e00446c0803b2b521dbc8a38591046900467fb80a300a23fc4005850b1fde140c7f991f11fda16440038e8f1fea15b40288ff100523b8c0928010813f3fd4015846d1b02569c70f4011817e137c0b6400b81463fd47fb80511fe2001c747802b0406031428d86cf1fc200447f680490ada10c40058d8100ca128c08081a70ede1dc43b987fd0f7e119c26f8e2f0122166c7fc823b202607940f385bb1e7606ec771400b800e3a3c0518ff500223fb42b68ff700a23fc4014802b00163fe43cf859b1c5e024c26f816d024e3cea005c0071d1e00447f680491fee080c01580c50a361b3c7f0820500a23fc4188800b0a82024c0488f3b03c221fc717882909be459a005c0511fe23f843448fed00563f9c1558faf25621f6c401800b09b2152a008cff7018a00446c082030056146c3678fe100a20aac1588faf1fce027c7fc86f3064e1d5c3708f7f0f55027e083822d00a23fc40038e8f00561a241eb8eb90dce484471740119fee080c01580c50a361b3c7f080a31fea01447f8808f000e3a3c0148101002212742368fef1ff2164418890411dc5004608080071d1e00ec7fb82030056031428d86cf1fc2028c7fa95a90ee21df40088e2f0382027c0858f7b054a3f9a008c77122461dbc8be80071d1e00ec101802b0a361b3c7f080511fe200a40488ced167a166c141854105ca06e47fc8835060e3f9c99182c72562004492c40c58146113c7fa40a39fee15f405180c501a602fc80440c59fee01447f8857d1fde142c035808f000e3a3c015851b0a96154426c80c50df21bcc7f38ff9020e0c348ce877d1dba13ec71740a381463fda069c0071d1e070400940c583ce123a051c57d1fde01447f880071d1e1604a5280d31dc501460288e2f01463dd40038e8f038203fc009405189ea014205cc6952119014610d8ff301463dd40288fed0172001c74780c50afa16047f78ee30a0a124c77680d3a18234ba062c0a31eea086c0c58ff28147028c71780c50a2e13bc90e40c59fe601447f6802901a61dbca3e80c51b01034e0288fed01721fc48a38dd31fde15f40e68ff6818b028c05fc39d1c5d028e05c80071d1e028c05f8013037206fc19c8f3a817f145c2a391fe8147026404480b9000e3a3c014802b1b0203e405181bf1e7602fc28f843f0afa161400c8ff71dc60c1c09281ef225e145470f8ff8817f36040288fed0172001c74780291fde20dc4d5876f0fe2451c77680d30a2221c424740a39b0203e40038e8f00a23fb40248029002602fc41b8135014502fe00980071d1e01447f6804901721d8c2be84d91fee0874050405181724a540288e2e817302e40878ff68173045c71784f50a42001c74780b91e76049c08b8e2f1fea00a401581431fda04f405f80bd27ba06e40108d811cba1f2c2678793018a16ec7f1413d800e3a3c0a18fed0092148405c8f3b024e022c08b8e2f1fea00a401582e5027a00840268057099e24ac6c08faf0b761a1403284a312e63dd41d1830705963f8411682c50faa1dcc3b0947d085e3fcc1318fee827b050c7f681171c5e00ac05d81b9027a001c7478ff501723cec09380291cba1e5c3018ff3044e08040ec4143822e4a5471740b9822e38bc7fa80970056050c7f981631fee14842e981fd01ea3a041838fed093e08240dc847f003a02ec05c84d905ca166c18c8ff91fce1424224420982863fcc7fa81171c5e058c7fb85210ba63a047f6849f000e3a3c2b6804903fa00ac04b80f50052082477181251cba1e4c3ce917d0fe21fbc79e8fef0b3e553c26c8467002a090c77781cf042d090e342830707aa0b5c1648fe08413058c7fb85d30a42025c01581bb827206dc5598dc682c7050c7f985fd1fe9050e2e6802b022e38bc0a18ff71fea52740e785ff1ee9050e27780970ba607f417783a5006200843159103017a24f40ae9184822f3fd40038e8f005200ac08b8f750382043c0098ff70a2e050c79d85d303fa424c4628fed0ada058c771812502da13646b2872d1cd1058e2e98517048606dc26982d71aca0cf42a74143822e3dd40878ff7000e3a3c0e080131fea) (ReplayFast.packedGroup 6 0x224422c848a82b3176c578407396be1b145f880730c1217d20a1c5dd082504f61e2828b1489029e0538264827737bc2108c46826f3a9c3a18ebc826b11c45d6412d931e2a9c0a78aea824f257451c411782ba1712069cb5b152220e45d9408581a62ac2035c02300bb02144cb805d134e26a40938999022e269429c941b00d5049e4cd8997022e26944d4861b0bca17644ce4117822e1a044d3408580ba02144d3405d824e017208bc677022d049e2d3840f07ee26a208bd309134102164cb80850e4a156c4cd410f8d12256a085c16b144903fe0118b3481fb0bf458840f98c42190a06dc9f729ae25e2069c9051771033e7108b84818f05340a58b0a818b175484340bf84c20992053c61f046209641359529099a00d2051cc090e7d027e0c0813b0cc9021634089a480f7101c31386fa80bb01744ca406b8cf2268202ec99b1df201744cc806b132d01764cd807b00b901ae705806b12c901ee03d8997133617644ce855727de19ec4cf407b9df226944cd8997257a01ec6b6405da356017203dc99700d617744cc406b88ae3b1c2ed899c80bb1cfc4d3405180660084137404f869617d2015c1f529d900a6415867f0b71004660a926080171c6c1c840078026360400880511fe2023c0038e8f005200ac0058fed009e3fdc286805d094612847fa8ff30b0a14647718551024a07bc04f86f9225e040c7f3405d809e3fdc0038e8f0026360401d8011005201743d381cc80bb002c7f680071d1e00a47fa856d13b9013e0058fed0026360400880071d1e00a42be80ce8017001c74780131b0200ec0088029009e3fcc082805d009e3fcc0098d811fea12940058011086e01447f88029037a276a005c0131b02013c7f9810500a200440ba8ff9086e001c747803b00163dd4014802b09b201ac7fa84a500f61de44068ddd1fce17f47fb81f70a4a47bc3818ed5041901ae0098d811fe604140038e8f00760044014805d8afa3fdc91981cc809f00440158ee5005600440278e2f0a3213647338551002605a2027c4f91dc9004e027800b1eea001c747802b073a38bc00981bf109e3cea027c011009e151c8b8404f8022013c84e80530319013e0058f75009e01748558ee280bb3fd47f6800b1eea0aac7d7805d010a38ba02ec0071d1e049403380511fe210c4024800b1eea023c03587670ebe1f8c3d0805c80d701447f8843109be001c747856d0092028c235812500163dd4014824902b21e4c035879a8147001c747800b1eea1fb43f4806b8fc6451c02ecc9d1fee01748af404f800e3a3c7fa8fed0ada01447f88029073a38bc26f85dd13d900467f78011009e01ac0c8827480d7013c6c0806b106e13dc0058f750022013c6c0806b106e077471781b90a921be41bb81a080d7001c747803b00a23fc47f780292a21013e008800b1eea06e400981dd1c5d00460058f75002207cc015821e8023013c00880071d1e3b8c09280511fe23fbc219850b00d6002c7ba808f01461e843ff877d1bb212e42dd8685017e3fdc2de8f3b018a06e40e78e2f0082028407e80a70ebe3f9c1728229057650b47f040c580163dd40f881b3003a42a205fcfef00a23fc4219850b1dc6004405f848901461e843ff84b90d0a191406285290eae494a062cfef00a23fc4219850b1dc6004405f848901461e843ff84b90c2a376402780071d1e0494035808f1ff220d432482ab1f5e011c3af822f018a16fc79d40c580d601447f8808f000e3a3c0928433008e1d7c114850b0ffe12e434283e526c9028e0288ff11fde3b8c00884330a16013c0038e8f024a01ac0058f75011e00a401588712a26210c92d81e307363fdc79d82ab1f5e011c05184b910021d84114822d1fc24abc38e906107ca4ab421385f3036a077418240a38056024c2cd80510d0a028a05fc0071d1e04940288ff10866142c014802b0fe61fdc3ff90bf0972544c421925b0d0a0e6c7fb8f3b0126166c051c8350b2a41841f2875501d5013e7718fef00a23fc40038e8f0052360401d804f017e5292027c04f000e3a3c6c0803b00223b8c09280511fe23fbc219850b00d6002c7ba808f0052402418d8ff901463fdc0f788431eba1e843d482290ffe1fec25c84890d0a20d4359912f020603e47f38e2f05ee50b2051c02b09ee3282027c0071d1e360477180511fe23fbc2858029018a3fb2008c0071d1e3b8c0288ff11fde142c01480111fe6013c7f684df1c5e028c6c080c5906e012477680bf8fee1fec85f8779137221c2051c00b1eea02160268084809f3b8c0088ff309b23fbc0058f75014638bc02780f9000e3a3c09280511fe2142c0478029005615246508ff703de027c89740a39dc600447f9800b1eea077459e401189b201447f8800b1eea00ac26e84db1c5e3fb402c834d1cea0c4c0dc8f3b00220414027d07d1b0100460f580071d1e04947f7800b1eea01447f880110f4245443d6898b03460c1c2de8ff703ee16ac2948ff9061a0c447f382f71fc100460f580071d1e00a4438400b8016013c05180111fda002c0288ff1000e3a3c05f8e2f09be3b743bf877d22a203140e68fee817f004405f8fef018e0e7441b40bf814602fc0288ff1001614340f4808f005616140e68ee3217e019c3c6810124d23602063c0bf001607a40288ff10482559c4c540c5817e01447f8800b0a1a07a4047806b0482))))) (q (q (q (ReplayFast.packedGroup 6 0x232a06ecb570b462294422891911e2053c7ad88cd07d622fc9d08839121e1774436405380a6037401181150bb620ba08ac05d2726210206ec02316ae168c045808901ba176c2ec8115041e05340e1411590aa217c99b886281bb037401183eb114222ec41c85db10d1037601180dd1196225c04580892446176c42d40dd812a176c7ad885500ba05e444e409fa426228204ac6810107233c0118f5b114d014e02985db10f5014e02980231155014e9c9892e807f1b145af8de917e22bc40af82cc800b1a042dc8681000a0fac0418681007e19f41f58355082e06e42ee805308e20b4c8268d8f14760a1a01fc3ef07da491c1f5811d043e4a2c33e85450a8e11c45ab82d3209a169c1434005812a00fc1fb868106aa10ac0fa92310df61a8c0b2846f00090256340803f010705942438004807f1a0401f405385560a7c2a382d3073a518a01fd24704322c3c01f835500a654641fc838f0f461bec38e8fa70d39014e1f99247043200fc58781b90cee1a141aa84170a8e0b4c0ee902f1c9a076c0e8915d2032025436786d90d8e197c25e821a807f0d5420b86e70d0200fc9238d2700a60e6c16985b9064a40bc6d583b9000e0ad4887901904664d92029c0532a3200fc9238d270cee19f41aa90c51e1e151c19281f3013e45e415f86e51345014e340803f248e349c02985b90649014e10c86770cfa0d54029809f0bf6177452287a324a6487420f405383fe060404f802f003a34946dd403fa48e045486a82ab073a486408a90a7003e0b84010817322e6020c340867d00a605bc14f835509a200fc62580dd03b22a9c5708afb0e7a116475041d990660a040a58f3081bb2a7451a91db14ad00fe1ce921906aa105c0dc921d007d020e340805308ca03841e187a280a70e74232829f055619dc33e835501ba007c0108053010618bc11480f301e21edc11786f30a4614a4923801d040a07648ca85db295d07661ce805311ea48641aa841703b206e401fc5b9007d08be1aa8007045e0ed465582d3111d08be39a80f308ca125437d909705061682114c0dd010611941f98a7283b3312c0ec40dd88ca429c06e80e1022a1ce2073c05d218e069a072c095012e03940738d2a844f004c59a422594f2084460c421d93be32420cdc19b162907660ec8a78843718ac30f862d006a379c341410382060c2c8658980842f45fc02e420d8fbe18fc47942098bde11f4a4241b1a746176c0d8420184c246420fcce21071107de5a7917f17d507c67108872836f06dc408403fa7ba23d401f946283db00ac21541eba2fe069a0f3c0df2341079623b80590609031e4b380c7149e053c51b41e38b6616a462f41d993ee2d046528e3117c9064e01180a2808b01140c941cd83ea45d20e2c1f5299106fe0df8963042225fa0dfc213041e28b20dec3bb139906ee0a791be836f038407386d70021069e0dd89c1034e168c0c68e3b1379069e0ce8727036e27240d385e10bca26fc6a785610b2e37d423e41a7834e27140db89c9033a19e438641bb8cfe06720dbc1a7138a0674392818d1ba216944de41a78d0206720d0c02307a5067623089c683232d7c0bf418d831a0684142418d831a01aa0a1c27307e2050a0c6c1a713d206340d389e90a6a06444f281a713d209fc4ee844b033906cea45867f02d5069e46c89eb0cf24cb44f141a38bca1d3a0c8c1910cfe01bc4f5819103461c7c2a641a380de27ac0d0884b050906863408191989627a20c6c06f081e27aa0b4c41908360ccc0b4418b80fe01720b6c5a52749029ea9380a6827f3d242aa40e9827e239a071c62d065d028e0518b6e80fb07ec47140698e6a0c0201fc31d01c500f631283ca804b191c1d04015a9360adc83d401382da05ac33f8013004a112c00a840f261629dc0a88c66804b19fc0c585dd004a312c6488c8918ae19cc1df93470a7900962258c4b002b29d49d98c64802705ac0b6818b0cfe009400980150cfa19cc142873b192232241df8c5714ea185463283c7276500560b5867d0ce62e341ba8015007a50f415b8c4b191224741df403d86ea19cc69a8c4b192232241ca83be802b05ac33e8673171a0a141308c4b0c861bb4644860d0652209a009c16b0cfa05ac0b6818b031a187426c8285171a1b6c31e86ed00260a7c14e8daf20a23f34081804b00fa1dc43df8469085e10c482d929f20c5004e0b5861d002a00f415980131f9a2604034839d1c9d00f66be8db91b12260402587c70f7e11a421784311b824a7c6e44015820600547ff8fb3009601f43b887bf08d210bc2189003253e401a00ac30b007a3f4c01f8015292500f601e80e9130106360b584d90cfa190c33982a505520a541558b8d0db6001c6d7903320a200fca49830b002b1dbc3b8913d0f7e09dc00a84688317009433f8673168e549c1f5861f06ea09b412b867d04ca0a146258c9118162b4c4ef9408804b19fc012417586c22952012c17517ba0d840128a5514e9009633e8285004a05d46448c910d4e1bac2ee8686804b00940bac6730e75009633e80ed050a302c0e2861f050a098401286430d0e096a0b6c16b172219fc2078b8e82d705ac601807f165a05b45c383eb17aa0d841c2816b180601fc5968c5d029e27820b6c16b180601fc5968c5d286e27820b5c4170836255c4f0416986be4de4877929121be14540f4904282c7) (ReplayFast.packedGroup 6 0x8c02e818d140a0b4c04194870bba25e2041c67d131101f633e8a1b13ee19dc1df916903190136043807d009a1774242407d8106023403e808700990236046802301290236011805d010e2894073838510e61c044db8401109628a203ec02300ba023403e85dd12f202541c4824504d102562ee8e2080fb021c512807d0216022a046c98f010e28943398b97077d022e42c8052810f022c1df808713ee0e2c04389f7012a289c046819d017e263c653818c8117022c0438095144e27dc04ec1630319025633b83bf011a067404389f7012a02fc1c54095810e19f44c7802300ba27dc50d903f08be2812046c02300ba02348bf87811075023604389f70c3e0234122827f089619f4513837313d1021e04381a70bba25e4047c02300ba4dcc502408d8046085a043c5dd010d022e3398a1a810f28144bc802300ba021c50d93db131e02262ae930c810f008c02e81510f49020e33e8a2681034b5c383933280fb17644fb8a050bb625e40b689e880a719cc1df404d93ee286c51293b9140900ce5a08a49013a2a9a007c0a70ed90006000873f0b620006007800100a6008c42a917b1131003e029808b0112003c019922311b900ce8bd800f80a6000442e90ed105d003616892670b9a249434e40018002176c08e400180a601f42ed800f0002008c045808f0066003489288ba8067022c047912511410036006807d011202349268889279a0bc448f867d1251003e8768844800300cc04083e50116023c041809500660dd439485db000207842ee8bc31159000604f803306ea1ca44a285db001a005c04082d9010e00d402680b30b3e1f641e4800f0002022c6ae8f530f863d5a04fc095006606ac32f40958066176c04a83c90116023c0448f551c9206a40684095801a00cc00b808105b20dd43948087011602244a28697180e00d402a83c907ca3832040c03307920dd41f48089011a075c71a407d8102022c047912511b900ce03e80330792022c04780891c92075c7aa408387923d5203ec07d081902062ed88de8067020c01985e10101020e006807d11ca2254044808d0d020bc44af40818e9a1c7c06140338066020403e81d70112023404f840c810300cc03e93868067003404080b9001a020404182df05c203cc0198dfc81070204006808b01121a5c04a8e171eda02dc7b58681062a3d343748082812b02040068f83012a022c04480ad016e380c06685ff1c29033604580890e86383205bc51709de044c2a540ad81160224056867503ba071c94f8e071c32192c70740ad8a2e47fa04ac08b0112025470980ad03ba3cb2056c08b0bfe3da43a18f56812b020434b800d00fa025429d80ad2512239446d85e525b2237a056c885112a4b642f2888c8103022c0468b4b1e8e02dc04080cd015a3d12066c4ef0a2e0562056cb4b0116023405640c38cf2071a040c08b011a2d2c0068081015a3d1205bc08b011a3d1c5a5808b011a077479286011e8a1bcca8740ad8c020774792407d801a021c045808d00461c9403e9439016e02b49eb926d01723d1c06188fb072e05c47928dfd1696022c04686c52a1e18047a240c38812021c07a839b011602345a58f410b56043408883ad0756208a056c0b7001a01f40618b4b28721c940118087040603342f7943b26c242d40568ac72a59033603e800d016e1d5c06194390bde177457840c3a8721c9404580891f06446c34b86950406536c36785cf015a381c70c858926ee3e3c70740b780fa1c9400680b722361a549eb859529b502de03e81d728721c9405b85d303fa4b042ee88ac816f0224046926d03f6102c04fc3c91c6901f603e81d7001a022c047808d1e86446c18f8ac9011e022c03e87571eca07747958f550e8617fc7b1407d8112023c0468e371a7a030c957400d8bb6027c2ee85db001a033403e8725287250ec45682d107c62d2a03ec0cd016e176c0068089011a03c40648115169638f403e814d09a622b47ea8729155d05360068089011a145c5e18e390c02386a08ac3e505a207845e184d281e3022c044808d244235941688e08819b0034044808f011a38dc1f28d3c816f003405b81d51a79030e1e48e48816f176c00680b701e214840a6808705a23fec3ad8b4a816f021c2698fd505a22d2c0d48948801b176c006809f8046022c046809f249a233490988a4813f022c046809f1195003608a81d7015602c405b82e50186003400080cd010e022c047808d02e6176ca1d8f4305f20bdc0af8f330ce23d2c31881c704a21f043f08337286a4704489415f810e075c08a85db016202ac0b9808b011e02340af89391ede25420afc087016202ac0af8173a4ce0df4202811682bf022c047808d2292248c892893e822b02dc045808f02be176c0b9867b022a495448741158386023c0448115251a24620e1c08b12723bcc48f41738116023c4a791251265057e05b85db02e607440e1815e83a3470448b41c383ae176c0b980ab016202dc043808b011a070c933890b05a21c4c1be950f1f9e3d14330859b1e4a18047a341c3811e47044878883122505ce045808f12be49544a1415f811602340af83dd1199057e045808f011a49542e3924b11a900f601e8230829b1f3c26a40dd9ff60b441fd405380a6037408ec94b249a24ba08ac08b011e495206ec02301ba4934450808f0116495449983f11eb6)) (q (ReplayFast.packedGroup 6 0x9341c187012805076e0ea81d1121218a40b98c710cfa01bc64885e503b6177457e41db82e631c46e18c6483ab03fc0ea8b8f0cfa01bc648872102e631c41af918918c907560ea867d02d60744308860f1912120c1df41d9907201320eacb8f0cfa05ac5698023279a2cd20e8c023166a2f746328737218d06a642b816a82e703fc2ec867d18ae176c0b58c65276a29d208bc06f13fa16cc6258cd3022e1a0466841178e5a3742086c10d022e2a04500820f189633845ab85a30c6201bc0b992bd19bd05ce625868119c1045e08b8023021a05646258ce1150208440b2897504423c5a08bc02312b604345d3897510e5043631880b900dd02ae36288e906320c7c74c9209021a224a04bc37b21410246168809106063f541a4825f0156242c04b817281570b44048830304be3f541a48093022d024604880ab016205cc08bc1ab0352045a0e3c34b17321b320e1c40703222d7c204835101560b046ef41c18e161d4c49e41b79896008c710419d97e6093458a4065906601947138e3e82e34fb40f2416d86621b9c34386f082d307d4557410d89da1bea00cc815125a006411183ff25cd01ee2f6807a820f4de4877851506be106420d929121be041c0f4810c82b70f44002415982b6056433c8c2082b3056c0b48c2902b21cbc0af8c2517fe23242d18dd082d32ffc0af8c250d56057c45e8c2482b305640b48c2102da307c3078bff0c66177430c415982be0564612416da7e619fc61341698cf2169c613415f8d02056e6258c2682b327345ff817914b5055e2fc84c282ab1c1c2b8414d829a309c2738023169e19dc33e83bf2916334a0a6c72d05ca24c40a683c301be0d640aa83f10bea04820a6c14d02ab0fc46708023169e2fac1b08e60829b008c6728b4f07e22fac0fb824d19a6008c5a783610c3e109463286a3117904f649083be8253042c3b44001800205a208ec0011f25045600087b2819700040654111800244d2086c0012085018e0008062821700043af40f58a9211c43438287209503c6971804c81cf106460540dd981a29dc0a590c7098a2f7a06dd43f167d005629d942301361a8c122801481ab4f0404d40d3a9fe0efa068c80508b21b2a067c747019b1a0404640c38cfe2d4a060c67f141102f633f8cee811b02340118b59011e331c22e86c9141d02e62d28e3a811b023405c89fb1632023a05bc67916a902360468c3100462d645ab85a3011e331c22e92ef141d023605b808d011e307422e867910f230b2046c63100d60fdc04680b980d6023c392855a816f023c03587250046156c5a240b3a1da2822056c0d30099029e9dd86ec813f4dcc664408f80d62364638806f261219cc635406b98e6023c67f806b0e7d023e509867f19e6008c5ae806b0e92332a035caf719950196419882505d63ef2020c18f000207a40e080fb0dba18043b8877d1dba448c3b78ded00821e1c032808f05da0cac06a809f14be138c228806b02aa33ec1b1838280d70524035409f82ae056c0948382811f01040e081e908321e1a046ccc10b4e33241e886791986522c57283471115020e75a81192b4d01f628c8582809b01f4011804d1c4228141698ecb0bb2284203ec04d12f228144fb8e0b13d10136026807d0bba176c085404d809a0adc03e8a250106289c33e809e8107013415b807d144a4524a1a80531435013602689d701061b54041808d009a34544eb408d809a275c0418a1b068e01f45128a050046017476f89f70712214c710408380fa2894011805d131e020c04782bd05d60232047c07d144a008c047883b0d1e1854029408f8046017404781ea813f452450d4083931e01f45128083048a027c15e82f2813f0914047c07d00460174046c01703f1020e04185dd00fa020c046808f013e176c26a409f80fa008405e80e10bb6134a047c07d011e289400b82bd0046389441d809f0bb64a8a04fc67d0cb638e2047c01705be0b840798f28811b01f45128083002e0af4011808d1c5238dc41d8ed705c1023603e8a250106005c15e808d1f6e01f4041808d13ee289400b82bd004620ec047852d09c9023e80f867d0cb5023600b82df05c2037ca174083931e01f40118e2102ca033c041808d0ff2030422980e10042134474582e71d39023627a808c8107008c067898f0106023427982f300fa2894011930f1075023601181651c4216e41698eb68107008c0b28e2100fa1fe406080df01c2007c01082dd09a23a5a03ec07d12f2023404781a680fb157c03e8a270106286c011805d011a069c04ec361275a026e29d827f0896206c12a86ea811b01344eb83f1013e25e40418a1b011a27dc03e8a27017e02744c780db048a504c04d82f2813f01344eb83eb136e28a439080831436187c2ed8a11067e281204ec61f04fe112c1b9818c811b01344eb802300ba0fac4db85dd03e1020e02689d7010628a404683f1033902360418a29011a008c02e94fd012b0adc3da408d877e008c02e8083145201344eb8851291624844c78245266a06dc50280af1a4227da041c02300ba02540fc80230c6220ec122804d13ae020c03e808d26f204f44db4083812a25e404189f700fa1d1c318802300ba1a8c13e8f370c4a284434d82b7013a20ec1689375034d027601181f900b90256041855e811b289c99683be810f189406e408380fa0274513407d80fa) (q (ReplayFast.packedGroup 6 0x58c67c40f5848a03d41a58305013202f4652805319e2043e22c8c34814f029c5d9802325222d6a053c02316b645fc5f780f5129a023c087812b014d043e0118b5b22fe2fbc0878cf90257014c67880bd194a3b7c664410f81ea023c4a6862881eb008c5ad80bd194a014c6788af3049a0e0c382863708be3322061c4590025029e2588cf880a7014c05e8ca5014e33e430f8fdf0cfa004c225837319f9029e06180530ce60efc13086a5013b247415b80a680a7008c5ad8af300a62fbc33e8cfd017a32940ea809d19f1014e02983f1011e005c579867d19fa30cc05e80151949014e33e8cfd00d602f40298ca481a71a8c35580d2817b177404740ad88ba004a04fc12b020d023e04f8681011d027e047809f004602b458d8a5d1866231c0af40ad989643ac548408f804602b40478bed16b1023e04f80ad0046023c5e58a5d1636043c863408fa1d6023c05e8a910cf205aa05ec40f011f43ac04780bd28aa2a4205ec06b21d602f2056c0f5015a027c011815b013e43ac439810f8296273a056c0f5015a027c8758b7a81eb02b452880f51fd62a4207ac0ad14a2008c51f809f14ba2a3c000808d01e902b60568c4b1522043c200806b02da2a34353874b0e3e19e4545416d815a027c52e810f080205b469b8a3282db0ffc1fe809f10de01ac1ba92671396421c00e8031097e05ae9968a8a815b043c200806b013e312c1ba80ad02d643ac4708abd07fa0ffc0b68c2f24ce272c843801d006212fc9968c2c82db027c353874b0e024b5c0ac416b813e008c0add0eb163502b604f8023015a0f6c58d40ad813e056c5c983db0159056e1ed8c32827b168c901410f813e30c48758a8e817b033c07a40ad8cfe30aa04fc0ad1896027a056cb570b4604f4340867f002602f4056810e817b2a3c6638dfb19dd02b6056813d017a2d5c009867f0b460fac0ad81791511056e71d90c717cd04f60118a3f16ae168c02e820f00264af43408b58821f28244fd8dfb12dd02f60a5814f14f5027e0118b5b152202f404f8bee817b0fac056c023017a312c056405380260f0402940ffa2d2004a061c67d19f902f65ab80130b46008c06180bd147e083c95e815b16b102f600980bd14f616b407a40bd8046004c10780ff02b605e405e40ff8046004c5ab85a3257a056c2d68cc68187030c5ab80130cf2151c5058667141d030e03580cf018201ac0678023018601ac06780f50cfe20e45d740f58cfe2a22017c62d005e0b6404b81a5272d039e08c90a281bb046417a408b928e3382040c0810d5e1a9468740879a0209ec68140818fa23422037c5e50b82500c0d184ab0e021a8c1ec8ed5021d004e073818d002601bc6358c5f00462cbc0f18ec480df004c043806f01ce43ac602406f810e008c0378b570b46004c33c8b2f0102317a043c01301ce176c537401381ea021c322808b171a441c07a801317221c8c06e8087191618540118b37004e319c2ab85db011d037607a80dd00462cda06ec0f500262e4453b887302960632009c0f50736008c59b801301ea021c64580ff00de1a044838284810f04f407a816d010e05ac07f892110f2091406e85dd073103760118b3701ba06320b6c13d01ea01bc5ab85a3010e05b40b78a770bb6023c63383991d8d05be043816b027a03d40b684c700fe2cdc9da8c6682db01fc59b806f16ae168c2ee85d914ee023c7168c6681ff021c0b580f501fe04f4a458ad4827b05b4037412b8e3e183c013937910e646ec20d841902561aec35c818300c503fe07f802301ea2cdc551806f0d02502c14240ff81ea01bc07f807f027a2cdc0b6c71f0d02314c142413d81fe01bc03f818d02b60a1409e80f5265a2b5209ec1b300dd03fe55b808702d6008ca458b1681eb236403740e78cf201ba045c68100dd021e33f806f989603fc0b9808718160a1448480e714ea022c0378c91027a03d40008b8f09621e045ee4001a65a000207ac173050a03d40b6808b00de32440b58c8915fa28ba045c0f518ae05cc14280e714ea022c5ee917f048a1a1c04e85db1912315c0b9828518e22bf42ac885908962d441df408b82e60a140738a75027a03d45bb808a82db039c2ed8a74827b021c6058173050a2b4c07a816c811732240738a750bb62bf404540f58cda039e0ba8bdd01ce03d42008b8e81cf2f7409e8ad302e60a1464880e70d461a9c4f3821c81cf2f7409e8ad3010e302c0738c8901123192073c173010e302c0b7816b192204f4142890315ce447c073874f0e96106c199850d0e02081c1cf8249070505be07a83810c62089a09ec087181605cc1ed828481eb0d7c52a408780fe2cd40438a7518ca054407a90c717b903d603f8b3507d621cc5c740878bba021c0b78c88810f06a40b580f517ba01fc59a890907d62e3c04393cd15a5021e1ef8245010e04f20d4c173050a01fc59a81d1035232220e8c5dd02df176c62b80f517ba05cc1428c71284e0fc464840f582e60a1403f8b3501ea2b4c0b781d1191207563c8805283a301fc59a80f502de05cc14281a981da2e3c06a89ba82df06a456940f580fe2cd40b9828522fe03d41228c890bba4cd462b86870132026c14384e881eb0f540b982850bba07440b783c501e907463398d1518020efa0b9c1d103aa0fac60585af02e631c40ea8023166a07440ed8ad30802324433e816b03cb) (ReplayFast.packedGroup 6 0x4d841ae83750d0207440a580cd279e0b2c1c2404f807e101c39786c508023c8456482030a4217241a18414807f01ec01f840701563d2402781d300f500fe03d80ab1e9201b41f88073007d02ae39781c100d901ee396807b00da1a04006407b80f619f420086810296077c79c82452322066c05582fe80f719f42ef86810296077c79c824500f61bd418280af032101ee2ef867d0d02052c0ef8f39048a0d2c03d41df8d0207420ebcf8d0e863e8a0c8c0231bce06420cdc3510e5e37340bf4121804604820afc97110ae06fa09fcd7909210486a69847681d735e477040ab8ac203aa036c6810156057c0e881210156057c0e8813f02be07442e580ab02be0744276806c8157057c0e880770e5a02aa0afc15f0046077c0fc826304ba0d9c34282d70cee0b7430a867d02961cb40eb80130bde066c8b482748337008c13185dd03ee066c87d41df85a619f40a5885703bd0b4e0af867d02960944056802304a204b425a857482bf004c33e814b00ee19dc16e8615118618d412a821d0f2a057a0f1c36106be087a0efc1e3043d075e3ac86a30d19071e4398218835b09d41268276801b075c9de802305a6075c03b8245001a101420184010e5a00fc0e8867d03be379c0e3416d8a6e004a006c2d303ae05b433e8f2705ba052c3078245001a0b5431b400d9e4e0b7438f874b0d463c6c49e80530e2600320b6c077048a008c16981d703a219f40ef867705ba0bc40cc81ad00a605b4a2e82350d5e2aea178c1d107d20d7473182ef8706086a0b6c16d045d077e0a581df1dbe08920e4c37507d210640cc8211057607220ebc2d105a619f40eb814a85a7004c2ee85d900a601dc153c67d02960a46a30822582b243ac0f841df844a106c13941d7850e22e40e8419f84fa4fc413a41719f56004a03fc83f03a101de1a7867d082e01342dc82d302e206e42ee828708e201dc0ee81df03ae0e747af4077869e40dc03f80050026105c17292191caa0a9c1488db71ffa01dc3a8417180fe013400283c505a616e4009834f0cfa0b040b282ef1d5e11c427e8171086e13dc90c82a7033d0bbe03f82c10026052c22e825b020f21cc12a40278cfa2e4c0a540258e42009c083835f004a1d2a176d32d05d719cc16e42e9837601320bccc4b02f1022e625808a826b312c09a414b9896052a097cc4b025d033662580cc81a7312c069419d989606720a6cc4b0299075662581d48067312c01942e398961b0a078cc4b01e103f662580fc809b312c0264225989608920cdcc4b033502166258084825b312c096413b989604ea170cc4b05f90b7e625835685bb312c1df42db98961f9216bcc4b26b10b5662586b6859b312c51142cb98961cf2164cc4b0e610b1e6259516858b312c343424b9896092a143cc4b050d0b0e6258dee8583312c71042bf9896184a15ecc4b07510aee6258a308573312ca2742ad989622a2152cc4b12610a5e62589588517312c4b0428598962f32140cc4b188d09f66258c9a84f7312c5ce427798962b8213acc4b168109ce6258c1884e3312c65d426f989629e2135cc4b153d09a66258b2484c7312c58a425d98962c4212dcc4b169d09666258b7e84ab312c5d5425198962baa124cc4b1605090e6258ac08483312c582423f9896312211dcc4b1a3d08d66258cbe8467312c5fd423198962f1a117cc4b19d108a66258be4844f312c55a422398962fda10fcc4b16e908766258bea8437312c5b8421998962ac210bcc4b178908466258a64840f312c52b41fd98962a820fccc4b154d07de6258a4883e7312c52941f198962a120f5cc4b19c9076662581d883c7312c1af844d0295076e96a808c83a3312c011895b19c24fc402640b398962dc405980a283670f949c340878bde014a040c081010d06a61ba8716834b1c5c7fd8231255208c4168900a831b4adc25f40b98172004a0c1c457002505e65e28bc1284e2e720bac095067905cea03935e827f1cb46f4813f07e210520b7d3e90025052e0a58a1a82db179455f416b8eb608c20adceeb00c5052e669802327e22d8a09ac02316c504be5b8814f0f32480a095d04f209216f47a840f5861e004a067c915018e4f344be40cd92b62d8c9ac9148817b34a41688ab30b360c5a05bc375001d029e2f2808d8bb6014a035c5e500c71764029c0530cfe014c05b806300d6004c29f80b700c602340538c30811b02dc0318c2b00a6023433c8c2c811b1b9c04640b7816e13640298b570b46004c29b80a70a9202f43188459026902f602980b7002602f422b867f198102f60538053016e13641e8867f08e202dc26c80130a9214dc82540b7817a02da060c741002502de0298b570b46004c6498e3b0cfe327a046c05328360232035c6811861018e011806300d603d45a9406b8046018c02980b700c6014c3408b59019e4cb403540b38d4e256a031c0cd00a6029c0318cc70cf2004c3338cc280c74fc4031408f8b66004a031c0530182018c5c9898680c7023c17280630bba27ba031c98709b2018c0598a0c80c7018c0958052816702cc4f7412b80d6033c06040b393f64ee40594063811e018c4d8884700a61a042588781034d018e1af90ed13f646ec86f8419083643bc18585e90bfe04bc03140cd80a60334059c0b301eb19fc02940a78d02014e62580a7002603d40298cf119fa02f465284591172)))) (q (q (ReplayFast.packedGroup 6 0x27696a804c81370244046801504a207941174093811a177401180150436179404980a304ea22dc011944a812719f40a5802304b602342ab85dd04ea008c12d91ab27c902167f4928b01ca005a00ac08d0122005c0bc84ab002a1c4c39687152a75011e104814d096900561f88091002e02cc16c82b7080a3ed40bc84ab012604440118401007e0214351895302ba1a4c2ee80f702d6005405585e70136092414b828103d6028c1388873252210640238149048e0cac256409b80460274139809b0aca4e2c5b940ab802a030c04e80ab04d1030e0f5827104121f5a04ed409018607e2042c2dd007e008c92b8699029618340d181a1124202149ab809d03f1068e121948b04d1005610c8015042d02ce0bc84ab0122024c08882dd0046100400b803f0a621a7c1f883e9029618340cc85dd0166170c9ab81a104b105e62ee81788343052c16e81a312420684042935503f1068e10b80a3059a4a420d0cd830c0242020bcc091012617042f0872d07e21d64351803f034205e418682808343092415e86ea82f300fc0a6940904e205b40c184e282d70b7401f8023029602cc9ab8219010a085c83d8258822302440118017007e19cc6c985dd0221024e2ab80928223052c25582c5050e06b431c40c381aa09da00ac259002a09ea055c0d504e5027616e8723007e008c0518331055a052c460887912421704210940906d60da4218804b0a1e085410586ad0221024e0a682508123177404983f1012200fc04e808d029602ac13e828704123b1a055c4b301560a040ac845f103502ae25980ab0622092c0f5841b0bfe3b1a055c0c310350246049809103a1024e04681a1012602ac9338713127a1a8c0d140ab801a02740a581d10c2217740558093034209c4259816b042e0dd49fd83e882d709c4259809d02961844390816b0e0e2182055c5dd0342024c05581d10d4e02740a587d30bca1b9c1f483750e9a1c840bc40ab815606820b5c7090aae07aa049c1d30332024c0d09255155612ac0b581d083a706640d085dd0bca43c413e41ab804601ca0d0c22f01f3008c03993f100990276339808d013a19f45bb81d10bba0b7415f88a3220e08d2058c673057d02761f884010342098433e808d013a08042ee802300e62ddc0e8830f060a02c418b864301f2221c0e981ab06290c5e33e808d013a09845bb802303a201cc187872d05fe177418b843d08720f9c18ac54906290c5e33e808d04c22ddc01181d100e60c3c18280b1251d0c3e2ee83290ce60b74187827b06be21942ab827c862b0b1417cc2f920b90276175867d0bc22ddc0e8809d09662164188d2cd03d502765bb81d10cfa177413886a501390c3e45186a508320a0204ec5dd0cfa09c43398261013a0b72186d42104e50c262d49202860f0f14183407f90e60e141c48307042e08c43808245109601fa183c1e307090c0e43981f28603414416b905a82c7058c23142fd9a7e0b5c75142fb843605440fe425d878a097217cd0670b7a3d5a0d6c4e3035904ee194834b068e04ea17bc7350351004e253801285eb12a400942f38926004a178c49900250b5e24b801285ab126c00942d38942004a153c53f00250a4625280128413169400941df8b76177a0e9c5bb09a906d62dd81b4838716ec88140538bae014a0d8c4cb00a506be0d7805283371584029417583f606c20abc89b099103ee3968156808b03ec0224169884e05a2002c0230009045e08b8cd482c718c422d4143aa4e050a066c04d235648da039c0730bb2096c8d580cc826b09e416e40cd80a6096c2ab80cd058215c2066c5dd00e709d412d816f00a6176c03940b385ba052c163887880df02cc051800d043602cc051807704d2098c03780530bb643ac0fb406fa8061bfc03740b3826a052c37380cd03a202cc35440cd826a03340a5801302c6176413a4135826a09d412d817500e701cc0fb41758bb619f40ba406f80de064638f82dc82eb028c066c21b019a014a09ac67d0436028c0668062821f14ec13a40cd819a096c2ab810f0bba05bc13a410f84c617945b281f6819b50940e880ab85a2034c0d1407b870243ac15d40739c16004a036c87304f501a62258479002500fe340803e809f02b443c403f807e1774027867d0296008c33b82dd00d209d4a45827680d319f40a5867701fe0b72027c67705ba00fc33e85dd0296013c07f827c809f013c01f85db0bba19f40a5802300da1cbc33b82dd1a4208a413a806902ea3c82034c023007e013c33e8de7038601b2027c00d007e177433b82dd0046100433e814b009e348412d8255279a0942027c07b04e900fe03485d9009e01cc055803f002502ae340867d026901ce011868104e900fe011804f00d2176401f810f0d0200ca027c67d007e013c03485d90d02052c03980ff00f709dc9e6827a80e719dc34082dc80d31a0433e80130296014c148804f07e201b2028c165044225c448a8e82809f004c027867d0e5e19dc5af840900d201cc2488563088611040d48d591e9e014c02883a7214a01ea028c0690cee1cbc204804f007e19f40398b5f0922110c2b181a91ab23d3c220802300a2101c326909b0afa1d6437a83a70766177c47782b480e701a4039805300261a0403dc3f7054d01ce3978401041101a633b929f00e617bc1b28de300d101ce2558b5f009e00fc33e872f0046) (q (ReplayFast.packedGroup 6 0x187c3398fdf017e01c484d819b010e4374a2d939128220dfa045c03f05910226011840100e6052c5c58245107e0ca409d808910e6503413d4089a81a0702038c1b111f901be16a90911d45015e17c812b05a6244202ace111ade0bc46b5403d85f2244416a8035a0b23d4c2de90528063152426c86f7023e03cc1ad82e504cd00be0178da305aa411a017c2f305a6369200cc2fd1d41003e16f93808017008c0078091001601dc16f83eb00fd003e005800f296e074435381b2801f002ca5b807300160fac00580770476074404881fd033e0a9c37592d7011500360cc805280170034004c09100de002c1ba926700121634007813300b600c2007c06f00123f542c682a100de00247ea800b07fa1634151837501ca003c078811b079e0a3ca41400f80de00242c6800b06ea499c048813904be00c2004c06f00160b440488099001e00bc87b8009016a02a4594832903910026048806f001600bc007837524ce0b441fe80e50062050409c818d0012520c01a80af007a0064078403d85320a4c41f40359ca60c4c078403186ea499c16883fd07fe039447b803d001203140c6402f86ea499c16883fd01ca04cc1c98055006a23dc01780090e660692007c06f00160dd493382d107fa0394048800f003a00c40d7805701760384038405780de0394005800f06ea499c0a083ad05a202bc55980bd09821a742939280801f0b44048800f005e0d04595400f81220dd416883af034a23dc05482af1651002e0378091001e002c16e815706de0224112400f816e2b74048800f00de0b44072814b01c620fc594824500ae0d04395815702d5038e05b8ae3012201bc1688023084601cc389869b0d46038c3a5812f045d02de048806f05a216347ea8169155e290c0ff82a30542434c078406f80de0744011800f0296024403980b7045e068c05691be816f01cc048884b0e02025e160838480df024413590eb0501003e007802300dd003e048800f03a2025c05b81fc812f19f400781d1012e03f40a1839b02a24b5c98693b3028e53943828701048a012c225884b16a208fc14582dd057e2164327832d086204a20a1c09104d608ec98693b31cc609142258b5105b903f600781d1045e02de73182ea812f003c0e883810cfa022407e400f870219f40a180b7011201cc0b98143001e1c3c04b417381fa0742097c15103a503f60f5822f19660952044c09100e6038c0a88873070a085c12c819f01120742071c1a104d5009e00b81ab004e038c0d6887281c70e0407e81f304aa038c13d80630aae0ae42b840e3843202c6088952e80d30e1c122806904fd009e05881ab0702038c165802705bd038e1f580e3048643b402640e3816206ac071867d025d038e1358281058605ca058c1ab07020644058814d009a0b0418440b183560e0416080b103560e240c8817906ea1cd40d58381048a0934071814b2a4e187c13f82cf11e6112c1db8059237e0b8c00140b183221b9c0d5838103a20b0498b814b01620e24a0c8654834307f40f98001042105e60db81ab02f2071c0a688730572480a0bcc1b7035606440bc81a103a20e24122824d029609fc225935d03e2076412a41a1836e06820bcc1ab036e05e40e9c873046105e60c881b703560e24373824d0296018c33982c502f1070613e815104dd06ce15386ea835b0e0416041a385f608ba0d0c1ab0342067e380819e83430e140d5419f86be212c118419183560b2c1288309009905e6a0d82dc82bb2e2c0a54149854e092203fc06f068e01fa097d31702950446107804c821f412c6d482d720a903de153860a819b215c0a540b3816607aa055d07f26f20adc069409d8382025a04dc20702a2087204bc61f034a2ed41324085811a177404b809d0136008c0558085025e0132042c08d012e021404e40ab813a025c0468085045d026e01f804d013605640f58213292d027601185dd033e0132042c74d03221d3437f8084812f023404e85e5012d027604685dd009a026c87681588137013401f802325aa09a408780cc812f02341178023013a086a042d08f0b821d3c35194f503a100961048dda802f02ac04980170c3e025c042808d013603dc01282590e420cfa012c08d013603dc04b80850aae044410b80250325044604981490ce6057207bc097002a052411f823b06621774a068234812f19f40494085802a0dd407b8149012602441f581111a6e08ec20d82050e6a0214388861f174502161ba80f7012200540428093184609b4339825705ba190c731946503a2025c1e64111847e0bb414040f78332023404d80150126005c1f59125095606cc29840178122005a049c0910046023400a80170292052c04d80f70222024c31b41118e0a04440bc40f78136008c2ee814b01ee0b1a0bcc21b049a0bba0b5c92105b9043e08780a281270934049415da8160b72038c0711a55052604881490bba05b413b414981220054120808d1bb6024425a40f781220e04046855701ee09dc09693e28223183437e833e81ef09341c480c3829e0132059c2e903061774138409b8136030c16e409b813607ac00a822f0e3e02ca04dc02304b619f404d814a8187024400b8625002a08bc04685e50122005c06184ab0d321a8c3a740c3802a0234a0b822e8167023400a822f0bca4baa055c3eb011a0054055822f28020952055c093011a) (ReplayFast.packedGroup 6 0x8c0b2807f1d4e0a9c023807d034e2f8c5fc820f00d6181a03ec07d00ff0014340800b004e007c01187e712f64cb41d8407b85e63a8a03bc0770012007c73d4077800a01dc2a484f725d201ec781842a80f739f42a4801f09da018c21581b50512003a013c023003e00fc01383b1007e009c1f8807b17d201f6863802a80f70014015807b16ae168c0a8815500564b5c03d4047800a2d5c2d18023008d01ee002804d007e007c5ab85a30046009c023ca9515060ec402b4027854e00143928b570b46373a00fc07d004e007c1028046804f001400f8205004e01ec5ab85a30bba32648f1860a80fb007c102807b0bba00145ab85a31102182a013c0050056053c0134057815a15d2023c00516ae168c07b4037a3c647b200fc42b068e10ac1588005003e01ec2ee8549161e19e4215831900462d5c968867f08e202140b38133011a030403e929f00ad007e002807b0bba1524587842b063206e45ab801f003600dc33f8471010a01fc92e808b297e011c03e82d325ba18046b3408b88e2152420b888102c636d47cd8a411e1501fe00285dd0cfe11c4215829b00f61524587867906322d5c1f583f5018201f42a988d7253e1614a4186a100fe015c0464085800a15245ab808525c602262c280c0810b15244408163209501fe0028729011a070c0a0837880fb15f414180c080f7001403bc54716ad01c60688b3a809b19fc002402b800a008c01582a70cfe1a045b08b4d015a00145ab85a3004615d4763808d076100d669f82d51d4500ae002802316ae168c01585850cfe1a041e8804d006a01dc0b280711cfa01f409b4071800a008c5ab818b0056161433f868107a2013403b8165006a16042d1807100f601f409b8eab1cf21524107806b149501f600280230cf21a04418407b8fea01de2ee90af0a92043a038c00516ae168c459807080e715242ee8e7a80e326d40024035800a2d5c2c085850af60fdc07d926122ae0604469810f006a0c6c215404d800a062c1e8829f000e2d5c15582b1073a168c20b804d1c9640b47e4938f243d013600282b107a21a0408c85490aa2177487f402b800a00ac0c58b570d020f44026842b0562061c02340699f92487c816404d800a08145ab85a30c15011e0028d9f0e862ab2015c00503160f44011816500564b8c15881ec80570014011816516ae00ac1a285471cf501161538604806b21340024033a0a241a4179905a801f003c0954027827a2d5a012c023044205840b28e78802f053c0cb401182b2084c0de400f92220b5c01a400d800a1d0c2d18053122204ac16b800d20a6416472380451ea500366b3800505a60b5c7c8807d03ad002e33c800480131a04002c1ab0022002c002822700e60024103809b002e091499a8099001d00160048073004e0fac1c08005001a0094168803303460b84069937880670034039802707d60e0400286e700fd0096006800900e60fac1c0800503a2067c04b401185ca009c008401780160874004930d040d0046005821d0012081c00880b104510046005821d000a004411982a7004a018a008c00505ca1cb402382a71b9d002e00483810582431a004c00d009a0024048800b03b60872005d2b9001201cc1a3809505fd00260048017002200cc00881d100160014373800903aa0522019c673000a1b9c16e82bf28360b6a008c00b06c2001400481b900e6105c07682a7006601a410488af02a60044302860b048a07a43c3827f08960bd2019c005045e02ac12a4011a2fe002e0028017043a08cc1538025011900260ae8093029609340388226800b01cc00480770066005c002800b04a2004410e400b800a030c0054005800a01cc011825d0066008c004803f043601b6a00808c8017008c019800b04b60134435808c8067008c1608033004601cc0048077004e002c131825b02b607da019c0230582002403980770046002c0fb8033001f04440e5400b801201cc03b8027060e00160048073000a0132004c0090476008c00680a280131d1c03680270012085c00b800b048a008c00780a280db064c03d8222802b02b45b440118cfa0332004c3eb0011003602693f10046003416090c7043a1004083400d8bba008c01f8011014602cc01f801103d6008c051800d26e609aa008c06d01160034042801500e6003404294210d4649842f080870f6a077c15b8b01293600440e892cd05490216011808480db008c01f806d0146021613a80851bae4982042c023007e028c13a825b0bc246ac45b4015802a09f203dc01503d501b6006806d00e101ce04280f9044901c68638023025901b6006814d002b22bc026400d801a009c114800d044e008c131803f044614ec00a81e3043e0e0c0ce80d503a20bac352943505ce1bba00ac03f04460fdc69b8284801b00540068229007e0744111853b026a0744339814b1172117c10e400d87e21004048802300e601c4396803f00da0034255939f00f60c0c439821704b210740cd8087268101ee048802300e600fc16f807b1036060c0f8400d8122008c039800d05760b840439291048a066c029841906520f9417f400d8122008c0398107001a084412c835f0336021c1c38053048a06641f293af2445003643981f324f2066c043800c80e302440ef406d838201b200ac071002a008c039809d011101c610e807102de08a2038c0230116))) (q (ReplayFast.packedGroup 6 0x37da02ac07501863e1c08084f9008d010603a80c300020e6c01195131bc205dc0238e7902464f2a002c0010736030c00285811dfa010407b8f8d020237840c492328083000477e807501860e6c0118069018204140148ea300de264a002c04d00024d1482c80750046001407b8f8d00aa411c02c8041008a27e402b8018808301d4011804101b60bf202cc0090a91015e8238041031e011427d816280ab03dc7c68023105611c427c8ea30082391a002d05900ea01a406084710bba02a400240459c8a0b5c723403d85ae472a019ce4f13e6099a00ec16d00a9003e43c80a900461f9c02c40018012030c0268001086a16042c2801d0066060446980c10a92018c276800e8067030c0268001086a16042c2801d1cfa0304238803d00c500760008435004602141ce80d303c2009400e82a700d1007673e9095003a060200dc0e112d1005606180c100e6011a000c04d0066002400d800b00020254996809c800300cc06185a30036002400a800100da0092000c0c30066008c02e801b0b46000400ac9b3002a26ba019c0330036002c06185a30426011402b8606808b00cc10980450036030c2d18023018e029c30340458012006c00580230e421d340538057004a4cb43f34033816e006c004800b0066053c02b8061008a0244057860f126a177405a40458186168c02240618186168c022802480b3018473c4057804602f42f080a70bca02a40b2819b02124b1c04185a08067030c2d180230166026403580448037015c01f80970126006c01982a7004a177487688808067030c011803f0b4601a42a480a300e61774012810904f200cc27d856b021a285a019c6f106624ca44b1401b803603e40fa80aa8037025c02b80e7010e008c05d800b003601dc02c80650066039485840658a5e1242019c02300b20a7c0038465073a0aac158806901ca429c0648327063e0074077803300ca094c0e1864b03c203c47c640c9807e02ac06480cf854e009202cc0bb004235e42b190a701f6037c055401b80ae039c03480870176002c011805901da03ac017882b08e24b8c00d805c80b302ec01180f306320c8c09f82b5005e017c090401b80d202ec01180ed01d600bc01a953311a60484146801b00be016415a80cf03f617e401ec4f10079033e05d80d5038617dc0f08949019d039e02b803f1cfa079c05540db8bba0592043c057001602ec06180230336021c93085a1253e02942c780eb00a60dec07440a3807e039c06e9260813715240b840578012015c049809b04261774011816512f600aa02bc54900ae01a204dc0c3143a168c00a8a06812f002c06180970b4627fc00a8a14812f43b4049c00b004602dc00480970136024c04a80ad0375025e0518023016e036c0578097054e053c03485490bba0594070802a81b7013c05b40a3816e013c051402580460092059c0230a92036c0344055854e2b7a00bc0ad290e177405940058c02015414882d50009004600b8010821f005c0934031802e00c2002c1d70009015602a800480a3005c0284107802e057a030c01700c103f600b823c81f3005c80640f7802e0732078c017037d03b600b833b0009039600b88fa81c7005ca2840e1802e25c206ccbad0009035600b8e5e81a7005c7e340d1802e3e52066c01717850316464800481874a7400240bf8e52001205ec727000902ee3928004816f005c0ac40b5802e305a059c01714c502c600b8410815f005c61c40ab802e102a054c0170441028e00b89d0813b005c4ea409b802e2c7a04cc0171645025e00b8b1c812b005c4e94093802e30da048c017187d023600b8b7c803f007c4b6408b803e28f2040c081015a2642034c005253a005c0458221000a19fc0488069011a412a048c08b01223a9c83e8da90076001483e8da9037201a433f847109b2077406c8e4a8117001400b8f9101223a9c0118069011606f4049904b015a19fc48a40938896001400b867f0cf225c443c80608117022c825800500d2177433f8162812300140118029209601a433f8165011b17740b14089800a42c433c80e100fb4e0c2484069804602247c8807d00d2349c1a2407d80fa023c832407d80fa01a42c2810f011701348574089804601a46d48195031e2ab48328ea70086022203ec017004601a46d4822102ca3e440c78ea680d301f47c8839d041e084c725829f05560ac40348006810b04c4a65407f853e001a03ec0170389015e1538c10808f00142d1874303ae384416b8f8a8057005c4f8402787920012012c0170762009200fc01721d6056200bc00507a2001400f8b570b46008c0b285470cfe009c1d8801715062a540568ea10ade11c42ab8062802f0014013867f16ae151c01585a3008e2864668820f00fa005c1699486808f0014011801f16ae151c01383b1008e00ac02b88731751015e0028023003e2d5c2a380270762168c02b4027800a2d5c2d1807f002a001433f800b003e0a9c0138a1500fa2a4a013c005004e1aac00f867f004624545ab854702ca3a9c7568e7b049e10aa03ec00516ae168c9c74027800a01fc33f8b57004e007c2d1807d009e287454c82a7271d01fe0028b57003e009c2d182a700fe281c9c78a8680ff00141538b570016007c2d1941b13fe4e3c53f407d8016009c05c8d0680ef534c2e84047800a0fac03b867f0d02009c00f8b570b46) (q (ReplayFast.packedGroup 6 0x260008007000600fc66c82a713fe023c91b40078006000405c90ed1429000e00580b7001e000400c80c5011a50dc04a4001809a001400c800f0012000400a800d0026006c008801f00062edc5d4860f029e02b449a903f173617740b28e9f1d1a350c0818e928007007c008801b0012013400c800321da02dc00b80ae8007006400f801100360024026800319a232b40a781830ae9000e00880090c1e000c05b89350169000e00c93cd001e0134238801b00120044257801f0002005405e80050c8a152410980d900063e7445c80ff003a03e40668cb5000e04fa00fc0110036004c00a8009001e013400c8a03143202b481f9487131a25dc86b8881003d0046996801b00260054004800f00220064026811700a24fac15385dd003f013400f4011809a013c05b82a72102182c1098011130a435c00fc4710a92058c838401b80320824004801b011e280a00dc04d265a045ca45804d022e004c00a808f198a007c86b86d28033002477c804d001e0084028801b0031008677c804d0172022c5a6801b8bba0a9c238854900e2036200cc04d00122d82000c2b300010056157800080270aa4000400fa1660002006c29d0001001e7ea81f50b55001601380008007000485980f480030134000800b004620ac238844b0bba003c0094001800a00fc00080230006051400c8007002a0814006840107724b8c02e81a70036197c0cc9488803700040028003028a006401f80070182008437b8551022600342008023002a08141dc92e3034e017414a8175009a0c140f08106801b00140008719080200fc00c80070182152406b80210aa2044c37b8015040a00bc0018145004600340ba81e110fe0ec4008810f210202e44be80e113860c12006c005007e006400380c10a9213b4061800500021c64200801b007e006400380c1004215440898015040a4bc452681752906160400640078032000c0a280c3000a00fc00080bf0736008c052852f0b0a15e42be80290b1e06a4611802d087e0ecc0bf8175000e014c246812b12220124169806901ee3c0c08992e31876078443f810f0bc6045420c40198006001401f800108ca028c03480190a5e00a421f817f11de00dc440401985560ac41ce807f000a028c034802505e60062012c005014601a401f80cf1f86409c0dc8030803300041cd90291f8a21d47234003800a00040118019014601a4001802529960a7c38c402580f63a82001c2ab05620e740118089053e000a00cc0c3000a00fc00080bf004a006469f8ea1014a15e42be802905a606a46118eab087e01a475281750a9239cc031402580464e0c014804d004900a600280c300ca19642be9260804b008c0b28005007e00d2010c5f70a3a4982001c003000d006e00080c30af61252009c02302ca02a400d40058016004c1558009000a008c0108d3f004a001400080211a7e0024061839b005216142be929f1a9a36b46d38067024a07bc0bd850d22a200ac781807303ce21f46cb8d67019636ba015c0050002030c009802101c600a405f8579046e00ac6d1839b1a7e16146a681250afa36b40f7817b0f421df43ff929f1b4e06e403484b71b66244469681cf0d6100ae21b805f1d6208349f640298026010c06085dd06ed00860008013000a0e6c01181652706351402d81b9184605f42b2813311da00849408d4d1aba080c05883d50cad004e01580130012030c011803302ca00a40c380c0804b009441682a71b5e15a403440378a9202cc034814f006d00ce002802b1a7e004c004804d006600d62ee809a8057008c000829f0e32532c003839d05620134001802b08e21774019402b80020a7c00380230e32532c158804d002600240158039205200d48134039837200c47e28fc3006b0bcc0c3806880630c2c1ce800107364cbc3e3877d23ee391c72282f32ad601a406e8e4e800700041cd8e9b000621d4744402b806600ac750803101c100ce0048025004620b40d94031815a0042009c013018616140009483053e008606184431d6a1244066857d0061004e0618579000a000417b80fd002600846bb4031800a1ac2010c0c30af2000417b929f0afa161400480050736008c84d807d092210b40098da31a9a36b469f804b00ce07bc092817b0f42042c115822d000e36346c882388027124401080d1214d00160048001017e001406180311d6a11041ba802327061464296858508f601d42d18f0300e615240f3855125c6136443e811300ba069c480804d22fe09140098081006500c606180050b0a008c03482d3006a3bec018800911024bf40c280cd00fa3a82018c009006201a201ac0c300d200142c2909b019a0104004888100631774067400580ea030c0118005007600c403480c1005200d2018c009007200ec2a484f700ea006430b8044800b01d4011800505aa01a4018803d031e018400c81650087177402c404180ea030c011802925c500f607b80750186018402340318186001416a806901ee0b5c03a8023001215240f384d910fa015403c876f0ee2451c3be804100ae00c40238f9709f2010c70e8e79014206e441640318186001416b82d500d203dc004854900aa01e43b8877d0ede451c02080570b02079c43e806b0602413c0f4803d023a00c4813406b800a0b540348061801213dc2a4405789b2030c0118ed11df600a427c8e651dba) (ReplayFast.packedGroup 0 0x46013400580070012000466e8ccd00060064002809f1749)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39173 : (runProg 6 (evenMask 217) (s39173,get4 s39173 0) p39173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h94 h95 h100 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39173 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7612,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z4864 u76 76) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 Z1592 95),(R Z5590 u100 100),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u48 Z2463 48),Z6916,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z166 u20 20),Z4196,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),(R Z5017 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1787 u43 43),(R Z5699 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7077,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4502 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5309,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z7252 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4772 u76 76) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1288,(R Z5443 u100 100),Z1288,Z1288⟩,⟨(R u107 Z2222 107),(R Z6808 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3376,Z7430,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3854,Z7674,(R u65 Z23 65)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z4896 u76 76),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5612 u106 106),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6940,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,(R Z4275 u106 106),Z269,Z269⟩,⟨(R u84 Z1007 84),Z5056,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,Z5728,Z1831,Z1831⟩,⟨(R Z2771 u125 125),(R Z7129 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z386,(R Z4571 u106 106),Z386,Z386⟩,⟨(R u71 Z1171 71),Z5348,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z7291,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z620,(R Z4794 u76 76),Z620,Z620⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5465 u106 106),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u107 Z2241 107),Z6838,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3424,Z7469,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4011 u76 76) u106 106),Z7722,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4946,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z6986,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z298,Z4340,Z298,Z298⟩,⟨Z1041,Z5245,Z1041,Z1041⟩,⟨Z1900,(R Z5762 u106 106),Z1900,Z1900⟩,⟨Z2851,Z7171,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z431 65),Z4636,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5371,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u48 Z2050 48),Z6742,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3105 116),(R Z7333 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z663,(R Z4820 u76 76),Z663,Z663⟩,⟨(R u84 Z1422 84),Z5504,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6868,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3491,Z7518,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,(R Z4076 u100 100),(R Z7756 u28 28),Z87⟩,⟨(R u84 Z903 84),Z4986,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1730,(R (R Z5668 u100 100) u106 106),Z1730,Z1730⟩,⟨Z2651,Z7026,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z4440,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,Z5266,Z1074,Z1074⟩,⟨Z1937,(R Z5784 u106 106),Z1937,Z1937⟩,⟨Z2875,Z7216,Z2875,Z2875⟩⟩,⟨⟨(R Z487 u76 76),Z4729,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1242 57),Z5405,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6773,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,Z7383,Z3321,Z3321⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4843 u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1484 95),Z5536,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,Z7623,(R u1 Z11 1)⟩,⟨(R u48 Z765 48),(R Z4877 u76 76),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u95 Z1598 95),(R Z5595 u100 100),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z6920,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z5030,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1791 u43 43),(R Z5703 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z7085 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),(R Z4508 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5316,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7266,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z551,(R Z4778 u76 76),Z551,Z551⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5449 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2226 107),Z6817,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,Z7440,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3898,(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨Z811,(R Z4903 u76 76),Z811,Z811⟩,⟨Z1649,(R Z5616 u106 106),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z6953,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z285,Z4305,Z285,Z285⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5210 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1844 u52 52) u164 164),Z5738,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨Z2828,(R Z7133 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z395 1),(R Z4579 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R (R Z5353 u100 100) u106 106),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6719,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7300,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z628,(R Z4798 u76 76),Z628,Z628⟩,⟨Z1370,(R Z5470 u106 106),Z1370,Z1370⟩,⟨(R u48 Z2255 48),(R Z6843 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3430,Z7476,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u76 76),(R Z7742 u28 28),(R u1 Z44 1)⟩,⟨Z873,Z4950,Z873,Z873⟩,⟨Z1706,Z5652,Z1706,Z1706⟩,⟨Z2630,(R Z6995 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z306 7),(R Z4376 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,(R Z5250 u100 100),Z1049,Z1049⟩,⟨Z1909,(R Z5766 u106 106),Z1909,Z1909⟩,⟨Z2855,(R Z7178 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z450,Z4642,Z450,Z450⟩,⟨(R u84 Z1220 84),(R Z5377 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6752,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7342,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4825 u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1429 84),(R Z5509 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u110 Z2323 110),Z6873,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3501,(R Z7526 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4083 u106 106),(R Z7762 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R (R Z4992 u100 100) u106 106),Z908,Z908⟩,⟨Z1735,(R Z5681 u100 100),Z1735,Z1735⟩,⟨Z2658,Z7047,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4473 u100 100) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R Z5273 u106 106),Z1079,Z1079⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5788 u106 106),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2888,Z7223,Z2888,Z2888⟩⟩,⟨⟨(R Z491 u106 106),(R Z4738 u76 76),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1250 57),Z5412,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z6785,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7388,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4847 u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5548 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 Z2409 48),Z6898,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3632,Z7582,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,Z7639,(R u1 Z15 1)⟩,⟨(R u48 Z774 48),(R Z4881 u76 76),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u95 Z1603 95),Z5600,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4244,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),Z5034,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1814 u100 100),(R Z5707 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2757,Z7101,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),Z4524,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5325,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5862,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7273,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,(R Z4783 u76 76),Z559,Z559⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5453 u100 100),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u107 Z2233 107),Z6822,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3390,(R Z7448 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3976 u76 76),(R Z7694 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z4927 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5629,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6965,Z2560,Z2560⟩⟩,⟨⟨Z290,(R Z4321 u100 100),Z290,Z290⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5220,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1876,Z5742,Z1876,Z1876⟩,⟨Z2837,Z7152,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z415 65),(R Z4584 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5359 u100 100),Z1197,Z1197⟩,⟨Z2033,Z6725,Z2033,Z2033⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7309,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z646,(R Z4805 u76 76),Z646,Z646⟩,⟨Z1375,Z5484,Z1375,Z1375⟩,⟨(R u48 Z2259 48),Z6856,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3446,Z7495,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u76 76),(R Z7747 u28 28),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4958,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1717,(R Z5658 u100 100),Z1717,Z1717⟩,⟨(R u116 Z2640 116),Z7009,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4412,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R Z5255 u100 100),Z1058,Z1058⟩,⟨Z1920,(R Z5776 u106 106),Z1920,Z1920⟩,⟨Z2862,(R Z7192 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z459,Z4679,Z459,Z459⟩,⟨Z1224,(R Z5381 u106 106),Z1224,Z1224⟩,⟨(R (R Z2081 u100 100) u112 112),Z6758,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3254,(R Z7354 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u110 Z682 110),(R Z4832 u76 76),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u84 Z1438 84),(R (R Z5522 u100 100) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,⟨Z3517,Z7542,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4098,Z7808,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4998 u100 100),Z917,Z917⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5685 u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 Z2694 116),Z7056,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4483 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5288,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u110 Z1955 110),Z5826,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7241,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z499,(R Z4745 u76 76),Z499,Z499⟩,⟨(R u121 Z1270 121),Z5417,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6789,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3352,Z7405,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4853 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1583 95),Z5574,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u107 Z2440 107),Z6904,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z7648 u28 28),(R u65 Z19 65)⟩,⟨Z787,(R Z4891 u76 76),Z787,Z787⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5606,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u57 Z2524 57),Z6931,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨(R u84 Z1002 84),Z5046,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1823,(R Z5714 u106 106),Z1823,Z1823⟩,⟨(R (R Z2766 u118 118) u125 125),Z7113,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4559 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5342 u106 106),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2010 71),Z5869,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z7280,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,(R Z4788 u76 76),Z599,Z599⟩,⟨(R (R Z1340 u94 94) u122 122),Z5460,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u107 Z2237 107),Z6831,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3417,Z7461,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3996 u76 76),Z7712,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4939,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5640,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6977,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z294,Z4328,Z294,Z294⟩,⟨Z1024,Z5236,Z1024,Z1024⟩,⟨Z1894,Z5749,Z1894,Z1894⟩,⟨Z2842,Z7160,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),Z4627,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z5363 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,Z6730,Z2042,Z2042⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7321,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z652,(R Z4812 u76 76),Z652,Z652⟩,⟨(R u95 Z1384 95),Z5497,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z6862,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3471,Z7507,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R Z7751 u28 28),(R u65 Z68 65)⟩,⟨Z897,(R Z4979 u100 100),Z897,Z897⟩,⟨Z1724,(R Z5662 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2645 116),Z7021,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4422 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,Z5260,Z1067,Z1067⟩,⟨Z1924,(R Z5780 u106 106),Z1924,Z1924⟩,⟨Z2866,Z7203,Z2866,Z2866⟩⟩,⟨⟨Z464,Z4721,Z464,Z464⟩,⟨Z1228,Z5394,Z1228,Z1228⟩,⟨(R u57 Z2091 57),Z6767,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7359 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z689,(R Z4837 u76 76),Z689,Z689⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z5528 u100 100),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6889,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3524,Z7553,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4112,Z7845,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z5010,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5695 u100 100),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7072 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4491 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5300,Z1108,Z1108⟩,⟨Z1963,Z5833,Z1963,Z1963⟩,⟨(R u116 Z2923 116),Z7247,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4749 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5433 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2217 107),Z6800,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3359,Z7417,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z4858 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1588 95),Z5585,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u107 Z2446 107),Z6910,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3649,(R Z7596 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7617,(R u1 Z5 1)⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z4865 u76 76) u106 106),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 Z1594 95),(R Z5592 u100 100),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u48 Z2472 48),Z6917,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u84 Z179 84),Z4200,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z945 84),(R Z5018 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,(R Z5700 u100 100),Z1788,Z1788⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7078,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4505 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5310,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),Z5854,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z7253 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,(R Z4773 u76 76),Z547,Z547⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5444 u100 100) u106 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2223 107),Z6811,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3378,(R Z7434 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,Z7675,(R u65 Z25 65)⟩,⟨(R Z808 u112 112),(R Z4898 u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u95 Z1637 95),(R Z5613 u106 106),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2542 121),Z6942,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,(R Z4276 u106 106),Z270,Z270⟩,⟨(R u84 Z1008 84),(R Z5196 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1833,Z5729,Z1833,Z1833⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4575 u106 106),Z387,Z387⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5349,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u71 Z2019 71),Z6714,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7293,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R Z4795 u76 76),Z621,Z621⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z5467 u106 106),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z2242,(R Z6840 u28 28),Z2242,Z2242⟩,⟨Z3425,Z7470,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4012 u76 76) u106 106),Z7723,(R u1 Z41 1)⟩,⟨Z859,Z4947,Z859,Z859⟩,⟨(R u65 Z1701 65),Z5648,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6988,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z4352,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,Z5246,Z1044,Z1044⟩,⟨Z1902,(R Z5763 u106 106),Z1902,Z1902⟩,⟨Z2852,Z7174,Z2852,Z2852⟩⟩,⟨⟨Z436,Z4639,Z436,Z436⟩,⟨(R u84 Z1215 84),Z5372,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2053,Z6744,Z2053,Z2053⟩,⟨(R u116 Z3117 116),Z7337,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z674 u46 46) u142 142),(R Z4821 u76 76),(R (R Z674 u46 46) u142 142),(R (R Z674 u46 46) u142 142)⟩,⟨Z1424,Z5505,Z1424,Z1424⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6869,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3495,(R Z7523 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z4079,(R Z7758 u28 28),Z88⟩,⟨(R u84 Z904 84),Z4988,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1731,(R (R Z5669 u100 100) u106 106),Z1731,Z1731⟩,⟨Z2652,Z7030,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,Z5267,Z1075,Z1075⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5785 u106 106),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2876,(R Z7217 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4734 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u57 Z1244 57),Z5406,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6774,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,Z7384,Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R Z4844 u76 76) u100 100),Z705,Z705⟩,⟨(R u95 Z1485 95),Z5539,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u48 Z2403 48),Z6895,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3550,Z7572,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R Z7633 u28 28),(R u1 Z12 1)⟩,⟨(R u48 Z768 48),(R Z4878 u76 76),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u95 Z1600 95),(R Z5596 u100 100),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z6921,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4216 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5031,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z1802 107),(R Z5704 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7089,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4510 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5317 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7267,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z553,(R Z4780 u76 76),Z553,Z553⟩,⟨Z1317,(R Z5450 u100 100),Z1317,Z1317⟩,⟨(R u107 Z2228 107),Z6818,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,(R Z7445 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3927 u100 100),(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z4921,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5626,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6955,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z4307,Z287,Z287⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5211,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨Z2830,(R Z7134 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z396 1),(R Z4581 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,(R Z5355 u100 100),Z1184,Z1184⟩,⟨Z2024,Z6720,Z2024,Z2024⟩,⟨(R u121 Z3055 121),Z7301,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z631,(R (R Z4801 u76 76) u100 100),Z631,Z631⟩,⟨(R u95 Z1372 95),(R Z5471 u106 106),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2256,(R Z6844 u28 28),Z2256,Z2256⟩,⟨Z3441,Z7478,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4031 u76 76),(R Z7743 u28 28),(R u1 Z45 1)⟩,⟨Z881,Z4951,Z881,Z881⟩,⟨Z1712,(R (R Z5653 u100 100) u106 106),Z1712,Z1712⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),(R Z4383 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1053,(R Z5252 u100 100),Z1053,Z1053⟩,⟨Z1911,(R Z5767 u106 106),Z1911,Z1911⟩,⟨Z2856,Z7182,Z2856,Z2856⟩⟩,⟨⟨Z452,Z4643,Z452,Z452⟩,⟨(R u84 Z1221 84),(R Z5378 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6753,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191),Z7347,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191),(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4826 u76 76) u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),Z5513,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u110 Z2325 110),Z6874,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3503,(R Z7527 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4084 u106 106),(R Z7765 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z4994 u100 100),Z909,Z909⟩,⟨Z1737,(R Z5682 u100 100),Z1737,Z1737⟩,⟨Z2659,Z7049,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4474 u100 100) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R Z5275 u106 106),Z1082,Z1082⟩,⟨Z1951,Z5823,Z1951,Z1951⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7227,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z4739 u76 76) u100 100),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u57 Z1251 57),Z5413,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2145,Z6786,Z2145,Z2145⟩,⟨Z3327,Z7389,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4848 u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1580 95),(R Z5549 u106 106),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u48 Z2411 48),Z6900,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7644 u28 28),(R u1 Z16 1)⟩,⟨(R u48 Z777 48),(R Z4882 u76 76),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u95 Z1604 95),Z5602,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u57 Z2515 57),Z6927,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z999 84),Z5042,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,(R Z5709 u106 106),Z1819,Z1819⟩,⟨Z2758,Z7103,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),Z4539,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R Z5328 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7274,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z561,(R Z4784 u76 76),Z561,Z561⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5454 u106 106),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u107 Z2234 107),Z6823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3412,(R Z7449 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3984 u76 76),(R Z7696 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6966,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,(R Z4322 u100 100),Z291,Z291⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5223 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1879,Z5745,Z1879,Z1879⟩,⟨Z2838,Z7154,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z418 65),(R Z4587 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R Z5360 u100 100),Z1202,Z1202⟩,⟨Z2036,Z6726,Z2036,Z2036⟩,⟨(R u121 Z3059 121),Z7314,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,(R Z4807 u76 76),Z647,Z647⟩,⟨(R u95 Z1378 95),Z5486,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u48 Z2260 48),Z6857,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3449,Z7500,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R Z7748 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z4964,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1718,(R Z5659 u100 100),Z1718,Z1718⟩,⟨(R u116 Z2642 116),Z7010,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4416,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,(R Z5256 u100 100),Z1060,Z1060⟩,⟨Z1921,(R Z5777 u106 106),Z1921,Z1921⟩,⟨Z2863,Z7195,Z2863,Z2863⟩⟩,⟨⟨Z460,Z4682,Z460,Z460⟩,⟨(R u84 Z1225 84),Z5391,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6760,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u95 Z3255 95),(R Z7355 u28 28),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z683,(R Z4833 u76 76),Z683,Z683⟩,⟨(R Z1443 u76 76),(R Z5524 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2336,Z6886,Z2336,Z2336⟩,⟨Z3519,Z7545,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,Z7814,(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,(R Z4999 u100 100),Z932,Z932⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5686 u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7058 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4484 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5290,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z5827,Z1957,Z1957⟩,⟨(R u116 Z2910 116),Z7242,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z514,(R Z4746 u76 76),Z514,Z514⟩,⟨(R u121 Z1271 121),(R Z5419 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6794,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7407,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R Z4855 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1584 95),Z5575,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2441,Z6905,Z2441,Z2441⟩,⟨Z3644,(R Z7592 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7663,(R u65 Z20 65)⟩,⟨Z798,(R Z4892 u76 76),Z798,Z798⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5607,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u57 Z2525 57),Z6934,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z263,(R Z4266 u100 100),Z263,Z263⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5049,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,(R Z5715 u106 106),Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7118 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4560 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z5344,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5870,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7282,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,(R (R Z4789 u76 76) u106 106),Z609,Z609⟩,⟨Z1341,Z5461,Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z6832,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3418,Z7463,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4002 u76 76) u100 100),Z7718,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z4940 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z6978,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z295,(R Z4331 u106 106),Z295,Z295⟩,⟨Z1030,(R Z5237 u106 106),Z1030,Z1030⟩,⟨Z1895,Z5750,Z1895,Z1895⟩,⟨Z2843,Z7162,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z427 65),Z4628,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5367,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u48 Z2044 48),Z6731,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7322 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z653,(R (R Z4814 u76 76) u100 100),Z653,Z653⟩,⟨(R u95 Z1386 95),Z5501,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2295,Z6863,Z2295,Z2295⟩,⟨Z3472,Z7508,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R Z7753 u28 28),(R u65 Z69 65)⟩,⟨Z899,(R Z4981 u106 106),Z899,Z899⟩,⟨Z1725,(R (R Z5664 u100 100) u106 106),Z1725,Z1725⟩,⟨(R u116 Z2646 116),Z7022,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4427,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,Z5263,Z1070,Z1070⟩,⟨Z1925,(R Z5781 u106 106),Z1925,Z1925⟩,⟨Z2872,Z7204,Z2872,Z2872⟩⟩,⟨⟨Z466,Z4722,Z466,Z466⟩,⟨Z1232,Z5395,Z1232,Z1232⟩,⟨(R u57 Z2093 57),Z6768,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,Z7370,Z3317,Z3317⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4838 u76 76) u100 100),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z5529 u100 100),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6890,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3525,Z7554,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z4115,Z163,Z163⟩,⟨(R Z941 u20 20),(R Z5013 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1765,(R Z5696 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2703 116),Z7074,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4492 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5301,Z1114,Z1114⟩,⟨(R u110 Z1965 110),Z5834,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7249 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4750 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1279 121),Z5435,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2219 107),Z6802,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3372,Z7419,Z3372,Z3372⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4860 u76 76) u106 106),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1589 95),Z5586,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R Z2451 u112 112),Z6911,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3651,Z7606,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7618,(R u1 Z6 1)⟩,⟨Z758,(R (R Z4866 u76 76) u106 106),Z758,Z758⟩,⟨(R u95 Z1595 95),(R Z5593 u100 100),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6918,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4211,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z947 84),(R Z5019 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1789 u43 43),(R Z5701 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2719,Z7083,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R Z4506 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5312,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z7254 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,(R (R Z4774 u76 76) u106 106),Z548,Z548⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5446 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2224 107),Z6812,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3380,Z7437,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,Z7678,(R u65 Z26 65)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z4899 u76 76),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u95 Z1638 95),(R Z5614 u106 106),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2544 121),Z6947,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z271,Z4283,Z271,Z271⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5198 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1836,Z5730,Z1836,Z1836⟩,⟨Z2826,(R Z7131 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R Z4576 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5350,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6715,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),Z7295,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z624,(R Z4796 u76 76),Z624,Z624⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z5468 u106 106),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R u48 Z2253 48),(R Z6841 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3427,Z7474,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4019 u76 76),Z7726,(R u1 Z42 1)⟩,⟨Z864,Z4948,Z864,Z864⟩,⟨(R u65 Z1703 65),Z5649,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6993 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z4356,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,(R Z5247 u100 100),Z1046,Z1046⟩,⟨Z1903,(R Z5764 u106 106),Z1903,Z1903⟩,⟨Z2853,Z7176,Z2853,Z2853⟩⟩,⟨⟨Z440,Z4640,Z440,Z440⟩,⟨Z1217,(R Z5374 u106 106),Z1217,Z1217⟩,⟨Z2059,Z6750,Z2059,Z2059⟩,⟨(R (R Z3120 u122 122) u128 128),Z7338,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4823 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z5506,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6870,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7524 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4080,(R Z7759 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z4989,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1732,(R (R Z5670 u100 100) u106 106),Z1732,Z1732⟩,⟨Z2655,(R Z7043 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z4467,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z5269 u106 106),Z1076,Z1076⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5786 u106 106),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2877,Z7221,Z2877,Z2877⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4735 u76 76),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u57 Z1245 57),Z5408,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6775,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,Z7385,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4845 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1487 95),Z5540,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u48 Z2404 48),Z6896,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3551,Z7577,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7637,(R u1 Z13 1)⟩,⟨Z770,(R Z4879 u76 76),Z770,Z770⟩,⟨(R u95 Z1601 95),(R Z5597 u100 100),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4223,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z5032,Z969,Z969⟩,⟨(R u107 Z1805 107),(R Z5705 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7091,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4516 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5319,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5859,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7268,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,(R Z4781 u76 76),Z555,Z555⟩,⟨Z1322,(R Z5451 u100 100),Z1322,Z1322⟩,⟨(R u107 Z2230 107),(R Z6819 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3386,(R Z7446 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3931,(R Z7692 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z4924,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5627,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6959,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z4308,Z288,Z288⟩,⟨(R u84 Z1013 84),(R Z5212 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z5740,Z1873,Z1873⟩,⟨Z2832,(R Z7136 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),(R Z4582 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R Z5357 u100 100),Z1191,Z1191⟩,⟨Z2030,(R Z6721 u28 28),Z2030,Z2030⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7302,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z635,(R Z4802 u76 76),Z635,Z635⟩,⟨(R u95 Z1373 95),(R Z5472 u106 106),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2257,(R Z6845 u28 28),Z2257,Z2257⟩,⟨Z3443,Z7479,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4038 u76 76),(R Z7744 u28 28),(R u65 Z62 65)⟩,⟨Z882,(R Z4954 u100 100),Z882,Z882⟩,⟨Z1713,(R Z5655 u100 100),Z1713,Z1713⟩,⟨Z2633,(R Z6997 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z309 7),Z4391,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R Z5253 u100 100),Z1054,Z1054⟩,⟨Z1914,(R Z5774 u106 106),Z1914,Z1914⟩,⟨Z2859,Z7183,Z2859,Z2859⟩⟩,⟨⟨Z453,Z4644,Z453,Z453⟩,⟨Z1222,(R Z5379 u106 106),Z1222,Z1222⟩,⟨(R Z2079 u100 100),(R Z6754 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191),Z7350,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z679,(R (R Z4828 u76 76) u106 106),Z679,Z679⟩,⟨Z1433,Z5519,Z1433,Z1433⟩,⟨(R u110 Z2330 110),Z6882,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3505,(R Z7530 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,Z7798,(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z4996 u100 100),Z910,Z910⟩,⟨Z1744,(R Z5683 u100 100),Z1744,Z1744⟩,⟨Z2665,Z7053,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4475 u100 100) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z5276 u106 106),Z1088,Z1088⟩,⟨(R u110 Z1952 110),Z5824,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7232,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z493,(R (R Z4741 u76 76) u106 106),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5414,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6787,Z2151,Z2151⟩,⟨Z3328,Z7396,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4849 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1581 95),Z5563,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2427 u43 43),Z6901,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3639,(R Z7589 u28 28),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7646 u28 28),(R u1 Z17 1)⟩,⟨(R u48 Z778 48),(R Z4889 u76 76),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u95 Z1605 95),Z5604,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u57 Z2518 57),Z6928,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4251,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5044,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1820,(R Z5711 u106 106),Z1820,Z1820⟩,⟨Z2761,Z7107,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),Z4548,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z5338,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z5866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7278,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,(R Z4786 u76 76),Z564,Z564⟩,⟨(R Z1338 u122 122),Z5458,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2235 107),Z6824,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3413,(R Z7450 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3988 u76 76),Z7706,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5631,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6972 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,(R Z4323 u100 100),Z292,Z292⟩,⟨(R u84 Z1017 84),Z5233,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1885,Z5747,Z1885,Z1885⟩,⟨Z2839,Z7158,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z421 65),(R Z4588 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z5361 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u48 Z2038 48),Z6727,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7316,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z649,(R Z4809 u76 76),Z649,Z649⟩,⟨(R u95 Z1379 95),Z5487,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u48 Z2261 48),Z6858,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3469,(R Z7502 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4059,(R Z7749 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z4967 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1720,(R Z5660 u100 100),Z1720,Z1720⟩,⟨(R u116 Z2643 116),Z7012,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4419,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1062,(R Z5257 u100 100),Z1062,Z1062⟩,⟨Z1922,(R Z5778 u106 106),Z1922,Z1922⟩,⟨Z2864,Z7196,Z2864,Z2864⟩⟩,⟨⟨Z461,Z4704,Z461,Z461⟩,⟨(R u84 Z1226 84),Z5392,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,Z6765,Z2083,Z2083⟩,⟨(R u95 Z3256 95),(R Z7356 u28 28),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u110 Z685 110),(R Z4835 u76 76),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1447,(R Z5526 u100 100),Z1447,Z1447⟩,⟨Z2339,Z6887,Z2339,Z2339⟩,⟨Z3521,Z7546,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z4103,Z7823,Z141⟩,⟨Z935,(R Z5000 u100 100),Z935,Z935⟩,⟨(R Z1761 u100 100),(R Z5693 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2697 116),Z7062,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4489 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,Z5291,Z1103,Z1103⟩,⟨(R u110 Z1959 110),Z5830,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u116 Z2911 116),Z7243,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4747 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6795,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4856 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1585 95),Z5579,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2443,Z6906,Z2443,Z2443⟩,⟨Z3645,(R Z7593 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z7667,(R u65 Z21 65)⟩,⟨(R Z805 u76 76),(R Z4893 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z5609 u106 106),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,(R Z4267 u100 100),Z267,Z267⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5052,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1827,(R Z5716 u106 106),Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),Z7122,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4565 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z5346,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z5871,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z7283,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,(R Z4791 u76 76),Z615,Z615⟩,⟨Z1355,Z5462,Z1355,Z1355⟩,⟨(R u107 Z2239 107),Z6833,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3420,Z7464,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4006 u76 76),Z7719,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4942 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5642,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),Z6979,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z296,(R Z4332 u106 106),Z296,Z296⟩,⟨Z1032,Z5239,Z1032,Z1032⟩,⟨Z1897,Z5751,Z1897,Z1897⟩,⟨Z2848,Z7163,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z428 65),Z4631,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5369,Z1210,Z1210⟩,⟨Z2046,Z6736,Z2046,Z2046⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7326,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z654,(R (R Z4816 u76 76) u106 106),Z654,Z654⟩,⟨Z1391,Z5502,Z1391,Z1391⟩,⟨Z2310,Z6864,Z2310,Z2310⟩,⟨Z3473,(R Z7512 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R Z7754 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z4983,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,(R (R Z5666 u100 100) u106 106),Z1726,Z1726⟩,⟨(R u116 Z2647 116),Z7023,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4431 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,Z5264,Z1072,Z1072⟩,⟨Z1928,(R Z5782 u106 106),Z1928,Z1928⟩,⟨Z2873,Z7209,Z2873,Z2873⟩⟩,⟨⟨Z472,Z4724,Z472,Z472⟩,⟨Z1235,Z5396,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z6769 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z7371,Z3318,Z3318⟩⟩,⟨⟨(R u110 Z693 110),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5530 u100 100),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6891 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3545,Z7556,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4116,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R Z5015 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,(R Z5697 u100 100),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7075,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4494 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),Z5305,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u110 Z1968 110),Z5835,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2939 57),(R Z7250 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4768 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1280 121),Z5438,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2220 107),Z6805,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3373,Z7427,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4862 u76 76) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1590 95),(R Z5587 u100 100),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u48 Z2459 48),Z6912,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3661,Z7608,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7622,(R u1 Z7 1)⟩,⟨Z761,(R (R Z4867 u76 76) u106 106),Z761,Z761⟩,⟨(R u95 Z1597 95),(R Z5594 u100 100),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z6919,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z194,Z4212,Z194,Z194⟩,⟨(R u84 Z948 84),(R Z5020 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1790 u43 43),(R Z5702 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2731,Z7084,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z342 7),(R Z4507 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5315 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z7265,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z550,(R Z4776 u76 76),Z550,Z550⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5448 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2225 107),Z6814,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3382,Z7438,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3895 u76 76),(R Z7689 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4901 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u95 Z1640 95),(R Z5615 u106 106),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2547 121),(R Z6949 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z272,Z4303,Z272,Z272⟩,⟨(R u84 Z1010 84),Z5206,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1839 u52 52) u164 164),Z5731,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2827,(R Z7132 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),(R Z4578 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5352 u100 100),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u71 Z2022 71),Z6717,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7297 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z625,(R Z4797 u76 76),Z625,Z625⟩,⟨(R u95 Z1368 95),(R Z5469 u106 106),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u48 Z2254 48),(R Z6842 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3428,Z7475,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u76 76),(R Z7741 u28 28),(R u1 Z43 1)⟩,⟨Z869,Z4949,Z869,Z869⟩,⟨(R u65 Z1704 65),Z5650,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R Z6994 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z305 7),Z4364,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1047,(R (R Z5248 u100 100) u106 106),Z1047,Z1047⟩,⟨Z1905,(R Z5765 u106 106),Z1905,Z1905⟩,⟨Z2854,Z7177,Z2854,Z2854⟩⟩,⟨⟨Z446,Z4641,Z446,Z446⟩,⟨(R u84 Z1219 84),(R Z5376 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2072,Z6751,Z2072,Z2072⟩,⟨Z3211,Z7340,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4824 u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1427,Z5508,Z1427,Z1427⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6871,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7525 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4082 u106 106),(R Z7760 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z4991 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,(R (R Z5671 u100 100) u106 106),Z1734,Z1734⟩,⟨Z2656,Z7045,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),(R Z4472 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z5271 u106 106),Z1077,Z1077⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5787 u106 106),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2878,Z7222,Z2878,Z2878⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4736 u76 76),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u57 Z1248 57),Z5410,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z7387,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4846 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1490,(R Z5543 u106 106),Z1490,Z1490⟩,⟨(R u48 Z2405 48),Z6897,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3613,(R Z7578 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,Z7638,(R u1 Z14 1)⟩,⟨(R u48 Z771 48),(R Z4880 u76 76),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u95 Z1602 95),(R Z5598 u106 106),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4224,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),Z5033,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z1808 107),(R Z5706 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7097 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),Z4523,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5323,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5861,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R Z4782 u76 76),Z557,Z557⟩,⟨Z1328,(R Z5452 u100 100),Z1328,Z1328⟩,⟨(R u107 Z2232 107),Z6821,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3388,(R Z7447 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3975 u76 76),(R Z7693 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R Z4925 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z5628,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R Z6961 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z289,Z4316,Z289,Z289⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5214,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1874,Z5741,Z1874,Z1874⟩,⟨Z2836,Z7148,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z402 1),(R Z4583 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,(R Z5358 u100 100),Z1196,Z1196⟩,⟨Z2031,Z6724,Z2031,Z2031⟩,⟨(R u121 Z3057 121),Z7308,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z644,(R (R Z4803 u76 76) u106 106),Z644,Z644⟩,⟨(R u95 Z1374 95),Z5482,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2258,(R Z6847 u28 28),Z2258,Z2258⟩,⟨Z3445,(R Z7491 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),(R Z7745 u28 28),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),(R Z4956 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1714,(R Z5657 u100 100),Z1714,Z1714⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7000 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z312 7),Z4411,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1056,(R Z5254 u100 100),Z1056,Z1056⟩,⟨Z1919,(R Z5775 u106 106),Z1919,Z1919⟩,⟨Z2860,Z7187,Z2860,Z2860⟩⟩,⟨⟨Z456,Z4647,Z456,Z456⟩,⟨Z1223,(R Z5380 u106 106),Z1223,Z1223⟩,⟨(R Z2080 u112 112),Z6757,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191),Z7352,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z680,(R Z4830 u76 76),Z680,Z680⟩,⟨(R u84 Z1435 84),(R Z5521 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,Z6884,Z2332,Z2332⟩,⟨Z3506,Z7540,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,Z7799,(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4997 u100 100),Z915,Z915⟩,⟨Z1757,(R Z5684 u100 100),Z1757,Z1757⟩,⟨(R u116 Z2693 116),Z7054,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4476 u100 100) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5286,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1954,Z5825,Z1954,Z1954⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7233,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z496,(R Z4743 u76 76),Z496,Z496⟩,⟨(R u121 Z1268 121),Z5415,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6788,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7404,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R Z4851 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1582 95),Z5564,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u107 Z2439 107),Z6903,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3641,(R Z7590 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R Z7647 u28 28),(R u1 Z18 1)⟩,⟨Z779,(R Z4890 u76 76),Z779,Z779⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z6929,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4259,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),Z5045,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,(R Z5713 u106 106),Z1822,Z1822⟩,⟨Z2764,Z7112,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),Z4551,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5340 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5868,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7279,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z4787 u76 76) u100 100),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5459,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u107 Z2236 107),(R Z6829 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3415,(R Z7452 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,(R Z3992 u76 76),Z7708,Z35⟩,⟨(R u65 Z847 65),Z4937,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6976,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z293,(R Z4324 u100 100),Z293,Z293⟩,⟨Z1023,(R Z5235 u100 100),Z1023,Z1023⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨Z2840,Z7159,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z422 65),Z4625,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z5362 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u48 Z2041 48),Z6728,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3071,Z7320,Z3071,Z3071⟩⟩,⟨⟨Z651,(R Z4811 u76 76),Z651,Z651⟩,⟨Z1381,Z5496,Z1381,Z1381⟩,⟨(R Z2266 u43 43),Z6859,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3470,Z7506,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R Z7750 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z4977,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1723,(R Z5661 u100 100),Z1723,Z1723⟩,⟨(R u116 Z2644 116),Z7016,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4421 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,(R Z5258 u106 106),Z1064,Z1064⟩,⟨Z1923,(R Z5779 u106 106),Z1923,Z1923⟩,⟨Z2865,Z7198,Z2865,Z2865⟩⟩,⟨⟨Z462,Z4716,Z462,Z462⟩,⟨(R u84 Z1227 84),Z5393,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),Z6766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u95 Z3257 95),(R Z7357 u28 28),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u110 Z687 110),(R Z4836 u76 76),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1464,(R Z5527 u100 100),Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,Z7552,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z156,Z4108,Z7833,Z156⟩,⟨(R Z938 u20 20),(R Z5001 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5694 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7070,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z334,(R Z4490 u100 100),Z334,Z334⟩,⟨Z1105,Z5299,Z1105,Z1105⟩,⟨(R u110 Z1961 110),Z5832,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2914,Z7244,Z2914,Z2914⟩⟩,⟨⟨(R Z517 u43 43),(R Z4748 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1276 121),Z5432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2216 107),(R Z6796 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3357,Z7416,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4857 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1586 95),Z5584,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u107 Z2444 107),(R Z6907 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3647,(R Z7594 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z7673,(R u65 Z22 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z4894 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z5611 u106 106),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2538 121),Z6939,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z268,Z4272,Z268,Z268⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5054,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1829,Z5726,Z1829,Z1829⟩,⟨(R (R Z2770 u118 118) u125 125),Z7124,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4567 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5347,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2016 71),Z5872,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z7289,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z618,(R Z4793 u76 76),Z618,Z618⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),Z5463,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R u107 Z2240 107),Z6835,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3422,Z7468,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4010 u76 76) u106 106),Z7720,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4944,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5644,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R Z6982 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z297,Z4339,Z297,Z297⟩,⟨Z1038,Z5243,Z1038,Z1038⟩,⟨Z1899,Z5752,Z1899,Z1899⟩,⟨Z2849,Z7169,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z430 65),Z4635,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5370,Z1212,Z1212⟩,⟨(R u48 Z2047 48),(R Z6738 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7332,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z657,(R Z4818 u76 76),Z657,Z657⟩,⟨Z1421,Z5503,Z1421,Z1421⟩,⟨Z2313,Z6865,Z2313,Z2313⟩,⟨Z3489,Z7516,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4075 u100 100),(R Z7755 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z4985,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,(R (R Z5667 u100 100) u106 106),Z1729,Z1729⟩,⟨(R u116 Z2649 116),Z7024,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4439,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,Z5265,Z1073,Z1073⟩,⟨Z1931,(R Z5783 u106 106),Z1931,Z1931⟩,⟨Z2874,Z7211,Z2874,Z2874⟩⟩,⟨⟨Z483,Z4727,Z483,Z483⟩,⟨(R u57 Z1239 57),Z5404,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z6771,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z7373,Z3319,Z3319⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4841 u76 76) u100 100),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5531 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),Z6893,(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,⟨Z3546,Z7557,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4192,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z943,(R Z5016 u106 106),Z943,Z943⟩,⟨Z1771,(R Z5698 u100 100),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7076,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4496 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5308,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1973 u118 118),Z5837,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2940 57),(R Z7251 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4771 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1282,Z5441,Z1282,Z1282⟩,⟨(R u107 Z2221 107),Z6807,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4863 u76 76) u106 106),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1591 95),(R (R Z5588 u100 100) u106 106),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u48 Z2461 48),Z6913,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3663,Z7611,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39173 ok39173)
