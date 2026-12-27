import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s24317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715389547731715719196) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 116556286443604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 675621310113693716) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 85769960947740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1130534357481406472) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881943) (lf 7453340380972290916390) (lf 122610110881943) (lf 122610110881943)) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 7896044232040197341236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584825526706189451290) (lf 138004682096672) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1013431976714764496) (lf 3359103)) (node (node (lf 1286173) (lf 963870382527004726) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 666607513789169672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974931) (lf 1008906381418037302))) (node (node (node (lf 1597575) (lf 8264952078723155656732) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1053959967663243350) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 936831191234117654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326223)) (node (node (lf 385041) (lf 8633895976193365557292) (lf 385041) (lf 385041)) (node (lf 12550840499) (lf 1130485979774369812) (lf 12550840499) (lf 12550840499)) (node (lf 8120901719) (lf 8781623053369664536624) (lf 8120901719) (lf 8120901719)) (lf 3318163)) (node (node (lf 954862087519248530) (lf 954862083089530932) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11732412989545260630046) (lf 1130534359494672422) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1603345245797105700) (lf 1053928081825431559)) (node (node (lf 1302559) (lf 100063612026934) (lf 1302559) (lf 1302559)) (node (lf 1712265) (lf 747672307484590088) (lf 1712265) (lf 1712265)) (lf 1859763) (lf 112159246565452))) (node (node (node (lf 10000375941) (lf 837755299309240348) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 8053981274) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839167571) (lf 8781541974282720559126) (lf 5839167571) (lf 5839167571)) (lf 3244331)) (node (node (lf 1433759) (lf 963864884297777196) (lf 1433759) (lf 1433759)) (node (lf 134152566751380) (lf 1130507970141470742) (lf 134152566751380) (lf 134152566751380)) (lf 1558295504352788506) (lf 3457383)) (node (node (lf 188437) (lf 98962892341300) (lf 188437) (lf 188437)) (node (lf 5570601027) (lf 1130511271360757822) (lf 5570601027) (lf 5570601027)) (lf 131407411765419) (lf 837768496066019380)) (node (node (lf 6509830175) (lf 1053944574500438074) (lf 6509830175) (lf 6509830175)) (node (lf 129206509461699) (lf 7674728314962298044424) (lf 129206509461699) (lf 129206509461699)) (lf 974903) (lf 117654589980683))) (node (node (node (lf 1188959098322862084) (lf 8265105201110486532124) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 137998776573974) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 909835981346619424) (lf 121510599237781) (lf 121510599237781)) (lf 3309887)) (node (node (lf 11879456909) (lf 1053936878321745964) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220161174) (lf 1130512368456482842) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025162959) (lf 3252619)) (node (node (lf 50029859676187) (lf 1053941276368257076) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042086981) (lf 1130517869235929162) (lf 55531042086981) (lf 55531042086981)) (lf 7584210991) (lf 98965107032116)) (node (node (lf 8338730055520019054755) (lf 112158240014412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 7453160222693544607756) (lf 114912724082829) (lf 114912724082829)) (lf 7986864223) (lf 6845923339)))) (node (node (node (node (lf 548871) (lf 774704903854850076) (lf 548871) (lf 548871)) (node (lf 1368201) (lf 117654455795798) (lf 1368201) (lf 1368201)) (node (lf 7449731143) (lf 972858889278324756) (lf 7449731143) (lf 7449731143)) (lf 3383707)) (node (node (lf 112711552868493) (lf 7822230229749414133804) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 137998104789004) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 7969930279830390702118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424597)) (node (node (lf 5704491029) (lf 837768493582991412) (lf 5704491029) (lf 5704491029)) (node (lf 1126004372998013082) (lf 1130514568150859812) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1153045214430691536) (lf 3473791)) (node (node (lf 18143888187405) (lf 963870383869182006) (lf 18143888187405) (lf 18143888187405)) (node (lf 963883583311200390) (lf 675614713043927048) (lf 963883583311200390) (lf 963883583311200390)) (lf 13651122103079349665842) (lf 100064887095350))) (node (node (node (lf 1335443) (lf 810733702350274588) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 123152148201562) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716465226540220432) (lf 6272640665065582018582) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3391773)) (node (node (lf 81605370723245044590002182) (lf 837764095402262572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 1130496974890811412) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 7969930297422576746566) (lf 8120967257) (lf 8120967257)) (lf 3490145)) (node (node (lf 5838921751) (lf 8634031088580233429044) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 1130512369530224682) (lf 12819292335) (lf 12819292335)) (lf 65428391780423) (lf 810742500255236140)) (node (node (lf 6375612447) (lf 8633995063081749282874) (lf 6375612447) (lf 6375612447)) (node (lf 50033081294923) (lf 909801896485847048) (lf 50033081294923) (lf 50033081294923)) (lf 958565) (lf 112158239719435))) (node (node (node (lf 13221666949) (lf 837755300651417628) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672508940) (lf 123152819339360) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14430150867) (lf 8781623039076013375510) (lf 14430150867) (lf 14430150867)) (lf 3178801)) (node (node (lf 1187857) (lf 94564845830188) (lf 1187857) (lf 1187857)) (node (lf 4228309043) (lf 1130517865746268182) (lf 4228309043) (lf 4228309043)) (lf 15101304989) (lf 3457387)) (node (node (lf 188425) (lf 1008905279289163828) (lf 188425) (lf 188425)) (node (lf 6644392003) (lf 1130522266477199422) (lf 6644392003) (lf 6644392003)) (lf 9224444023324234301610) (lf 954862086377865268)) (node (node (lf 1335331) (lf 102262635282490) (lf 1335331) (lf 1335331)) (node (lf 1053954476615417994) (lf 7674755336560062316552) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577642678) (lf 6845841419))) (node (node (node (lf 106507) (lf 1008892085283848220) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 138001460928574) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 1071967769371164704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162439)) (node (node (lf 936845489248239752) (lf 7527091336166825705524) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 450613) (lf 1130534358689366042) (lf 450613) (lf 450613)) (lf 123160269275294) (lf 3449251)) (node (node (lf 50031738740763) (lf 8633913996089433210934) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931139) (lf 1130525566220091472) (lf 13758931139) (lf 13758931139)) (lf 16040935630) (lf 1053941275965161483)) (node (node (lf 12148056227) (lf 963886876006727764) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323533) (lf 7010456379322219577356) (lf 130306155323533) (lf 130306155323533)) (lf 210014640652382) (lf 128649974824971)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704905331245084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450121) (lf 117655797973078) (lf 1450121) (lf 1450121)) (node (lf 14966989007) (lf 8781623037976501747732) (lf 14966989007) (lf 14966989007)) (lf 3178765)) (node (node (lf 112711552966797) (lf 810742497637990444) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450157) (lf 1130500272888872972) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061472918) (lf 8781505956480817807402) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424599)) (node (node (lf 117108525670547) (lf 7896125296833490157620) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 1130500274633703462) (lf 4094124061) (lf 4094124061)) (lf 6778806339) (lf 774704900767711243)) (node (node (lf 10478020865789331144716) (lf 1008906378800791606) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564253833) (lf 7305586267904576503816) (lf 14564253833) (lf 14564253833)) (lf 2056439) (lf 102263910252602))) (node (node (node (lf 1089541) (lf 7896026204447548293148) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 6845923418) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 7674611229068567592982) (lf 123709085573325) (lf 123709085573325)) (lf 3277089)) (node (node (lf 1433745) (lf 837764096744439852) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 1130525562193559572) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 8781623067663315697738) (lf 15101272277) (lf 15101272277)) (lf 3391845)) (node (node (lf 118209782210711) (lf 8265105214304626065460) (lf 118209782210711) (lf 118209782210711)) (node (lf 1556656) (lf 1130525563669954602) (lf 1556656) (lf 1556656)) (lf 1925227) (lf 94564845453323)) (node (node (lf 6375858207) (lf 8265105217603160948794) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 6125057697579801018376) (lf 58829979607107) (lf 58829979607107)) (lf 2007221) (lf 116555078336523))) (node (node (node (lf 188423) (lf 918820093407363100) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 123153356292192) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 7969903251635556663322) (lf 14430134419) (lf 14430134419)) (lf 3473717)) (node (node (lf 5435957261) (lf 1008900881242652716) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 137999044313114) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3408241)) (node (node (lf 270357) (lf 1008905280631341108) (lf 270357) (lf 270357)) (node (lf 13624729795) (lf 1130517868833275972) (lf 13624729795) (lf 13624729795)) (lf 15906726061) (lf 1008905279020367879)) (node (node (lf 3422904355) (lf 8265096220299510841420) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 8191327221019652587528) (lf 44535388921869) (lf 44535388921869)) (lf 25502318652) (lf 9329115226))) (node (node (node (lf 1155211) (lf 1053928081826021404) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1130485978969063432) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 7969759141945038684196) (lf 52232775721031) (lf 52232775721031)) (lf 3342663)) (node (node (lf 3422773267) (lf 8264961099116549947444) (lf 3422773267) (lf 3422773267)) (node (lf 171531867439156) (lf 138000520839200) (lf 171531867439156) (lf 171531867439156)) (lf 53332690018385) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 7896161326730020814902) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295801989) (lf 1130534363252768862) (lf 14295801989) (lf 14295801989)) (lf 16040706222) (lf 98965375615028)) (node (node (lf 810742502000967812) (lf 1008922871475208276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132620) (lf 7969759128750899150860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2105569) (lf 9060679782)))) (node (node (node (node (lf 1335429) (lf 7527082315773431414812) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 1008923972329013334) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 747680004065984534) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 7527046286980976582794) (lf 7822239236948668891180) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 1130514566540247052) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 8781650071668893925418) (lf 66526426882133) (lf 66526426882133)) (lf 3440987)) (node (node (lf 117110136348821) (lf 8633995059783214399540) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 1130514568285077542) (lf 1564735) (lf 1564735)) (lf 15772442787) (lf 837755296490422279)) (node (node (lf 120956816408724) (lf 1008906380142968886) (lf 120956816408724) (lf 120956816408724)) (node (lf 14564237449) (lf 8191029983444245594120) (lf 14564237449) (lf 14564237449)) (lf 2056419) (lf 102263910432826))) (node (node (node (lf 4630683653) (lf 819740902141902876) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 128649974825050) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 8191210135125922136086) (lf 123709085556881) (lf 123709085556881)) (lf 3260711)) (node (node (lf 1695883) (lf 8265096202707324796972) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 1130493676490096662) (lf 3557072917) (lf 3557072917)) (lf 50033349713947) (lf 3539301)) (node (node (lf 963870386419851398) (lf 963869283820683316) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2097328) (lf 1130514568956166192) (lf 2097328) (lf 2097328)) (lf 1630363545429098570) (lf 819754097288069172)) (node (node (lf 12819095703) (lf 102262098313274) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 7453250292487068925960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147479) (lf 116557561659476))) (node (node (node (lf 1237127) (lf 954848889621086236) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 128650914381926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623812) (lf 909820588183601184) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3391803)) (node (node (lf 3288604689) (lf 94565517000748) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322663) (lf 1130496975293464602) (lf 135802505322663) (lf 135802505322663)) (lf 6510338127) (lf 3506545)) (node (node (lf 5972959241) (lf 98964100382772) (lf 5972959241) (lf 5972959241)) (node (lf 15235375299) (lf 1130517868967493702) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 98965107015732)) (node (node (lf 15235063971) (lf 112158239916108) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 7969660049559096819724) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2105581) (lf 123154631278688))) (node (node (node (lf 1155085) (lf 85769423994908) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 909801899371872264) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 8781623046772594769956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391821)) (node (node (lf 12013707411) (lf 819754095744565300) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 138002265882656) (lf 32439015923739) (lf 32439015923739)) (lf 1585320401457250336) (lf 3441021)) (node (node (lf 711654513434574986) (lf 954863183406465078) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687883331) (lf 7453115184498247565320) (lf 56630687883331) (lf 56630687883331)) (lf 202317723713584) (lf 963870384875814966)) (node (node (lf 10847144912193109417990) (lf 1053958868151599188) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 7674755338759085572108) (lf 5436465227) (lf 5436465227)) (lf 3227907) (lf 128652189565034))))) (node (node (node (node (node (lf 155653) (lf 6862963500321660567580) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 1053958868554301524) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 6051225691885624573972) (lf 6375989323) (lf 6375989323)) (lf 3350935)) (node (node (lf 81000834017446539126980612) (lf 6715425585324827770924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1130484879725854732) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 8191210143922015158310) (lf 119311441649815) (lf 119311441649815)) (lf 3293521)) (node (node (lf 1220629) (lf 837768492777685044) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1130494776941264932) (lf 105015911211163) (lf 105015911211163)) (lf 1153045214564942040) (lf 3383707)) (node (node (lf 18143888236565) (lf 963870382661222454) (lf 18143888236565) (lf 18143888236565)) (node (lf 13893165251) (lf 7453151213295266594824) (lf 13893165251) (lf 13893165251)) (lf 811091) (lf 100064618643510))) (node (node (node (lf 1204363) (lf 810733701544968220) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 117655798071382) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 972859988789952534) (lf 1712209) (lf 1712209)) (lf 3227927)) (node (node (lf 647185) (lf 819749697698054188) (lf 647185) (lf 647185)) (node (lf 12148170915) (lf 1130488178797658132) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 8781650074967428808752) (lf 66526963769429) (lf 66526963769429)) (lf 3375457)) (node (node (lf 954862087049461892) (lf 8265096207105371308084) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325111) (lf 1130500274902138922) (lf 12819325111) (lf 12819325111)) (lf 13134604253569890156580) (lf 85770967580700)) (node (node (lf 2214846491) (lf 1053942376416755766) (lf 2214846491) (lf 2214846491)) (node (lf 1777801) (lf 765686706262507528) (lf 1777801) (lf 1777801)) (lf 1728691) (lf 112157031759883))) (node (node (node (lf 11074117765) (lf 837755299443458076) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 123152148234336) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 7674755344256643710998) (lf 6107603027) (lf 6107603027)) (lf 3260715)) (node (node (lf 1695903) (lf 8265105209906579554348) (lf 1695903) (lf 1695903)) (node (lf 1098977826827436180) (lf 1130511268676403222) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 12765570287405265141786) (lf 3359083)) (node (node (lf 2214780937) (lf 1053941275965472820) (lf 2214780937) (lf 2214780937)) (node (lf 5033746499) (lf 1130512370872401982) (lf 5033746499) (lf 5033746499)) (lf 129207851638955) (lf 918833285130780679)) (node (node (lf 6509830173) (lf 102262635266106) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576194228418) (lf 7453376393276635529224) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7986798647) (lf 117656804786262))) (node (node (node (lf 1122437) (lf 963856089681149980) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 137999045009434) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 936859778536783904) (lf 119311307415701) (lf 119311307415701)) (lf 3547567)) (node (node (lf 14026940557) (lf 1053936878858616876) (lf 14026940557) (lf 14026940557)) (node (lf 1107986125593821334) (lf 1130514567479771162) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025162911) (lf 3375481)) (node (node (lf 32437539397651) (lf 1053941276905127988) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042021381) (lf 1130522267282505802) (lf 55531042021381) (lf 55531042021381)) (lf 7449960551) (lf 98962892029963)) (node (node (lf 1351717) (lf 8265105231896812109908) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 7674521151578461880332) (lf 112713566560397) (lf 112713566560397)) (lf 7986864191) (lf 9060614244)))) (node (node (node (node (lf 286739) (lf 774704904525938716) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 117654590013526) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 7969759133148945661972) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 95118293049477) (lf 7896017206044386557996) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1130493675819008012) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 8191327237512327004198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490133)) (node (node (lf 5704687637) (lf 837768494254080052) (lf 5704687637) (lf 5704687637)) (node (lf 1126002723126591642) (lf 1130525563267301412) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1859683) (lf 3506559)) (node (node (lf 33537319477269) (lf 100062269751350) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630405) (lf 6051207670890045292552) (lf 1630405) (lf 1630405)) (lf 2056437) (lf 100064618741814))) (node (node (node (lf 1597587) (lf 810733702887145500) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 1053965465221333082) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298487312) (lf 7453232285785140805654) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3440925)) (node (node (lf 1187979) (lf 837764095536480300) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 1130507970007253012) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 8191327255104513048646) (lf 123709622509781) (lf 123709622509781)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 954862084565925940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292319) (lf 1130514568553513002) (lf 12819292319) (lf 12819292319)) (lf 61029808136231) (lf 819749699241558060)) (node (node (lf 2080595991) (lf 918836586618650682) (lf 2080595991) (lf 2080595991)) (node (lf 50032947060803) (lf 936823494652723208) (lf 50032947060803) (lf 50032947060803)) (lf 958549) (lf 112159515148364))) (node (node (node (lf 13221798021) (lf 918820092602056732) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 123153356210272) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916739) (lf 738675003700281370) (lf 14295916739) (lf 14295916739)) (lf 3211569)) (node (node (lf 1140957193) (lf 1053936877918961708) (lf 1140957193) (lf 1140957193)) (node (lf 4228309031) (lf 1130522263792844822) (lf 4228309031) (lf 4228309031)) (lf 14832804045) (lf 3506539)) (node (node (lf 5972877321) (lf 1008905279423381556) (lf 5972877321) (lf 5972877321)) (node (lf 13624713411) (lf 1130525565012131902) (lf 13624713411) (lf 13624713411)) (lf 9224435015574619766954) (lf 963869285364187188)) (node (node (lf 2617548835) (lf 1053944574903140410) (lf 2617548835) (lf 2617548835)) (node (lf 1053955576127045770) (lf 7969903241739952013320) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1693419988264583256) (lf 9328967770))) (node (node (node (lf 221195) (lf 8634085118581622439964) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 138001997799494) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 999917870841004064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211591)) (node (node (lf 1204243) (lf 7822239241346715402292) (lf 1204243) (lf 1204243)) (node (lf 8120623157) (lf 137999715434528) (lf 8120623157) (lf 8120623157)) (lf 1008928926440472734) (lf 3473785)) (node (node (lf 85231410240267290920763402) (lf 837769593765707830) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 1130534362313244752) (lf 14295802051) (lf 14295802051)) (lf 16040935598) (lf 1053941278180196404)) (node (node (lf 12148121765) (lf 963886876543598676) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898132676) (lf 738667307118886924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 210014640652350) (lf 128652189450342)))) (node (node (node (node (lf 1106053) (lf 774704905868115996) (lf 1106053) (lf 1106053)) (node (lf 96768164659336) (lf 1008923970986836054) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040730831) (lf 693636808134836246) (lf 16040730831) (lf 16040730831)) (lf 3195149)) (node (node (lf 6346382602072256233604) (lf 810742497772208172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 1130507969470382092) (lf 11879686289) (lf 11879686289)) (node (lf 9076798001593970114710) (lf 7674728333653995716650) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490135)) (node (node (lf 117110136283283) (lf 8265060178308352278580) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074925) (lf 1130507971215212582) (lf 4094074925) (lf 4094074925)) (lf 6778806307) (lf 810733704162213916)) (node (node (lf 10478020867438799912972) (lf 1008906378935009334) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630345) (lf 7453160220494521352200) (lf 1630345) (lf 1630345)) (lf 2023651) (lf 1008908580441292858))) (node (node (node (lf 872488965) (lf 8264961085922410414108) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 128649974808666) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15101206735) (lf 7969759134248457289750) (lf 15101206735) (lf 15101206735)) (lf 3162407)) (node (node (lf 1695889) (lf 918828889500385324) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 1130534358286712852) (lf 3557187621) (lf 3557187621)) (node (lf 123159866687700) (lf 8781650089261079969866) (lf 123159866687700) (lf 123159866687700)) (lf 3424613)) (node (node (lf 819742003734659206) (lf 963869283015376948) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17181425840) (lf 1130534359763107882) (lf 17181425840) (lf 17181425840)) (lf 61030076801099) (lf 94567060602924)) (node (node (lf 10671579287) (lf 1008908577555562554) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 7305649318299359805448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023543) (lf 1053958870366240852))) (node (node (node (lf 319495) (lf 918820093944234012) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 8053899364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 8781650062872800903194) (lf 1744981) (lf 1744981)) (lf 3522869)) (node (node (lf 2214731785) (lf 1008900882047959084) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 1130493676758532122) (lf 105015642841255) (lf 105015642841255)) (lf 53332690034775) (lf 3441009)) (node (node (lf 172041) (lf 98962892423220) (lf 172041) (lf 172041)) (node (lf 14161600707) (lf 1130525565414785092) (lf 14161600707) (lf 14161600707)) (lf 15906480301) (lf 1008905281637974068)) (node (node (lf 6644129827) (lf 954875279242330188) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 666609712812425228) (lf 42336231399437) (lf 42336231399437)) (lf 2105595) (lf 123154362826848))) (node (node (node (lf 1269899) (lf 85769423978524) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1130488177992351752) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 7969786163542802956324) (lf 52232775720983) (lf 52232775720983)) (lf 3195211)) (node (node (lf 5570256915) (lf 819754094939258932) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 138001460477984) (lf 1531963) (lf 1531963)) (lf 53332689952801) (lf 3375485)) (node (node (lf 87421711769747) (lf 954863182601158710) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289221) (lf 5460866824533992112136) (lf 117111747289221) (lf 117111747289221)) (lf 131407344681134) (lf 837769595577647158)) (node (node (lf 1368103) (lf 1008922871609426004) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 7969786150348663422988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162371) (lf 8053899275)))) (node (node (node (node (lf 1597573) (lf 7822230220953321111580) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 117654590095446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 882787994900365334) (lf 14966972615) (lf 14966972615)) (lf 3211535)) (node (node (lf 7527046286980775231620) (lf 819749696221659180) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 1130517865075179532) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 7674728336952530599984) (lf 5973401685) (lf 5973401685)) (lf 3473755)) (node (node (lf 117110136283269) (lf 918833287546896436) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341815) (lf 1130517866820010022) (lf 4228341815) (lf 4228341815)) (lf 128658095751330) (lf 918820090991050759)) (node (node (lf 120956816408716) (lf 100062404050998) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613961) (lf 8781325793804024987656) (lf 1613961) (lf 1613961)) (lf 2056403) (lf 102263642062906))) (node (node (node (lf 4630814725) (lf 7527109337371195686940) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 7517028442) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 8781505945485701529622) (lf 15101206673) (lf 15101206673)) (lf 3309863)) (node (node (lf 1302663) (lf 954857685714108460) (lf 1302663) (lf 1302663)) (node (lf 93091568025196665124454420) (lf 1130494776001740822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1558297154224275530) (lf 3359079)) (node (node (lf 7896026205551422750854) (lf 963869284357554228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 1130517867491098672) (lf 1597507) (lf 1597507)) (lf 1630363545429098538) (lf 819754097556504628)) (node (node (lf 14966579351) (lf 102262635184186) (lf 14966579351) (lf 14966579351)) (node (lf 113813212455107) (lf 7453277314084833198088) (lf 113813212455107) (lf 113813212455107)) (lf 8121147447) (lf 117656804606038))) (node (node (node (lf 1368199) (lf 954848889755303964) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 8053981286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623764) (lf 909823886718533664) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3522875)) (node (node (lf 5436088337) (lf 94566053871660) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 1130500273828397082) (lf 135802505322647) (lf 135802505322647)) (lf 6510338079) (lf 3359091)) (node (node (lf 729121) (lf 1053941275965571124) (lf 729121) (lf 729121)) (node (lf 8338874188302428700867) (lf 1130522267014070342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584211051) (lf 98962757812235)) (node (node (lf 11476983971) (lf 1053954470105104460) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 5682272791614206427148) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2105565) (lf 123154362925152))) (node (node (node (lf 24740957888517) (lf 85769960865820) (lf 24740957888517) (lf 24740957888517)) (node (lf 12819243183) (lf 1103492968507588616) (lf 12819243183) (lf 12819243183)) (node (lf 119311441748119) (lf 7010528451209908797478) (lf 119311441748119) (lf 119311441748119)) (lf 3440973)) (node (node (lf 14161191059) (lf 819754096281436212) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455804051498) (lf 138002668584992) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1585320401054597152) (lf 3473789)) (node (node (lf 837756402579759242) (lf 8634031089679745056822) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12027664488512300269574) (lf 7674476113383164837896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1657386792661942320) (lf 100064618561590)) (node (node (lf 88859811120685952352403462) (lf 116555749556308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 7969903243938975268876) (lf 5436465223) (lf 5436465223)) (lf 3252619) (lf 9060679792))))) (node (node (node (node (node (lf 286725) (lf 7527046286976412385308) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 1053958869091172436) (lf 1368229) (lf 1368229)) (node (lf 7449731147) (lf 738671705165398036) (lf 7449731147) (lf 7449731147)) (lf 3449251)) (node (node (lf 95118293082253) (lf 6862999537914772619308) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1130485979237498892) (lf 12819226791) (lf 12819226791)) (node (lf 135804250415255) (lf 8781505954281794551846) (lf 135804250415255) (lf 135804250415255)) (lf 3375445)) (node (node (lf 3556941843) (lf 8264979113515059462196) (lf 3556941843) (lf 3556941843)) (node (lf 1126004372998078634) (lf 1130507971080994852) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1153045214564942032) (lf 3408255)) (node (node (lf 18143888236557) (lf 8634040096878999814198) (lf 18143888236557) (lf 18143888236557)) (node (lf 14430036163) (lf 7969660047360073564168) (lf 14430036163) (lf 14430036163)) (lf 811059) (lf 100064887078966))) (node (node (node (lf 1335435) (lf 810733701679185948) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 1053959968602800214) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 999881586956828694) (lf 62128917192781) (lf 62128917192781)) (lf 3195163)) (node (node (lf 385055) (lf 819749698234925100) (lf 385055) (lf 385055)) (node (lf 12148170899) (lf 137998641659924) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 7674755366246876266558) (lf 6510288981) (lf 6510288981)) (lf 3408225)) (node (node (lf 954862087519248516) (lf 954862083760619572) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325103) (lf 1130507971483648042) (lf 12819325103) (lf 12819325103)) (lf 1603345245796859940) (lf 85770967646236)) (node (node (lf 2214846487) (lf 100063612108854) (lf 2214846487) (lf 2214846487)) (node (lf 972891882010476680) (lf 882780298318970888) (lf 972891882010476680) (lf 972891882010476680)) (lf 9224480056518695862450) (lf 112159515000908))) (node (node (node (lf 13221601413) (lf 8633913981795782049820) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350181) (lf 1053965465221365856) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107619411) (lf 7969903249436533407766) (lf 6107619411) (lf 6107619411)) (lf 3309867)) (node (node (lf 1695919) (lf 963864886311043116) (lf 1695919) (lf 1695919)) (node (lf 134152566636692) (lf 1130512368188047382) (lf 134152566636692) (lf 134152566636692)) (lf 15101305045) (lf 3391851)) (node (node (lf 270359) (lf 98963563429940) (lf 270359) (lf 270359)) (node (lf 5570617411) (lf 1130514569895690302) (lf 5570617411) (lf 5570617411)) (lf 9224444023324234498250) (lf 918833285130780683)) (node (node (lf 6509830161) (lf 1053944574500454458) (lf 6509830161) (lf 6509830161)) (node (lf 927853687049044106) (lf 8191246156226359771144) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986667575) (lf 117656804851798))) (node (node (node (lf 1187977) (lf 85769423896604) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 137999716098084) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 972888576092618784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178821)) (node (node (lf 11879456905) (lf 94566053969964) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220062870) (lf 1130517866014703642) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123160269340878) (lf 3408249)) (node (node (lf 50029725442067) (lf 98964100481076) (lf 50029725442067) (lf 50029725442067)) (node (lf 11953868503918561476612) (lf 1130525565817438282) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7449960527) (lf 1053941275965161479)) (node (node (lf 55528894341157) (lf 963886875201421396) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871693) (lf 7969669056758351577100) (lf 130305886871693) (lf 130305886871693)) (lf 7986733119) (lf 9060679780)))) (node (node (node (node (lf 548883) (lf 774704904660156444) (lf 548883) (lf 548883)) (node (lf 1450149) (lf 1053959967663145046) (lf 1450149) (lf 1450149)) (node (lf 14027448523) (lf 7969786154746709934100) (lf 14027448523) (lf 14027448523)) (lf 3211529)) (node (node (lf 112710479093893) (lf 810742496966901804) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369121227842879504) (lf 1130494775330652172) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798002144061571222) (lf 8781623047872106397734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359063)) (node (node (lf 46732801187861) (lf 837768494790950964) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 1130534359360454692) (lf 4094124085) (lf 4094124085)) (lf 6913040483) (lf 9329115143)) (node (node (lf 10477894764999764770828) (lf 1053942375477100598) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1712327) (lf 6124994647185017716744) (lf 1712327) (lf 1712327)) (lf 2007267) (lf 100064618807350))) (node (node (node (lf 1597603) (lf 6863008536317934354460) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 123152819290202) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473473078771728) (lf 8191102048734865047574) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3490077)) (node (node (lf 1187975) (lf 8633913990591875072044) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 1130511268542185492) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 8781650087062056714310) (lf 14564384981) (lf 14564384981)) (lf 3539297)) (node (node (lf 100615985488019) (lf 954862085102796852) (lf 100615985488019) (lf 100615985488019)) (node (lf 860289795624386718) (lf 1130517867088445482) (lf 860289795624386718) (lf 860289795624386718)) (lf 13208400242012121219142) (lf 819749699509993516)) (node (node (lf 4228112411) (lf 954865383100809274) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 972852292208558088) (lf 58829979623499) (lf 58829979623499)) (lf 958517) (lf 116557293060180))) (node (node (node (lf 7231862348606289805445) (lf 918820092736274460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068316686594672459788) (lf 1053965465624068192) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14295916691) (lf 909811792090497050) (lf 14295916691) (lf 14295916691)) (lf 3391797)) (node (node (lf 2214731789) (lf 94565516918828) (lf 2214731789) (lf 2214731789)) (node (lf 4228309015) (lf 1130525562327777302) (lf 4228309015) (lf 4228309015)) (lf 14832803997) (lf 3285391)) (node (node (lf 729111) (lf 8634085131775761973300) (lf 729111) (lf 729111)) (node (lf 14161584323) (lf 1130534361105285182) (lf 14161584323) (lf 14161584323)) (lf 9224444022773874507946) (lf 963869285632622644)) (node (node (lf 2885984291) (lf 1053944575440011322) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 8191264170624869285896) (lf 1679437) (lf 1679437)) (lf 2056427) (lf 128651921014874))) (node (node (node (lf 352267) (lf 1008892085954936860) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 138002266234954) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 1071975465952673824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227975)) (node (node (lf 1812111379) (lf 7896026217641687826484) (lf 1812111379) (lf 1812111379)) (node (lf 991287) (lf 137999849668640) (lf 991287) (lf 991287)) (lf 122609909481630) (lf 3506553)) (node (node (lf 85232590831888008332066826) (lf 918834386387435574) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 1130534362850115672) (lf 117111747289283) (lf 117111747289283)) (lf 131407344681134) (lf 98963563118599)) (node (node (lf 11611185285) (lf 116555078385748) (lf 11611185285) (lf 11611185285)) (node (lf 8117504253868195217548) (lf 909804095509102604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 210014640521278) (lf 7517028363)))) (node (node (node (node (lf 1138821) (lf 6715425576528734748700) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1008923971121053782) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 6272586621870053474326) (lf 13893198023) (lf 13893198023)) (lf 3244301)) (node (node (lf 7526974222789667537028) (lf 810742498443296812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450129) (lf 1130511268005314572) (lf 1450129) (lf 1450129)) (node (lf 1777753) (lf 7969903260431649685546) (lf 1777753) (lf 1777753)) (lf 3359067)) (node (node (lf 99516339626117) (lf 918833286741590068) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 1130511269750145062) (lf 4094074909) (lf 4094074909)) (lf 7181492323) (lf 819740903148535836)) (node (node (lf 86322065875085) (lf 8634085132875273601078) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712325) (lf 7674521149379438624776) (lf 1712325) (lf 1712325)) (lf 2023635) (lf 102261426962443))) (node (node (node (lf 2483101701) (lf 8633895967397272535068) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 7517012058) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101206733) (lf 7969786155846221561878) (lf 15101206733) (lf 15101206733)) (lf 3211559)) (node (node (lf 1302667) (lf 918828890037256236) (lf 1302667) (lf 1302667)) (node (lf 4094074917) (lf 1130488178931875862) (lf 4094074917) (lf 4094074917)) (node (lf 52232909905947) (lf 8781650096957661364312) (lf 52232909905947) (lf 52232909905947)) (lf 3457381)) (node (node (lf 963857191810515078) (lf 963869283149594676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2097342) (lf 1130507971886301232) (lf 2097342) (lf 2097342)) (lf 61030076604459) (lf 94567060668460)) (node (node (lf 12819095707) (lf 102261427224634) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 7453232278088559411208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 991351) (lf 116556286296071))) (node (node (node (lf 581639) (lf 7896161312436369653788) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 128650914381924) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 909817289648668704) (lf 46734814781461) (lf 46734814781461)) (lf 3277113)) (node (node (lf 3288473609) (lf 1008900882584829996) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 1130494776270176282) (lf 105015642841239) (lf 105015642841239)) (lf 6510338139) (lf 3457393)) (node (node (lf 729109) (lf 1053941275965554740) (lf 729109) (lf 729109)) (node (lf 15235342531) (lf 1130534361507938372) (lf 15235342531) (lf 15235342531)) (lf 130307833036972) (lf 1008905279020367883)) (node (node (lf 11476967587) (lf 112158239834188) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 6051198665889813790732) (lf 44535388872717) (lf 44535388872717)) (lf 2056429) (lf 123154362843232))) (node (node (node (lf 1400971) (lf 85769960849436) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 137997836353544) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 7674728330355460833316) (lf 48934106488855) (lf 48934106488855)) (lf 3244363)) (node (node (lf 10134659219) (lf 819754095073476660) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 138001863180320) (lf 33539064422427) (lf 33539064422427)) (lf 1585320401457315920) (lf 3391869)) (node (node (lf 102815008792731) (lf 8265096208204882935862) (lf 102815008792731) (lf 102815008792731)) (node (lf 954875284410613892) (lf 5534653800828964536328) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856716849) (lf 954863185621057590)) (node (node (lf 10846928735012479320070) (lf 1008922872280514644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898083468) (lf 7674728317161321299980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3187075) (lf 9329115238)))) (node (node (node (node (lf 1204359) (lf 7896017197248293535772) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1053959967663226966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 891795194289324054) (lf 16040714439) (lf 16040714439)) (lf 3244303)) (node (node (lf 139271) (lf 8264961094718503436332) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 1130525561656688652) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 7969885249331675054128) (lf 66526963769431) (lf 66526963769431)) (lf 3490139)) (node (node (lf 810733704834072708) (lf 918833288083767348) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228341807) (lf 1130522264866586662) (lf 4228341807) (lf 4228341807)) (lf 55531981545509) (lf 918820090991050763)) (node (node (lf 990878240020267148) (lf 1053942375477182518) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1777873) (lf 7453178234893030866952) (lf 1777873) (lf 1777873)) (lf 2056371) (lf 102263910498362))) (node (node (node (lf 9463472261) (lf 7822257242551085383708) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350187) (lf 8053899354) (lf 33538393350187) (lf 33538393350187)) (node (lf 1008921229322190992) (lf 7453367393773962166294) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162411)) (node (node (lf 1433735) (lf 954857686519414828) (lf 1433735) (lf 1433735)) (node (lf 99517816152213) (lf 1130496975025029142) (lf 99517816152213) (lf 99517816152213)) (lf 1558297154224275482) (lf 3408231)) (node (node (lf 2214780949) (lf 1008905279020679220) (lf 2214780949) (lf 2214780949)) (node (lf 4765294659) (lf 1130522265537675312) (lf 4765294659) (lf 4765294659)) (lf 1630363545428901930) (lf 837768490630152199)) (node (node (lf 14966841503) (lf 1008908578629353530) (lf 14966841503) (lf 14966841503)) (node (lf 129206509478091) (lf 7453340364479616499720) (lf 129206509478091) (lf 129206509478091)) (lf 974951) (lf 1008923973335646294))) (node (node (node (lf 1630343) (lf 954848890426392604) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 128650914431082) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308434414017740820) (lf 909831583300042784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211583)) (node (node (lf 5436219409) (lf 1053936877919060012) (lf 5436219409) (lf 5436219409)) (node (lf 855784546461073558) (lf 1130507970409906202) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376087639) (lf 3391859)) (node (node (lf 729097) (lf 98963563528244) (lf 729097) (lf 729097)) (node (lf 1613893) (lf 1130525565549002822) (lf 1613893) (lf 1613893)) (lf 7584211047) (lf 98965375451188)) (node (node (lf 12013887651) (lf 112158239932492) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920055308) (lf 675616912067182604) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1941725) (lf 123154362990688))) (node (node (node (lf 42334217805837) (lf 1053928082228723740) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 1130514566271811592) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881991) (lf 7453250308979743342630) (lf 122610110881991) (lf 122610110881991)) (lf 3457357)) (node (node (lf 10403111059) (lf 7527109350565335220276) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 138003205521440) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123710025179345) (lf 3506557)) (node (node (lf 837755303000948874) (lf 954863184077553718) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12027736546106338197510) (lf 7969624018563054534664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 202317723467824) (lf 100064886997046)) (node (node (lf 12282290339) (lf 116556286427220) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 8191264172823892541452) (lf 6376005711) (lf 6376005711)) (lf 3260675) (lf 9329115248))))) (node (node (node (node (node (lf 548869) (lf 7822194192156302082076) (lf 548869) (lf 548869)) (node (lf 1450151) (lf 116556286525524) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 909808493555613716) (lf 6375989319) (lf 6375989319)) (lf 3482023)) (node (node (lf 112710479126669) (lf 7527082324569524437036) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 1130488178260787212) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 7674728331454972461094) (lf 122609976533143) (lf 122609976533143)) (lf 3391829)) (node (node (lf 3557007381) (lf 837768493448773684) (lf 3557007381) (lf 3557007381)) (node (lf 1126004372998078618) (lf 1130512369127571492) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1153045214564909264) (lf 3441023)) (node (node (lf 15944730714125) (lf 963870383332311094) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430101703) (lf 8781316786604770230280) (lf 14430101703) (lf 14430101703)) (lf 679987) (lf 100064618659894))) (node (node (node (lf 1597579) (lf 8633886960198017777692) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 117655798153302) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502292496) (lf 6125057705276382412822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277083)) (node (node (lf 647215) (lf 8264979109117012951084) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 1130493676355878932) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 8781650082664010203198) (lf 8120901717) (lf 8120901717)) (lf 3440993)) (node (node (lf 1237015) (lf 954862083894837300) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1130511270018580522) (lf 12819325087) (lf 12819325087)) (lf 56631493189671) (lf 85771236081692)) (node (node (lf 4228128799) (lf 918836585410691130) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 891787497707929608) (lf 1663051) (lf 1663051)) (lf 991349) (lf 112158239719431))) (node (node (node (lf 11074183301) (lf 837755300114546716) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 123153356193888) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 8191327228716233981974) (lf 6107586579) (lf 6107586579)) (lf 3522861)) (node (node (lf 7600842271574581133446) (lf 94564711612460) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 1130514567211335702) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 3441003)) (node (node (lf 5972959255) (lf 98964100300852) (lf 5972959255) (lf 5972959255)) (node (lf 5570650179) (lf 1130517868430622782) (lf 5570650179) (lf 5570650179)) (lf 9224444023324234498218) (lf 954862082686615559)) (node (node (lf 10625756950164884652048) (lf 102262098411578) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053955576194228362) (lf 8781541966586139164680) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16577650871) (lf 123154362794074))) (node (node (node (lf 1138699) (lf 1008892085149630492) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 137999850315814) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 999910174259494944) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195205)) (node (node (lf 14027202705) (lf 6863008549512073887796) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 1130525562596212762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123160269340830) (lf 3424633)) (node (node (lf 50031738724379) (lf 837769592289312822) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940561512599404548) (lf 1130534361910591562) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7449960495) (lf 1053941277911760948)) (node (node (lf 11611185315) (lf 963886875335639124) (lf 11611185315) (lf 11611185315)) (node (lf 114912724033677) (lf 6051225687487578062860) (lf 114912724033677) (lf 114912724033677)) (lf 7449862207) (lf 9329115236)))) (node (node (node (node (lf 548899) (lf 8633850931400998748188) (lf 548899) (lf 548899)) (node (lf 1351817) (lf 117655261102166) (lf 1351817) (lf 1351817)) (node (lf 14027448519) (lf 8781541973183208931348) (lf 14027448519) (lf 14027448519)) (lf 3227913)) (node (node (lf 112711552835717) (lf 8264952087519248678956) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450159) (lf 1130496974353940492) (lf 1450159) (lf 1450159)) (node (lf 9076770979996205891734) (lf 7969786166841337839658) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408215)) (node (node (lf 99516339626131) (lf 7822338320538517733428) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124077) (lf 1130496976098770982) (lf 4094124077) (lf 4094124077)) (lf 7181475939) (lf 774704900767711239)) (node (node (lf 10478020867438799962132) (lf 100063611928630) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1777863) (lf 7231799291609604079624) (lf 1777863) (lf 1777863)) (lf 2007219) (lf 100064887242806))) (node (node (node (lf 7158066364012550996100) (lf 7822239228152575868956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 123153356161114) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448525) (lf 8781397859094644441110) (lf 14027448525) (lf 14027448525)) (lf 3522845)) (node (node (lf 1302673) (lf 837764096207568940) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 1130512368053829652) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 8191327257303536304202) (lf 15101272279) (lf 15101272279)) (lf 3375461)) (node (node (lf 118209782145171) (lf 963869282344288308) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248542897) (lf 1130522265135022122) (lf 17248542897) (lf 17248542897)) (lf 13208400242012121219110) (lf 837764098019508268)) (node (node (lf 6375596059) (lf 954865383637680186) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 999873890375434248) (lf 58829979639883) (lf 58829979639883)) (lf 2007253) (lf 116557561495636))) (node (node (node (lf 73735) (lf 8633995046589074866204) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1053965466160939104) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 7674755346455666966554) (lf 14430134467) (lf 14430134467)) (lf 3424565)) (node (node (lf 3288473613) (lf 94566053789740) (lf 3288473613) (lf 3288473613)) (node (lf 3691307031) (lf 1130534358420930582) (lf 3691307031) (lf 3691307031)) (lf 14832738461) (lf 3375473)) (node (node (lf 2214764553) (lf 1008905280094470196) (lf 2214764553) (lf 2214764553)) (node (lf 15235326147) (lf 1130512371275055172) (lf 15235326147) (lf 15235326147)) (lf 15906726093) (lf 98965375369268)) (node (node (lf 2886000675) (lf 102262635364410) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 8781559980984648679432) (lf 44535388921925) (lf 44535388921925)) (lf 2056379) (lf 128652189450330))) (node (node (node (lf 614411) (lf 1008892086491807772) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 138004682154094) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 7453232293481722200100) (lf 1761367) (lf 1761367)) (lf 3293511)) (node (node (lf 1812127763) (lf 819754094268170292) (lf 1812127763) (lf 1812127763)) (node (lf 991285) (lf 138000118136864) (lf 991285) (lf 991285)) (lf 1843297) (lf 3187075)) (node (node (lf 85232590957989897477251082) (lf 918834387595395126) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295867589) (lf 1071978764957499486) (lf 14295867589) (lf 14295867589)) (lf 131407344681134) (lf 98965107179572)) (node (node (lf 12148056197) (lf 116556286345300) (lf 12148056197) (lf 12148056197)) (node (lf 8707800064226900869260) (lf 7969732107153134878732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 210014103650366) (lf 9329049702)))) (node (node (node (node (lf 1204357) (lf 6862999529118679597084) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 1008923971792142422) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 738672804677025814) (lf 14966972619) (lf 14966972619)) (lf 3293453)) (node (node (lf 7527046280383705464964) (lf 810742498980167724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1130512367516958732) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 8781623050071129653290) (lf 53332287348821) (lf 53332287348821)) (lf 3391835)) (node (node (lf 117108525670533) (lf 918833286875807796) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 1130512369261789222) (lf 4094009373) (lf 4094009373)) (lf 15772442819) (lf 819740903416971292)) (node (node (lf 86321998758028) (lf 1008906379606097974) (lf 86321998758028) (lf 86321998758028)) (node (lf 1777861) (lf 7969669054559328321544) (lf 1777861) (lf 1777861)) (lf 2023603) (lf 1053944576715079738))) (node (node (node (lf 4630585349) (lf 819740901605031964) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 8053882970) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432081) (lf 7453340372176197894166) (lf 14027432081) (lf 14027432081)) (lf 3227943)) (node (node (lf 1433739) (lf 7896161321232462676012) (lf 1433739) (lf 1433739)) (node (lf 4094074901) (lf 137998775877654) (lf 4094074901) (lf 4094074901)) (lf 52232909840411) (lf 3506533)) (node (node (lf 963870385950048390) (lf 8634040095779488186420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17181425840) (lf 1130512369932877872) (lf 17181425840) (lf 17181425840)) (lf 58830516477995) (lf 94567329103916)) (node (node (lf 14966579355) (lf 1053944574500356154) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385855918090) (lf 8781397851398063046664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8121147495) (lf 116556286296075))) (node (node (node (lf 1122439) (lf 8265096193911231774748) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 8053981284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 909818389160312864) (lf 48933972254741) (lf 48933972254741)) (lf 3359035)) (node (node (lf 5435957257) (lf 1053936877919043628) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 765696606900404250) (lf 105015642742935) (lf 105015642742935)) (lf 6510338135) (lf 3482023)) (node (node (lf 270345) (lf 98963563511860) (lf 270345) (lf 270345)) (node (lf 14161633475) (lf 1130514570432561222) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 98962757812231)) (node (node (lf 12013838499) (lf 1008918474770874444) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 7453151215494289850380) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2056413) (lf 123152148201483))) (node (node (node (lf 1663115) (lf 1053928081826037788) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1130507969201946632) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8191327236412815376420) (lf 52232641372183) (lf 52232641372183)) (lf 3375437)) (node (node (lf 10403094675) (lf 8633895980591412068404) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 138001997414432) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457315872) (lf 3416479)) (node (node (lf 102814874558611) (lf 954863183272247350) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (lf 202317723713616) (lf 954863185889493046)) (node (node (lf 10847144907794593103878) (lf 1008922872817385556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 7453376395475658784780) (lf 1695823) (lf 1695823)) (lf 3195139) (lf 128651921129578)))) (node (node (node (node (lf 1335431) (lf 810733700873879580) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 117655798054998) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 909809593067241494) (lf 16040845519) (lf 16040845519)) (lf 3293455)) (node (node (lf 253969) (lf 819749696892747820) (lf 253969) (lf 253969)) (node (lf 12282405043) (lf 1130534357749841932) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 7969903263730184568880) (lf 6510288983) (lf 6510288983)) (lf 3277151)) (node (node (lf 954848892909928580) (lf 7896161325630509187124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341791) (lf 1130525563401519142) (lf 4228341791) (lf 4228341791)) (lf 1603345245797105732) (lf 85768752300043)) (node (node (lf 120956816359564) (lf 100063612010550) (lf 120956816359564) (lf 120956816359564)) (node (lf 14564335753) (lf 738665108095631368) (lf 14564335753) (lf 14564335753)) (lf 1859795) (lf 112159246549068))) (node (node (node (lf 10000343173) (lf 8264979100320919928860) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 128650914381914) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7674728322658879438870) (lf 1728595) (lf 1728595)) (lf 3195179)) (node (node (lf 1695879) (lf 954857687056285740) (lf 1695879) (lf 1695879)) (node (lf 134152566751396) (lf 1130500273559961622) (lf 134152566751396) (lf 134152566751396)) (lf 1558297154224209946) (lf 3424615)) (node (node (lf 1543675913) (lf 98962758123572) (lf 1543675913) (lf 1543675913)) (node (lf 5033730115) (lf 1130534360165761072) (lf 5033730115) (lf 5033730115)) (lf 1630361895557480490) (lf 837768490630152203)) (node (node (lf 999903581552459926) (lf 1008908579166224442) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 129206375243971) (lf 7453367386077380771848) (lf 129206375243971) (lf 129206375243971)) (lf 974935) (lf 117656804704342))) (node (node (node (lf 1122313) (lf 954848890963263516) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 137998105485324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486509076) (lf 909834881834975264) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3277119)) (node (node (lf 9731940489) (lf 94566053888044) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161190) (lf 1130511268944838682) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 105784551419033653416149022) (lf 3424627)) (node (node (lf 1269787) (lf 98964100399156) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 1130534361642156102) (lf 55530505150531) (lf 55530505150531)) (lf 7584211023) (lf 98962892029959)) (node (node (lf 15235113123) (lf 1053954471044661324) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 7231799293808627335180) (lf 114912724082885) (lf 114912724082885)) (lf 1153058959936815324) (lf 123154631426144))) (node (node (node (lf 80999653353768227677749252) (lf 1053928082765594652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1130522262853320712) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 7969786164642314584102) (lf 135804653084887) (lf 135804653084887)) (lf 3178833)) (node (node (lf 14161207443) (lf 7822257255745224917044) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455803985946) (lf 138003608223776) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 9445746397716005191888) (lf 3539325)) (node (node (lf 837756402512576650) (lf 954863184614424630) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12027736550504854511622) (lf 5534689829625983565832) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 974947) (lf 1008906381149601846)) (node (node (lf 12282355879) (lf 1053958868151615572) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 8781650055176219508748) (lf 7449747535) (lf 7449747535)) (lf 3293443) (lf 6641602571436743295004))))))
set_option maxRecDepth 524288 in
private def p24317 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc03042ff8ba60cca10bc31902f90706106833282fb174c19a413d861e0bf417f829d0536085c11c8d7b027a343c539817d150e090c11f8ad304162b6a0bec071007a037c04b83cd00ae33fc03685cf02fa2ad40dc832d018e0b5c1fb842f15aa2b940298d150c761a8430f868315a2036c05481c1084d05f60a28ad0827b2b7453b817f158235fc549817d155604f45794d7f848608fc582820b166935ee6bd8add15e605fc6bec143158105fe0d9817e82fb01cc2e780f7032a05f26bdcd0f1af3055c5684d0f9a1e162c2ce85cd19fa0a3c16089610ad6256c6bbc55d01c935d614e831b05f92a960a1813f827e2a92380c7030e0233ca571cad90a6a2b8a6b9c8cf09ba23126b8c5cd0ae535be20980c6800b00140304d49883e13a2698c0df1a91343e07b8d30954702bc05a8d0e950735bc5518a8303062a1a551c189030a2a8a6b7caa515a2061c5444d6d8b9a15aa0d5c1ab156a068c55b41a583422bbc0d181a515b205fc55e4d6b8b9a2cac20a8b289ad317341e383e1079a00cc0404d6780a634540fc852b1651188e0548d371a29183e370860e8257173420284091632105458b405180a202a4311812a9acb1c0c32b4d3381860cb21f0c5cd00ee10541e38a9707c22d622fac21d0c7a17d469941ab834a06ac5684d63963214ac5ab4d3b9a76020a6b0c5cd15aa2b8c295841515c133062c485d119821b6a6afc5ed1abb174466087009ab732ec3574d5996b2350c5b44d578086024a6aac6f10c7d34de69b86369a87106c6a14d538346061405480810c321bbc3084d4980e200f40494d2b8b9e17342ad89c490f3173c51d89c702ce21e2338c40d1a551886202840916ad18063108d490c7634b43008a7d0cde351a310c5cf0b9a2b5458c85350686271451c837d02d2180e33880a90c061882696c6330c7617d4300860b0cde34b22fdc5fb0c3a02a26a8c0a90c3218742fa85fb0c1619b4696cd2d00c1353e054837d0c3a1b84336425384a608ca6a6c63b0d4219ba6a5c1c9046d35260e781f69a8f0d0c1be4d2b80e217346954d458a560df26a1c48709d9350629a8343096e0ee20bfc07302fd34fe20a8b5c9a7b01fc1468d3b8c2634e6378864a8c47188c69bc6e10c3934b6003837c9a5314d45634d1b80d601b456c4aa780e206040c1809300822a9a313c6cd0c4d03962ea85cf0b9a039469480711a5a346c1428d3704b2076c11b4d3785220392693c1cd00da0f9c1f08b5516ce00ec19f80109a37346c0728d2705222cfa693cd2d164234a403880e5047217542e785cd051609641408237005234c4574806b1a4e34dc06c8b009a4f173c14085cd1a5201c411b801f1a4e0fdc68680c7037a2dc269bc26500a6344a69ac239051934ce324828c9a5b34a4072825519f934a607282910baa173c2e6825b04be01d414081d5046d349e072829319f933361e685cd082a0f8c1f08b5f16aa2dac02a83fb067a2a045b8841709d213b4277846f19993466377866895030fec02a81af0152186430e85f50bf619fc336842709a60dea072cb0101ca06e469a40e59a3a2ccc6998d2905ae2c8413581cf00a60b1c5808d191a1201b40a8815b02ae2acc5b68a8101ea04d42408b711a1a039469680a91a4e187a072c5d301c934b65808d09019a034c06d80d9153e2a045b58b3f00e200f413d8d2c9a6b0514567417b80e605ea688cd11030a01c454f4d338ba6173c196827b067134262ce859100b2016c1718d089a6306d46814d2f81b2344a68ec5cf0b9a01d468e4d2d818e10bc04b4d2b87c20f1a694cacf028a2c02693c1f51a4b180431d4d23850a0b8a690c7050d8b1bdc3624d1f8c7602a4300861e82ff173c0bf4d1d850208ca68dcb011a3306842e781a3034a2ba45678d1780e605fa68ac1cf03e905fe07e817e9a270a3405486490dde1862688c181030606145598a9f1a1f01040494d0d8b9a101c2018d0b96be10545b34d098b9e02ec05e832c8dab15e4303c6070da9039607283389a0f16d42f58d05997a172a681c5cf1a0301cc0bf4cff84f633f62e9833899f716bc1b784cb08c933262678cc899f30a5419c4cf7838613da67ac167031d33ce2da85ec8c9b1bdc3264cf18b620a7c160464f8b8217b20ecc5d103b2193a36fc6df0b1118ae31586898dd21a2234ac7030d2933be34a87030dc533b6342868d8e061a32675c6e90c9d339e014802b0a353326043819a8c13171424f812908f116662cc858d19911816140822e8683174437986f90c12181434a86bb0d6612ec28f85210b020d0401d852f0396339a674c27f0461339e22184470be70d9400886650dde17ca672c5e90aee1c0438186ce99c713d437386e90d4d1246183830b00ea0754140823086a30d44248441580ee10541a883ca99c316c415f430b8b9e0c2a66fc0af016613a266ec2a1057d336e05c80bf005d33662d4852519af174435981d98dd21be20ebc1d703b2169266ac4c707e1334e2c9859f091913e626a84f899a303d408f4ccf898e0fd2666c37b084e332e33486ef0cfd139e13e8570892301dc20a83c4891712442ca848a89cb139c06184e49993133c2ef4cc7875a331625d8cc38ba21a54660c7030de532fe0ed822e8d631b9421dc6f70d6110ce219843b018d32f63718cbb8e061c0265cc44b089a00ba65bc1db04fe08022e5c5a70b95) (q (ReplayFast.packedGroup 6 0x1bbc3058cfd015e080c0308003006600d40b58aeb154e2a2a571c04f16a500c6027803100c104f62018a6302fa04f45718ae89b4f14d41dc4da58bce2d9a6c0c40314c636026d1c40314c62bbc2f38b311b0306ec6a9c14315792c9e2f38b308ccb09b46c043df9b4235ec0be840314c6346c0d080c3016a013c2e683c707960f7c33883cd0cca2ccc593827516a72ad405446658676006c0158da11af605f42018a631a360684027826d01521994573cab50bce2d5255ac6190dde182c02786828ccb05f42018a631a3636840d0804f04da02a430c86ef0cca18442eb819b156a2bd4544803706ca0204229811f15052ad61368da102fa100c5318d1b009e2ad40dd8ae716a6354c54e4ab584da36840be840314c6346c027814315862a1455a8d53806e354a6d0cd7b0812101c5b881bb1b3b2c040a18ace9b370c5c66043b184da0bdc006800f02e20ec41104d51809e35426ccc41516c9085e2018a63164a05f468d80c3016a013c2e68035039a004410e833b0a6a085a310c62116be10045b34d61969606ec5604b158ce22d12568c1cf14fd26ce17b89b28ae710545a1440381861734060856f080606e42b986178c2e09cc13a8b128c2f2c841388b4c8ae715cc0ab8b008ae72b4420181b90ae605f42e68617163e2d2c5738b1516620bdc6b08405081234fe69f8b649ac32c5459881cf02fa2b9c03581a1018602d402785cd0152186c30e86f10dc218fc33682210a6a2d9420a83cb16ba0cec6a24b1582fa2b9c03581a10186030405a804f0b9a173c11b802d03aa0f2c5858b65006a10146c44617880606e42e9833708162b440be81a1018602d402785cd162a04f46cc8d1b15b22b8c0548535082a0f2c30e8d610c2e2b826ccc17d034203040278251150e01a40198d898152347e30c86ef0c16018258ac40303722c542f38af2962b102c56881a1009e01ac0548b150c321bbc30884030372179c03580c1016a17342e78b250466094411c8d8915252c562058ad10342013c03580a90c3a1b84336861b0de219cc30c86ef0c22100c0dc80c3016a173468f8415078e0f2c1e6833b1b320d2c21186711b362c546ce8a97030a35a258ac06b162a2a3401b8185010136760278d449b37013c6cd4d99816a030c2e684030372102c0d0804f00d602a430d86f10ce6347c1e5833b082a1874370866d1b32366e5768d4515ed366620185cd016a030c0dc840b0342013c03580a90c361bc43398d1f078e0f3430c86ef0cfe179c5a384f3084d347e035840b0b9a173c2f38a69168a12dc687c535136e0ee417a82f90bc23662530c5cd0b9e29845794ad1880606e42b9817d018217342e780d301aa032c06b8ad115e62bfc5808af115122bec128867115de298657c82f70a6a12dc4db44038ae605240be81a1018202d402785cd0b9e2ad455d8acd00d636742018a61157a08dc0168d7b159e09cc68f8a7f01aa032c6878abe9a3f030c05d85910b3614ac5628389071e123253fcd1f03ed29860a480c3018217346cd8149157609ac2b98acd080605f455a806b14c2068402785cd0b9e29fc56384b70a6a26dc2f082f505f22adc06980a90c361bc433983b91b330d1c1a48cc094ff367406180b5009e173420a83cb158a0cec295837d0cde1a8431d81f68c2f0cec53f4573829206ec55d8d9d02fa2ad403581bd158209c455b80d30342030c060804f0b9a185c0fb8da10ae62afc567852b158a105456384050152186430d86ef0de2184431f8d99157a0bdc29a82209b43174c6cfc28b066d367606080b50b9a173c0e481cf046e2af230bc1bd0ba60cdc0dd8149156e034c0be8ab500d62aec0de8ac104e20684027863b0d42187c05486370dc2190430b80c3018217346cc8abd039e0bdc11085651b3715cc5674d9982fa06ec55a806b156e034c06080b50b9a173c1198251047236245424d778b9a10142048d769b2f0c6417f4d958a6a2c926c9c1bd15e51b7637b86dd0b1136460e782f71b1f08e410d4d8d85ee0c826c5c46f09de13926c4c033030a01fa6c3cb33049e2c320bec1b502f9361606180c10b9a10142b98b709b0714d45b24d8184ea2cca6bfc4f3085935ee06180c11ae134362058d0c9a6f34dc0fc4d7795f2105457b465f8d9a197a6abcaef049e2baa687c2511509100e2e68403080e2b1c20a8ac495bb2b74574424f83aa093a681c66d06f52bf602c81bb090204d256ec2f71665094603885cd0b9e09441194a6380ea1912127c5cd0b9e01d41278234828f051c5314adb85ee05aa307c60f0c292b2e22284d309792a96036821a8cb309dc11b46458b9a173c322417f8dee19620a7cd0301ee05fc5528aa1029e2ada53fc6e10cda0df253bc07101c209546ab464583b609fc11b45ff8c8a004435085fe94eb2b342f38ace94e3174437286f70de9051e0a38ab702b229c20a3c14b028e29d2531cacb15fa050c53f48e186860dea46ec7050d2f1bdc34b46e78dd21b9a343c61f0151195e37b8686842f0f2c5a2413d99fa04f42e6817d19fe0a44470856b1aee237209ec5cd0b9e04f40be8cff139627142b58d76827b16742c88217027a05fc53b82e3040e33f209ec13d0cae1c0c379830f14c52b562df84d70bd9298e53185d0842f085c56e817f158205145794ad3968a10145a64a778b9e33fc539c1b5065904f610b813c8d07) (ReplayFast.packedGroup 6 0x346c0d080af009e1734054861b0de2189431f8673155e2a5420a8aa901de05c417b814315e52aa65608ac70762369a54acb4305ee2a52541ca77076f100c53180c3018235ec1db83a903722b0a1dbcd7b080633f409f8ab1014e05f45318d1b0342013c0548aa90c361bc4339863f0c4a346c0d085cd076e05bc0b6800d15060bdc5a18b4d082a369c5a243b7834202bc05a85cd03022a0c5578acd16862bcc20a8183030a2d145558a930a6a01041db83cd01292b362e685cf05ee2a544db84151567179c6c14aaf96022d3468882f7047205c4005821a95072a0c5924aad8bce2cca506cacd096e2b1a12acb5f0bce2d72053c403018603042e68a0d037a06ec1d480a7150a10546b88aa102860952550cacf080a2b1a542c1bb15590ea61d4826d04de35c45a643a994c62c946b88664814f029c50681bb037a04fc0be840314c6346c0d080c30182013c2e680a90c361bc4312863f075210546b88a77150a05ac00580ef044234a45674a85941a29dc0de84d105ee2aca53bc40314c6360457743a9958a2ca45a180ef15b5029e50681bb14ee35ec05382559aee2c02053c40314c604fc5428cfd02fa346c06180af009e061405383ff080a0f8456c40a7830a029c0b281670b9a173c1ef8d11153e0fe41d783a9047209545b589a9043e2c3469386410dc217e2542cd6b080a2cca53bca0d037a100c5318d7b14ee199456f4a77941a06ec6bd8167030204fc67e817d0806298c68d81a1015e02d402785cd0152186c37886250c7e19cc5718a95082a29dc5808d9315f20ec429a83b5043e0f3403e823901322a2253bc167030206ec67e817d0806298c68d8183030a050c5508a8514ee363a54ac18115ee060c0c28aaf152e29dc5518a95160d2b8e2018a63156928365068ae3159a050c57f4ae3941a173425b8aad082a2b7657c8ad982862b1a556c13f15ee050c5624a0d880604fc5588a6302c605f468d81a1009e17340dc821705ee09b40548aad0c361bc4312863f1af605ac0058221141a2d745b884151b05283609f8a0c9563030c06085cd1ae234345ae8d851b312ab60c0840314c604fc0b181b9042e09b417b817d1a36068402785cd0152186c378863f1af62ab45ae8b7115fe10540c1818516ca2ac454e8535154608e410f4aad842e283625b85e707bf173468542178b9a2d0c5a58415096e2d120b1cd6b096e2cc209fc17d0806298c68d81a1009e35ec6d0813f15d22b641ef826f015104fe09f8d7b0806298c2e685cf02c62ab44db8a0d037a2c945a682170a6a2d12506c1630b9a173c55689b7141a35ec0be81bf01ca159e2b189b482c7058c506813f1b4235ec0be840314c6346c0d0804f155a2b740548ae306ee16442e6859b092606fc2b380e495bb28340be840314c6346c0d0861b0de218940b680ef02ae2ada556ca0d027e36846bd817d0806298c68d81a1009e2ab40548add15c706f456fcb2504de2d3256ec40314c605f40df8ac381ca09bc55acd5315dd2ab609f8aad09a206f4559cd9302863582556ca0d154e050c50680c3016a173456684b7158e0f2c55a834b1585283609f8da11af605f42018a631a3606840278127037235845928b4d04de02a430d86f10ce6085c6a08b44842f05f42018a631a3636840d0804f027e35ec5a68b2504de02a406180b50b9a0f2c55a834b1681058e0b182168acf09bc55e8b3108ee159c5064217842e2aa60dc8157154f052455b4217830204fc6d08d7b19fa05f42018a631a3606840278b25169a2bcc1378183030a02a45558a930c3629dc55186f1160a08e42fb863f042d04fe6d08d7b02fa100c5318d1b0342013c33280a9027e0f7a53acd1b154e05c40778a74954f2b7417b8b2695072c9c59943df9af605f406180b50b9a04f41e58ab506962b7a09fc40314c635ec6d1813f02fa100c5318d1b1b4206840278d7b0cca02a430d86f10c7e189417b83df02d50afe1e683c6827f05f42018a631a3636840d0804f1af61994054861b0de218fc31280af016a060409f82bf1506162c17b8ae302e2002c076821b155a08e402280928b172bbc0c18aa8857f04fc0be840314c6346c6d081a1009e35ec33280a90c361bc431f8625057e0bdc0b883df8016086c11c8aa6857f06041ef817d0806298c68d8da10342013c6bd866501521864377867f015e02d45968aef030a2a3c0208095079a070c213413f8806298c0be8d1b1af619946d081a1009e02a430d86f10c7e059c67e8da90b16060415f81bb156636ac09f8ab69b57060c0a18aa0956705f42018a631a36363c0a18a8915de2acc5754d8f957a2a1455c8ab395462a560e68d8e8b1706145778aeb039a090c10d42bf99fa35ec0be8da903020c640df8dab0306061415f8ab30bce2ac215fc58b0b3a03d454a82bf02392a562018a631af619946d0817d1a360684024804115c62a526d5c40314c635ec33283191b4205f468d81a1018602d42e68b0115de2bfc5718a6115ea0d2c1e54da98406100a1efc40314c635ec1ef8da39b462cca5a9c03500c10f7e6bd83df027a05f42018a631a3636840d0804f0cca02a430d86f10c7e0bdc6d4821b04722d4a6d4cd7b02fa100c5318d1b1b420684027866501521864377860b00092d4e6bd83df027a0bdc553c17d0806298c68d8da10342013c6bd86650152186c37886250c32))) (q (ReplayFast.packedGroup 6 0x13c2e680a90c3a1b84336817d11c217fc59448e1883e13b423781ad00d6350c5308b0f13962af20bec0a7083e13b4237804f11c22cac53b817c9523107c13ec5cd04fa15ba4e5c0ef05a2014231dc52b14fd188e2e685cf0aea158c4e5461f8aba272a21bc52b1389094613b8250827f04fc0ab8afe87c701ac053804f0b9e09ec1968aff058e068c31143b780d6029c02785cd0b9e01d43228281163e08dc196827303920b1c0fa863b0d42187c05483ab83462bfa15fc5331981085e566807f0756058e0b28010827f2b0c053813f02c6085c15f83e301a6032c06b83b7050a21e467e43e399fa2b0c686806b035e058c09f8217057e1784137804f01521874370866d0c321bbc33f80a704f22ab40ab8878857f06bc03583e304f22b6c1f18279057d0f8e56c826d07c60afe2f382be885710dc06342bf9a1a09b402780a90c3a1b8433686190dde19fc30885cd082a2d7c59f842b00ee17341f38b6b047e103415f8acc87c7179c05384b71a1a013c054861d0dc219b430c86ef0cfe173420a8b5f08562daa10bc13f15860f8c55a821701aa032c06b83b704f62a4210bcac3027e0f8c55a80770b9a03141e5833b04c234340d7806b009e02a430e86e10cda33fc56185e1009e085c6a28b12956b01dc2e680c507960cec13084151a1a06bc035804f156a02a456cc0cb01ae179c1f34ab58bce1874370866d1a1a013c5af84dd06f50f8e09f80a707c6034c06a80d7152221e625b8afa87c733f45618d0d00d606bc0b183e30bc209bc02780a90c3a1b8431b866d0c321bbc33f85cd027e105405384b710f22ab62e6841508562aae0ab8af690f321e45ac4a9982ae2bb2542c2c7065912de03b85cd096d21e613780a7009e173c58d8b47039e14ac19682c703f50f8e561813f02c606bc03582f70bce0f8c06580d707cd0f8e59081cf04da173403b8d0d009e02a430c861b0c3a1bbc37886e10c1619fc31f866d043621e459f8683047e0d2c54f83e3079121e62e6841516be01dc68680a708562dac25bc40d01ce2a141e5442b809e01dc2e684dd09aa0dec213833b079a0f220b1c0a70b9e12dc0b18a63164a0a141d4c32d05ae2ad20b1cac3096e178468681af00d6058c1d48261050209dc10b8b13166a14ac06a8d508753058c56184b70bc204fc03b85cd0b9e0ea4119842b04d209cc1488b108857173403b85cf046e00b41e483cd079610341198239082a34340d7806b009e02a430c86ef0c2219fc5668a99012213542fd887908562c6c2958b588bf717342ad855d1a56059c43b45e181ca2d320b1c4b70b9a04fc20a8ac31a1a06bc035804f16662c3c592827302c60ea42fd8aac82c72b0c5998b0f04e6058c09f80770b9a03141e383cb079a0cec2f08aaa955b18dc13980a70b9e0cb41638d66896f04fc25b80c504c22ab413b8ad915b7035406b8a91952219c459d4ad99586173409f807707960d2c68681af00d6013c57380a88d07013c3418b54955b2b0c55644b7827e2b0c1d484b714c62ab21d4c077014e17342e780c901aa032c06b83a9046e007c063840d1676094454d44b795860c6430b813f1a1a06bc035804f0152186437786110bce12da566c03301052a665468a97141b14ac6a844b780ee01ac05385cd0b9e2ccc1198237047200b40ea83c9161a0f34666803501062a7a09fc4b7027e2b6425b8ac31b4904fe56184b716ce04fc595826f1a1a06bc035804f141a02a40698af8941b2b0c25b8b67027e2cac13780a70b9e187437086371b4a2d1419682c7159a283458c413f958612dc5b38d0d035e01ac09f80d501962ce41288a9895b333fc5a24a0d85ae28340a1c14315f104fe02785cd0b9e01d4322823716320754139813e959b013c68a4ac38b9a35b4062856895630fe40278d46955f013c1be413d809e17342e78645046e2c7c0ea8271027a2c2a548c0d501962a42555c4b7035e01ac02783a91ad6032c01984071b112a0e2e685cf00ea08dc00f8a82952b10646b84a838baa17342e78075046608dc06381d515052a1e2378134800b013c0024a858042031a541c0e304bd2a062e780750b9a0a0c11b802d08320f2a0bec04f0b9a173c5958b6100ea191414180d702f929de2098a618b9a17fe141856e8bc301ac06b8a8082fb08dc58c81d504e204fe584813d815200d468f40a78b9a0304061817d014e032c06b813f150e2b94338856f0279100e5b88477159d0f9e54f867116d50ede5a58b47152612dc58a43a996622a3c59684b70ce22caa09fc0a701a604fc0dc8aa6827f029c06980cb1512035c57d867115f2100c5318aef1af62c0429a85cd0b9e2bcc09f82f7067e26dc57a83ab07ce26a209fc0a701a6032c54480d715f619c457c840314c62bbc6bd8b010a6a035457880a102fa346c5798a6105ee2bfc0dd8ab701de04fc1018aea827f013c01a81cd0bfe0882053c17d018603042e6813f014e2b8420a8d71027906862f08cc0814f029c0be840314c6346c0d080c30182013c2e685cf076e06f40dd83a91af62a0c542841514ee2a5431286f10c362aac0544a9582da05bc07782f715812a0e6bd83b7037606f4053813f018617342e78a83152a2aa420a8aab95422b4c17b89b70aca050c5804aa996be2bdc31083ff030a0f8254aca831af603040618403027e0edc0de83a90376029c67e817d14c6) (q (ReplayFast.packedGroup 6 0x109c1f0823f0105003e03b85cd07960d2c01083c70baa09e425b80c701c2333a005c00500ee173409f841707960d2c20a80a709d20f1c1e6833b09da11bc028826d00d606b402780a90c321bbc33f861d0dc219b40be8b4f006e186c37885f70c2213bc0e7801102ca109c6b44005827e029c00283f709da002c0078b571a8611f41298ac6801f04fc028800500160fdc17b8405075e003c1f383b4801f17342e780a707ee0c642ce85911b2e09f431081d31642350c16882e712d1002e05383f709d210041fd8b6109fa2be40ac8b62800b014413681ad027e01ac053804f0152186c37886250c7e19cc002800f00162d5c6a1841b158e13b423e825382962d8a007c005027e003c1da825307cf173414343b5814e003c2768b5f03a611f40a58b6c868b09e46b84253827e029c00784ed08de014413685cd0c9200c42b481d2843f356456441d396be350c5674031835a01ac4e5400f8836107c5af400580a209b403581ad009e02a430e86e10cda186c37886730c7e189417b813f09a2029c018800b14da0014276846f06f618fc312806b001a003c1a2816b04360c5c662400580a209b403581ad009e02a430d86f10c4a18fc3398031001629b4129861d0dc219b430c86ef0cfe182c17b813f09a210445b080050442086c1038b390c4608f42ba837d08520d1466341d1809e001c030400b85ee09b40d6806b0b9a173c25c83b10a6a0ed41108797043e0f3400581cd03a6074411c85e302d6060418b807d1982297c53280430135094e018837700a209b403581ad009e02a430d86f10c7e18941298b191ac62b42129c2f704da06b403585cd0b9e12e429a8221138a087c00581cf03a60744294816b14ce366a018c13f0b9a094c0188b67083e0a1a129c05104da01ac0d6804f01521874370863704a62c64127c2cb1a2900c6028826d00d606b402780a90c3a1b84336861b0de218fc31286190dde19fc30582f7027e029c2e685cf0762093c0a1837b079a0eb41e8846f00621e5c10f84ed047202cc20f8097153d094e028826d00d606b402780a90c3a1b84336861b0de218fc31286190dde19fc17b813f0762093c053804f02860dec1d6846f044213b40e7841f1641093e053804f049e085e208841f16d5050e027837b1b16109a028c1ad027e01ac2e685cf00a20e9c03b8415082e0f1c1e583cd005a0d2c0a18217150208dc11a82770472094c1ef8b37169e0ffc01b83e11a762982129c40907f62d541f38683006e183c041421780ee173420b80a709d20f1c1d38d6b07f610d45964143814e105c276846f00ee17341e5834b0676008401684150632013c2e781430c8a2a0411b861704ee02a430c861d0dde1b84305866d0d0605f453b8b1682fb013c1bd4143882e01dc2e683cb06760e9c0278d6b00fe19b4370861d0152098454a866480a304fc053817d04a6014431084051a86050c550405184a609d40d6813f00d6029c02780a90c32187437786e10cfe19b40288a631656085c5948d4308362af4276847d02962cba10bca63009e0d0c03f8411040e2cb45918575085a362c1bd407f814e013c127405184a609d40d6813f00a200d403f813f035a01ac10b8649814e2c5c6a1841b157613b423e814b1639085e03a8275009e02a430c86ef0c92029c2e685cf042e02f406284ed14ee350c23e8a7f150634d411a4a838c3a1b8431b86190dde182c02781c903aa07d41688b53157129fe59e814b157d29de03a861d0dc218dc30c86ef0c9209d4053804f0b9a173c59b8a61047208d401481c903ea0b1c16881331589298613a828c842f01d405385d70ba617342e782330472085c20d84ed09d22a0c1c0c47d0a11085e30c86ef0c9209d41468b3680ff01d413a806b035a013c054861d0dc218dc33680a70b9a173c1bb807f1632358c0fb81f90392003c16382d1046e0e0456380bd08de04e203fc06b009e02a430e86e10cda029c1a1807f042e0314127c4ed08de0dea10bc0750c321bbc305804f0b9a173c11b81d516a62c0a03fc34300ea013c054861d0dc219b405385cd0b9e14ac1c0846f09da031411b81c914fd00d603a806b009e02a409f80a70b9a173c13b824f04a208cc11b8239003e072403f8163006a2d5a0b1c5d70ba6106c27684e9018e11f40738508806b186c37885f70c321bbc308806b009e2c1c54b8035042d01fe035804f0152186c37885f70c321bbc3088163006a18ec58c8a8d068601fa31dc04f0c75058e30d86f10bee1864377861100d6013c5848a8b068600cc03fc16300fd014613a806b035a013c054861d0dc219b40538b2b161e23845948d430836014455e48e1814e013c1a1852b07022ac42378b2d082213b2129c13f02fa029c5b382530c42350c6ce4253966601d43228b210632185c0d6806b014e013c05486190c3a1bbc370860b0cda094c5af8d4308362b3c028c4ed01de0b44237805084a70d0c03a80a7009e17342e7837b00c211bc019803509da2a7c58680c504a517fe30e86e10c6e2ccc03a864516420c6430b80a7009e17342e78d8704ee072c11b81f5003e00a416382d102662b3a0bec5cd083e05f4143c2870add05f6053841f09da2a442ff817d11c2350c23e8a61165e052c55e48e191c22d5c59483f914ee2d62470c40107f62cac53b8b608bff099c1388b1082fb029c20f81ad00d6) (ReplayFast.packedGroup 6 0x6b42e68161027e01dc1e383cb079a0cec214855d155d04fe21185d30bae14141fd8377000a01ac09f8aaf1ac614ac1dc8b1f15da15646bf41618846174c2eb8505000a173c5b88b010bfe13cc4d9413f800a01ac006834306f205b457c81c3145101461bb837b06fe0cec1a1824f1ac62d9a005c3fb000a01ac02785cd00162d2c58981af001e178430b852b015228e430c861d0ab61bbc370867f0cda10b426b837e80170fec1bb842300d6013c0d6800f0c2e1084054861b0de21894028846f027e02fc00280a7001504fe03581ad009e02a430d86f10c4a031405c800502be17342e78a75080604f411b8477039218ec55d40518c3a1b84336861b0de2189430c86ef0cfe06b405c83fb000a01ac02785cd06f60dfc19d800d079205c40b683cd05ee109c2ff81c30a562bb2007c0c51ad9002e2ce859100160b7c09d400b835a031405c806b0b9a173c01480eb01ea08dc0b8816d05ee162a002c0a7027e001400580c901a6035406580d715e62bc4544827b00e22bec2088164801733f40d58051001e04fc053800b09d213b402f85cf04f2058419682d704a613f40a342538bae174c1c08b58835733f40b0800f027e029c00584e909da16742c885cf02d209ec27e832d05c6121c0accaf702b22d6a0d2c67f085905a627484ed0bae16742c885d30b9e09ec196850909020b8a0b0c00f027e029c00584ed000a052e5a18d4308fa2b040a58b48806b10d41e3400f99fa0ddc09f80a7001613a4276800500d6013c2c885cf0b3600d4007827900a20d142f0862102d209bc0d580a9034a2d140b08b608357057c2e781a303562bcc16b832c834b0d0c237804f0c3a1b84681416994c613a427685910b9e166c5968b2502c313f419682d7091d0146005813f014e13b427484230bae174c2578508806b002c002813f00d6029c027827d0bc2102401a81a500fe19b4370861d0152068c0288af915e6020613d887880a30014005827d0bc2102403580a7006a0694027813f00fe19b4370861d015205840b481a30cd21bbc308815f0bae17342e783a700a200dc03c803301020eb40cd884480ff10241bb80a709da11bc027807f06760d0c1278d6306fd093e2e681d380ee0f2a0d2c26104de09cc30b8b0f163601d407381659a12031a03fc40900fd00d6002800b04fa1784204813f014e13a427784ed08de01ac0278035034a0594295824f04de02a40d18aec82cb013c005813f014e13b423784e909de001413e85e1006a0694204806b02ca074a127c3770b9a173c6b1852b00ee0f2c587802d0cb1074e2048d2b06fe332c21641a588120ddc2e686190c3a1bbc370867f0cda109c1bd837f079a0cec1e18d62806b0014005827d0bc2102409f80a709d213bc276846f00d6013c1a1837b0cd219b437786e10cfe1874216803502cb05a40548273153100d62ae8034801704fc20d8aab027e1044005815715f5002e002813f082e031405385cf02ca093c0e98005027e107c2f081a50015074e0b2813f082e031400280a70b9e074c127cb45065a0b5c56e41d387ee01ac002813f083e1784005826f009e05a4054861d0dc219b430c86ef0cfe0d0c558837b08de1394277855d08590596002813f083e1784005826f082e106c1fb806b02be013c02f816503a6358c30041d3827e107c00285e1034b17342e785350c3e27120b2c005027e107c2f0800b04de105c1fb80c500d6029c02785cf02d202a430e86e10cda18dc54c81cf0a562ac40fd8a851689002e0058cfc806b173c0e9400b818a001405385cf0016298c1d48b248017001409f841f0bc2105c20d841107ee01ac027800b049e059401a8251161e09cc47081a50c0500d601a81a3151105962eb85d500f20f441f88164849f173c6b181d39a56271a0b2c5cd0b9e26a42b189a6801704fc1fb806b02d2059c0b2800b006a09440ab8aee806b001409f841f0bc2105c1fb8a8f006a2a320b2c005027e107c2f0841707ee2cac58c803584e600d2005c03306860f4404086150c261b84378866d0d02050a002c13f014e16742c885cd0b9e0c6400280c901a6035406580d715e200dc17b8a8900e2002c0be816507c22be457b8aed1a8609f41738ab716020b4429a896882fb104420d8b588017001406980cb01ae2a2403880d515e200dc17b80c9014e002c0b280510ce22bea0b2c05b04f2031a005c13f082e002a028c5cd0b9e09f457c8b0115da14d421b403795de0944544402195360944596400b800a035c06580d5027e104410b8b6116762a6c1288b2d05ee14d410385cd0b9e10dc58d4005827e029c028826d05ee001420b84e90016008401b800f1b2d00de03b85cd027e105c1e5834b082a2d3c535833b078e0f341d384d100d62c5c0b2855704fa2cdc0e78037009e0184305860d0dde1bc4319863d0cce07dc110821b06ce145411e834082cb173420b8415074e057c2eb85cf07be0ffc1f080791552066c2fd88468043002c09f8005082e01442e6840907f6008414380770b9a105c1e5834b014e13a41e3843504da013c58d8b51006e018430586ef0c66093a010c0770b9a04fc20b80a709d20f1c21a8b6a801704fc0538005082e13a427784ed08de01dc2e683cb06960cec1e383cd082a014413681ad00d6013c05486190c3a1bbc37086110cfe19b40be8b4f006e002c324800f166e)))) (q (q (ReplayFast.packedGroup 6 0x1f3c29a8b0e801b003c00380030b9e09ec0538d090b22167419682e3000a00c407280510346003457d84ed090e039c57b80c70a561f2a028c003000e00c402880e4806309ec6b8400f800e000c13d80a7000a175c2e985cd084605a4282800f15da2c7c2798a2b0ade28b42ad80e4801f003413d83190b9a00c42b785e0800f02e4001827b014e34240078007034600340b18af6800f000c00380e515320146035804f04e602a430e86e10c6e055c01a403184e601ac02780a90c3a1b8431b80350846175c2e9850500620f8c1db8b30806b029c13d85cf065a0b1c02781f51a2a072c6ab403180d6013c13980a90c321bbc33f80050b9a13cc515855b1afd003e001800701ca029c13d85cf065a0b1c027800f014a068c576852b1a5a07e2007c0070006039454c80a7000609ec2e7832d058e01ac02782730a5634dc054400d835e0eaa005c26b1a29001e001827b1ad9000e00285cd000e000c1fb827d15a600342b940038006001c5a38005014e002c5a58af3082209f40068b431a8635f2005c003000e2d1c0738a69000a01ac053804f0b9a173c0d7800b04fa185c2f080a90c361bc4339800d1686017420a8b45001e031c13b8d0f1649003e2e680751b2a1f3a006c5e116261734007400b8006001c5a38b1300d6013c206840f08262d145a186170bc20d0c2958d4e800f000c00280a70b3a16442e6800707ee002c13e8031001a10546a182e715420ed409582d10aca2632006c3f7014e13a42e68621001a2d62018c3f7014e13a42e68377081218845b5800d80ee00d2005c5cd001634345b88409080a366412a400b87ee09f2003c1ad000601ac0278007001609f430b80a90c3a1b84336800d00fe19240038003001606b4035804f014e09f430b80a90c3a1b84336800d00fe13a4276846f09a2017c018821f09fa05646a18146801b029c276846f009e01441da400b800a1734208821702fa003c58d4007800e09f400581ad00d6013c001800704fa185c05480050b9a173c0068377082a03c407982f7156626da079c05d014e179c5b48b3101ce04f2078c1ad00d6013c054861b0de219cc31f8625000a173c5b585ff07be039c17b81cf07620ecc3c8816f04360f3403e81810472026454f400d8c2e00142e68255001a003e2958a390ab628ea006c61b0de218fc31281ad000a01ac2e78b7114de17fc17b81cf02de05c410d89b50bca03cc07883170a4e3302003c003001e185c0038255081e2da42f38b6a800f001c005cb1f0bce2c82003c1ad00d6013c054861d0dc218dc06280b9000a17342e780070a5626d417b831b0bce2cc46a581fa800f06b4035804f0152186c378863f0c4a00142e685cf16e229bc5b585ff081a369417b81cf136e05bc0b8821b0a6e179407980f11b35000e00680071626000c00280a702c213b4274827d08de13bc2f0814b0b9a002c295866914721bbc2ad81a482c30014035841b083e105c5a185e1168a14ac1a18ab102ca050e335813f8de219ca003c007001b0fdc1fd83ff07f209f41ef40078006108c05385d70ba6001c27684e904fa185c1c0800c827b01d413b80c6801b029c276846f04fa01ac0d6804f01521874370866d0016186c37886730c321bbc33f860b09d213bc2e68b5f084e0f340068b5701d701dc1e3400d800a01ac0e883d11b4e2a5c1288b288017013c0284007835a000c002806b009e106c20f84170c2e02a430c861b0c3a1bbc37886e10cfe19cc3368007162e2c64590834302c2050a003c06b035a013c054861b0de219cc31f86190dde182c20f841b082e02fc002800716ae04fc0e883b2800f01ac0d6804f01521874370866d0c361bc43128005014e173c00382f702e226d4075800d01de14ac1bd8a87159d001e03581ad009e02a450685fe80070014035804f0b9a002c003808300062d2c5a181af082a2d1413e86170bc202a430c861b0dde1bc4305867303a20592041c5cd07fa0fe469f4003800e002c13e861704aa01ac0d6804f0152186c37886250c321bbc30581ad000a01ac02781ab01060bdc0b8800300c1020e2e684150c361bc4339800500d617fc2f381c8800f002c002806b009e173405c80c507ee04f45a58a69168606bc20a841d168a185c2f080a90c32186c37786f10c2218943398165000e00341a3834902e205b41888083164a0be40d040838b9a173c1288233152608e41e8808282cb369c1d98b2507a20944549413d87ee002c002806b009e06b40b28617015204f412a41c996ca2cc41d9825107a22a7209ec5cd082a186c3788673035607242f381ad07ee031405c800500d604f20e4c61b0de219cc31281ad07ee02cc05c800500d60f7c2ff83b305ee0f341e783d102de2d5454f8181008a025209ec13d16ca369c59841ab8c321bbc30581d082cb06b41fb80c5017201ac2e685cf083210745ab8b1704e202a430c861b0dde1bc430886250c7e19cc09f83b3000e0ec4594825104662a5c11c8082827f09c405980b900d60f341e783d1169e2a5c12880451652364404b400b800a01ac02785cd07f6002c13e8617027e2d2c58985e1035e14ac0548a390c3218742ad86ef0dc219fc336842d09ae014209fc00b04fa185c1fd806b009e06b409f80a882c3369c1e88b0f04a22a3209fc04f07f609f430e86e10cda014430d86f10ce6189430c86ef0cfe) (q (ReplayFast.packedGroup 6 0x68e0d181af02ae31320d7c1a306aa06bc1aa81a302ae121e0108c5c814b146405241af84d6055c0d742c182a6055c60341a386aa09ac029806d04ca2e745d481a308fa0b940ad814517960b045c9447d975205445c1439f873e056c6284403832e0a4420142e584d60b921aac265176a055c62b435386aa0d4c2d2434f899a066a10ec2c705aa002c67086350246355422484ad043a33ec1a740d181a2033406d8bf881a32fb40688c6285cb073c1728bbc88ef0a7c67041d983b20aea236c0590372031a235c1bb026511a62a7816e85ef0a4469842e585ee06b416582e488cb0c9c063400784f606f40034407865e177a202c11f024a03e467043f7895a112467d43e3867a0dea132c211014f029c1328bbb02ae316a132cc5b02b60e8c64f40a98372016405440a7814e09941bfcbb902ae3162132cc5902b60e8c64a41c788ce0bea072c2db05aa169206acd4d06fd029e07281cf01aa08fc06780a681ab0354232815702b62e741d18c5081ab01b4072826500a60cc406a80d90346071c0ad814502a22fec5f08bd7037203d4099813515fa0b1c2418bfd0016101c5fb41c781aa039419881c702ae068c06c806d04ca014c0ad814502a22f2c5c98b83058306e407a8133026a2bf41638483179a002c2038bc2850f0b0431c41c780e203540d180d901ca073c036826500a60cc402b80df080a05140ad83e3047234c40c08469037203d409982c7001618e469282870d0e071c1fb84ef018e0a2427483a31962102c657446987463112072c0e518f9119e6b2825488cb0354626445f851215c222ec5d90671101606a80d901ca073c202434f8472025a06ac34f01aa03941318331035f01b40a98c0700a605740a48c65183e06e407a8133026a2bf4163848318ce002c63081af080f3494203445b83ae07c21a7cba9069e03741d08c6288b3031419644378aa20962216c1b9085303d4099434f869e083c62a4405807a037c036840507c5109e2a785de880f101c34340e598ae03940ab8bb48823154412d40e581ca315a202c2391a62100e04b84cf033100161d0800481cb0364072834f80da08ec0e683e2869b0d3c1a685a487f309b41b384f487cf04d42e382de85cb0f9c11042dd85ba165c17241f983f201566a6805487cf190c32f832087c7098c2fa43e180d234f2030c5cf0921013e027806086fb16a4291416b80d605aa0fac05303e90876036821c80ab01541be437b80aa0dea1bfc05506fd07de02981f683f3014c0fc43b380de0eca1ebc42507ad0aee2d682ba87bf16ac22f43cd8b5611721e5c5ab08b508860368220877301bc1dc43c98b5611621e3c5a90a490f162d4851e878716a429043b78dd21b7a1dac6e90d7d0ec63748690875f1ba435942618dee09821d5c6f70cf10ea637b8628846f1b8411b43898cc6196a1c0c6630ca50de6331864686ef198c31743678d561aa21a4c6ab0d390d1e3558692868b1aac34543418d5618b2184c6d70d910c1e36b86c0860b1b5c33e42ff8dae1ad2127c703049d0b9e38186c2858b1c0c35d42c38d9a1a7a160c6cd0ca90a1e3668630846b1bc411a427d8de2199a13cc6ff0ba109b637e85d084c31bd42e842558de61742129c6fb0ba1094637c85d0849f1b6c2c440118bfa004211bc5f9002108d62fb80108017014c005423380ea33a2118c0750c0908be03b83c4813701c404d409780e2025a10fc5b10585086e03b83c8842f17342a3420180b608020fdc075046d074603a822e839301d411841ab80ea08ca0d2c075197d05f603a823482f3173c18341718b5e119a0b7c5cd0a9504ce02c81328273016409c413b80b204ea04ac0710129024e0388092813301c404c413780b204da09ac059026905b62d7846c82d316bc23441658b5e11920b1c5af08d505862e6854882b317342a6414f8b9a15120a5c5b10581051e2d882c4827b173c184412b8b9e0c12079c07302f103c62d88cdc81cf016c65b4003800629f2072c20f18dd02a61448d6e814f098c03685f4814b145c017402184e201ac0e782f7044218fc378865d035a0082050c55304b1020e69c863e810301741c4407f8d42198202fc5db0665014616582cd185500de26b88c0806b00ac1ba403181ea123a010c2cb1b1900364b4855b12d5001e0738411018d00161cd83ea8007000c053814e800735e467e80070006035c06580d301460284064800500d6029c2e7827b01020cb457d8af9151201c41288d09018e2bbc207841315ee039400686750dc218dc01a8aed05ae2a9a003c00301aa034c5788207006e029c002800301aa032c06b8051000e03242e68031152617840388671168a14d43e6805f081e008202fcb130bc217345a1852b147100c6002803705ee01442e785cd136e16742c889b50ac600c45904037800603540698af10006032c069803680430a3c06340078b9a173c59d8b4716d6001c010405180a2104c13e82fe80a3000c06b80cb01aa001459d8b4700420bdc1038b470b3a16442e78b1b00630b7c1658966801f03142b54003800633f2006c3431b4d001e17b8567136d000e10380a70b3a16442e7800304f60cb4171800707ee003413e827b01ca343420484051ab212dc3108d4316c900361fb842307f605a40414007800609ec0538d09000a1734003800f001a2c6c07384b704fa031c58c80e500ea) (ReplayFast.packedGroup 6 0x186c176819689df133c1f8419789de0c3c2d3807100e61c5c1a7858b0eee09b41a28197020617f21a7c07100e60d3a30dc613061e169c29b82ed04f20ddc3be816700e6070c0c78141182518662b881588c2f128c0d746158dca172a309c2ed0e590e26188816704f20e246ba4611886a0fc2307c2ff0ca1181626284ab06a90616602818517a9180e28783c28c0312942ffc443079517f61e584430ef917ee220849b079517e62e281290936042423c8ced079517de12986070aed119e03a807306022b5c23345f58daa094a2f3c31b0f1d179612982ff0789178e184853a84cb099429d45e19aba17aa0e3c30f038d175e2ed83348bab08340a345d189aa12f22c8c5dd0335162e3bb84a30f0115ce03880730992066a29bc023016a04ca25cc79d0b4e1dcc2dd85730ee602e405b80b500ee01d403985d90be21e6419684e90ae21e4c0b087910f2e13542ad8c99194e314c65985e90a6e0b2425c8589876e1c1a2b9c0b5016e0cb419a456b85220ce216dc2db04a101ae03583c8835f169c0d745678ac60984382854c838f08640e341dd83ba077c2d245658b4a077c185454d8b7a17aa2a5c1d503a1152638086e28a8f0e1401745458a1e0df229ec51f018e01cc18545298af2149e30386ea8a4b237425e452382b2153c1174521808e048a28fc0750502031a283c54f042d098e14985530112096a041c263051a020c552413b836603f409d45018a760c6410a812a89fb0d24385869b0612156c29c84f98afe17a2279c2190ab6324226fc323054e04aa260ccbd0bd912fe2678091033d09ee13d832c896b12d419c44b7997617a225ac0070a11125e28683c28923110424b83ca890f14bc23ec2c50d5d0f6e21d83c2860b0d9c385423586d600ba0c6c4c50199049626281648243049400b812080d301a43f941698ab617aa064c4350a1101be1e2806d875e1b1a035c34504d901a6034806d01921ec40c684950f9201ac03784cb098a1e8c3eb849d07221f0434d8449060a05a2034c06d01921ec40c6849500de01a40b6817106ba0dbc11a87a30d360c141ed418d831a103e37282c28807135427b40c9831a1b942da85cb01921e8c24a84a30fae131c21a83d78be21422064c7e100d601bc034836107b619dc34a80c882d301bc034816906ba0f6a1ccc4cb06de058a10ec2a10615063634b806b00de063410e83990fad06363f68697075601b4037840f0fae100c3d8823502c60d741eb818c88db195c21d83c50b060f22207c7e10d2e10ec036806b00de100c3d8823502c605c41ae84ab078a1f042c187c909ba130a201c69700d601bc064c0c90f910f66150814a879b171c170439f889205a21aac44902e10bd62588164831b0dbc3d1406d8f9206343eb810300da0d5417a871f062a0c443b187950b6217c42e785df098e131410e87a30f621a642218689079a0d843f042f586aa01b43e4818d0fae040c035806f0992100c3b1830d0f2a173c2f885df0b5e1ec43f080c908860bd434c84950d1214241e6843506c21e8a1aac7c90206169c035806f00d20e7a036c7c9031a1f5c08185a700d601bc03487ed00da1cc41aa839f84aa09b434a8341019206441ec87b086ab0c5c189871f08061d8a036c5dd0bb216d4035806f00da15443f4855b06aa1b1c36586c50dce0d24368839f097d100e3e4810302321ec425382f4875308a4185439f89a215dc2e58423092a13fa17bc2f707950d562ad853c864317c419a418d8206063419087b0831b06341cf81c30e3d06361aa810300d601a40c683770d5a13e43e4435589520d543d885b50b961b943768367075233dc1ec43a986aa1ec41d4810300d601a4279818d831a0f6638f839f82320bbc3b143998f920e4626a84be846b01ac037843f04690dfe35386e70b950d56081832189460bd43e442f98b6a0bde1a286ed0b950bd6035806f01920b96221869905b71a241e542c38b6a172a160c37704f109ae08b816284cb0b9c12a423589821f22110c423096213fa10ec06b00de13143e480c90f61073e1148216835f29c42e541a3845204aa0d0c2a1025503be0378069013d036e037806d01a103562e586e70d8d034e1488332813f10941ec4051813e01441678c8081a3143c29f40cd8be2177a064c443098102a6140830314e5029e2678cc9018e01c40cd407f8d0e01fc19040a38992067a01ec03d0129027e0288c3680a7154c1f940218a0e176c2804003814e000c108837e8007029c1aa81a30192028c00180d301ae032c6268c6317da01c416081490042307c62e80f504f602a423681b918d2103c099813518c20b1c237852b01aa002a001c1a300062e7462680db073e313a001c1a30146027c064835504d6073c053805301a209940018a7b14f22ea417280cd038a056c0a28b7917962e4c038805901ea06e40548007026604d45e78bcd058e0b5416d846f08f6002c2d286350c72142c6aa82c30442137c17c82f5096a0682068c3a108f9014e0d18355014e014c07780d1035e2ea2068c0d1008203d4064826b039e082c11a81b90266087409a4235846a036c2434235804232920d7c0db179103be06880c908fa00f420182f701a1014e0d1805301b60514621405386aa073c029806d014e06bc5d48c1f041603bc62a82cf07220e640058c6118be18d419e803b046906be60f814d18c9))) (q (q (ReplayFast.packedGroup 6 0x1e22536cceb14d7161415d4a69813604aa533c04114cb03840494a6389ba135450c4373899602341b983f494c30c2c0bc82810391297e18a8313101528ee35885ca9457161c4e34a15854e18d2506c3190279282612889c799d60ebc15d89c706f927761ae816293970ba44b7454586ba15124e3c35d0206058a381c70319e52716193812a936f111445b46b799c60b0a2c5c58b0d6d26d622189b3888228424d4c1e5116901ae1b0806a92cf040c15d48e18e1623762b185bd0bd12286221806a90f30bac44e485986c211b23f9c3130fe520fe03e8192907b057c09e47f383ca1e523f6c3af092d1f063e086b680d716ac03547e989be0c8c04d472d8e5a0aea3f0c56312bd026e11986a88087010c04d47d785d625da3e7c2eb11411f3624c84a314251f26153832302f10dde13c807d06ee064a3e0c34507bd1ec61ac851a8cc70d8433147a3893221823ccc5b50b7a294a3cbc12b036a03ca3cac50f0c7b335c1e145c38a1e18f206ac0d50b851e4e2df84dd1abd1e460e9840d07e90dfe1bf84f68f13135c504426b89960dcc13547858d8e0ebc31847818b4e16a44ac477d818604ca3bbc029005607ec06281d28c5b113c01743c987be0f2415c862c8e2f259438b89508ee7108c2bb471f8e3e1a623b1c55d1a0d1cee1708731836603f4079472d8b0e0f2a133c0dd04ce344a38fc689056e0f2a38bc4fd128d1c0e18c870182be05e237ac50d0bc90b9617286f48dff1b442bb46fd8b7a15742f446fb8252064237cc4d514751bde2ad856312b91bd622184ba8de7110c25d84a319de0b0a378c4510b491bbe26e8a148dd3158c34046e1949e135451f42938526097a36fc55b1a0d1b6e18487090bd51b5e2ae854c8dab0c3418a883e8d9b0bac4c846cb949e0bac4ca46c98aba1a0206ac5b501a9103e130840e8d8720a4188890a80db01b41e1427f8522097a0edc1db04fe07ea360c2eb12f51afe186831510791aee18c83368c7f241c188882287c3132431f40cf819e0f82339c5bd0ce51ad61888cf48cfb154433e44fd8ab613f231ac5af0c6917e622085f88cff131417a41b7836e19fa334c4cf0cd1069613f81a4883f107c14180c68d67109427a46ad8632193a125c1e504951aae25885088d530a9c16f46a785160ce2350c4ad02c91a7e2d482548a47148c10b469d8b460b8a2b6c2a102f1150620c82830a8215b2349c41f0d2306f4274468b862a0c5c44b46878ca62e5c0a08b848d0713140b842718ca605340aa8b7e83eb28041b089dc81bf072c13881f4807b037c01e46818b6a34142f4423383b608ca33fc41709d115a62a78517077e053a007c00f0ad119f61148258890f143424b855d090d011602280928cf3126c24f84a113ed07de29581f68cef133c0cf46758996058a339c55d0a590f4e5e483d316f519c62cf8593091d19b628683c48cd716d42f446698aa602441fa43b386860eca333c7350ede07943f2466583ca0f1a32cc05900ae1962305c60b1a320dea331c4410791198602e80590892123a32fc05d00b2015c5e88b9908ea2f1232ec14d17111966329865902a2196e0a28b7e8cb3016432980570cab2e240a08b808ca7055c0a981491801194602d8059053e0b8a324c05900ae19245ca8145175519260ab8149184107de13981f68c8f048c08e84cd02c919161a5822e8c87113c1ac85a48c7f066c05180f71a0118f612983090a7118ee31d81070216216231dc8230212249231cc5cf0bbd18de2db85ca8c6b1124319c5c70b4918c628783c48c5f132428244fd89aa13f42c185810a7234842f444fd89aa13f425d462d8b0611541be46298bba18960cd81990082025a30ec5c7091118462ed85d9077a0fc2037c50f00de14e225dc4d50975179e28786af05ce14e22e1c5590a2a14e22b7c5530122096a01ac017006914de199828b0af113ce1d786d2897301c403a829103d6095a001c0030971071e18b81ae832f0c5c130419198760b2c6174003800615cc0cb8191017202dc05a80750e6e1c9c0e384c70ffa1844196856f09e61fe2233c4c70c21071e29b80b7016a01c403987ab00fa119c3e840038322065c14e8003038e1f4439b807100e6170c39384cd033a046417487708b871eac29b80b7016a01c4039807d08cf059c5ed82cd065a2fa20e3c07700e2132c0e387f90a9e0dbc1f941c789961f4439b830f00e201cc10c8467038e059c2d687270ee204640ce41c78bce071a001c1910e6e0c3c0cb829d0f7216ac001861d0b860dd43fc45c380ee01d42a7816f0a1633042e187f48c3b110c3e843758b560a7430e4003817202ac21e85370322065c39b87df0c521ff43d587b90b5601dc0388027002a01d403984250c5a000c3f3837506c21892316c29d0c5918a63d587b9004e00543fe842506ea18a2316c219038e0b3461846298c520d843f3462980e201d45fa8c93047e090c64d820318e9189631082cf190d188e28685a9198118863108be3079e2f7a310c3d107a630fa309cc39059e320a2fec39b02c9065e3c781918c26065c2fe82ed0e2e1df418785a704f20ddc177873b03220c3c2d38251075e1e1424b87888323059c18781e319c2051c14b810308ce090c0c8461f997617aa308c07700e2153c30844f3863613ca30ec31b038d186e1b083c48bfb15cc17687808b170d141e441978c26) (ReplayFast.packedGroup 6 0x16a40bc830b0632085456087050e0e0984351831311c62294462850f088a0eda351c96311f6143c563469b888a2ba234cc583145514ce1ae816c8a030afc280894705d229f44c74501843e0afc4678a3f1422143c4a381e50626135c299898f09be085451e85630a022372299c50f099a16a457a8250857f2abc10f82bf159e2c0429982ed13191a1e25683548d0b07a40f7802e8a67128c2da8794857f087c58082bf05da25ea15fc21f095209062da8aeb15f9087e1208a4711b627f452a85ab043e0a5c15082a712b2267c18985c1146e110c50682bf1079087e12089fd0b56295446d8a47146e110c10f8959062609541288a0d107a1a5429985d1076e057c3e4899e843f135452a8b01133e2b4c34286010206087c030815f0ba20d2438585898c82295a120c6a30482293c46a89510b120c4c15389990b820a5c28785a90d0e33022c4c24111aa1a8c4a88313149e16a413082550e0a0b9c5478a4a84831a8c12085a90d5a225c471850f0b120a9c45288cf08860edc34c86c70e0e2a2c472458991c6233c22184d50b12057c2e8869b06920c243858a8f11bd0ede14c85c1076d16263e48179114a0c6414c85c10b12193a356c2410d461ab415382970b522c0c18981e504c209e412a870507021a5415d81030fe628fc4d184d50ba2193c18c83350bb6231a581c5a912c623ec28785c1128e110c1db86990d8e1c1c54589648d5b090435185a91606258c51f831309aa098412a87050d2a17440af87c902f21ab44d14b038a1e2c0c3f987c902be137c10a89470ba21a6c18487e10a752c0e3f988fb128e2c0c0af85d10d360d24184870b151e257a581c4d50a1e0c2c10a8ac795ba2592351c6a314a2293c57f88d48d470a841208b010d4622944678ad30d0a2b1a580c2a1153e2b32351c241160228fc4d184d5094a2b4c34286a30c02054427b4ad389aa32ec34a8ad30c9d2c0612082a1160203c4030815f0ba21a643448ac69603290457fc55b00d9090645f8241125a1fcc502424193ee0a8454f89ef048225fc566c4df064608cc53485c71575090626a8a050a1e22fc56682410632068410a8a0715bb156c32085019a4214ea120c15f0b82135415085a90c9e357c382869707220eb44e984cf140e156c5788241047a2b742804af3932e0bac4a74ae390b21b923cacae315f901b62d4806d04c209543ca86d105ce15e411d8ae680db01b4368843b0d8a180c1208ae68f0b1e145734ae98b522bcc28788e3147e0c4c5744af395e60c4c54e8aff11492bce128826d15e60d24565898e95ff2bcc34c4afd8b961ac43014afb8c3e1b3a292c5bf088a137429285ec953f00a454f4af9811a19da57bc2e913152bd614c85a915e6271e21f89c695e70a642e283b6918f057c0cc457b927e0c4c463413b827604dc01482af14c115160148ade8a03135427e855b074e17bc280857b0e0a108c21d854507d92bc65738d210bdd13e627c853a95df1354095830b0632057c6af8aed8b0212f241ec4d50b56098441e870509f12a2e26a850f0ab617bc54585e895d7078c670483d89aa098412a87050d2a0b9c2f785d10a760c6441e406d8a1e15e411e824500da2b9a507c4d509ae283a574ccc3159500de26a80368db71b6c573c50f0a7515962e7856514c12b9666b86308bc709142bc442f84a6143c2f1438387060d6a1d8c1290b8a11142698acb076211e2215c42f08552b8e0f180f08fe716a43f9408186a60202570c5a90f29106e246848f083613a256fc199033601040914add832a052a36cc6d909e92b6e227838506b52b1e563860095b3105c0754ad7889e1692569cad30ba12b3e26a84430542128c56786990e0e17446798ad382be0c642b64acf8d122b3a568c3a706ba0faa567cac707952b36150806101e12b2634a84bc958f040c0a54ac591c21742552c4d70df91b661b386d891c30d2447045018da21b3c3628cbb0bd217bc2bf85008c83156c2e085e88c4f085429d423794fe149c31b416b839a08dc3208aa4802305ac31380108e3f110c251871f0ba3110c2e84ac38b7616dc4bc4687945e110c4fb427184e21a1a560cad50c9e262255fca9b02552af6175877e95771f241918175026a0b7255cc4d5128524be4a3849d125d2ace49b88f7156611143044ab785da23c255ac5150ab214ea559c94309a624da558c2a1155f04640a54aad89ae13544974aab89521284498471792c6251c48e83ad0e2d2aa604b819e827b05e409e807515352a9e24f88c4954301cc03a813c953f05dc5304a9d919e2b2c4624a9b855a0abc017477d80e601c40ce4415882a03ac3be84928f231e441f94a9985d2266254bc55b0cd52a562d683ad141a13f418988e48d43112426686a095270eb427e4a9188921a82547c5150ac614042a64a8d9aba17a2545c581063214ec25e883d842a20f2544c5b5150f157467246a986461aa2542cd5d11b92a0e21f81649503176419a4a7f8aba15da506c2550d2a094c18484d5072212ec0af85830b0214fc6af8215141929a61538a6894fb0c8c04dc4df0b8e026a53dc1e519b119ce26b8cf688e3143424b86af05fe32ec16286eb0dfa19cc238863694f30c8c19a44b784aa16f42ae84d7096d29de26a86fc87630ec434c4a7582be1f22539c2691a2529c626a8d5e942b173c50a4a6f86260794504478989aa)) (q (ReplayFast.packedGroup 6 0xb7c0dc81348dff17b432786fe816702bc05946a38b7e1a8a3b2c29f07cd18ce14f863287cf0f9c16e471f88a204020d6c1ad136627ba07fc2e301fe1692378c5c70de11c5e087802e8e170a8c152802e898316d4161831909811216154870a88f7121423d85a48e170aac017470789ae2842381c4cd197200bc08881708bdf17bc2a68a3d09aa292a277c09109dd1c062d182de8dff16f44d046e981f203ec2d242ad8b6a0ab2232c2ab05bd014e2678052864b0c9423246cd89920332365c31314f512f601184bc8d83129c25088b68d5b22fc24d88c488d7123c23584888d4716f4511469991be07944af468f8992140a2e2c50f0a711626008857b8be229e2299c6df09f214a618c8d9e8a4b1a1467044f98ab614a416140c9895e032225ec01502461df221cc8e503ca2592218c43b0dfd0d8e5648254855b16fc2e08988816702cc27642419aba1b5a10fc443136d06b6221844513d504ee2ac806c81db10e421880c6813713340b840378942284a008c011006e291c0768011006e29144688a470b4e026c4a4831304c2094c3828309151e290a076c2a1054e1b344a4409b802200dc5238b0105da264201bc011006e026c4aa82ef14a9026e5588011006e03b404d8a7d1339026e008803714aa026c4fc40ed802200dc52a89f90b4e235c50e84d701da0a9c5198acf04822552076c011006e29544fc899d013728cc56782eb12a900de008809b006e0a9c1508234813703b4191809b01da137c1198a9f157503b60768037002208d2076caaf027629f401b801101da087c25181ac843f087c26a86a3035908d617682ef11e506b63eb8924827700dc00881ad02762c043c487c902be169c11a82ad06c6098425e86e50c6e286a1b1c3130e3e22ea156c925158a254a11ac57b150a28c209dc011006e06b4076878909ca04ea10fc98b05d624fa09dc5a7096604ec623821f046a0bac44f898104830c4c25e4235926604a4479421f95ee24fa076c011006e0bb407641ad8f9a12744f240ed92ee2b3c4c540378022236c01b8959062616b407682a7133e28dc26a82610e0a1622076c01111b600dc4ac83130b5a28dc26a826104a6095438283090d2a2bbc52b82150ab613e201bc2a10a65004601b82a1054e004407686cb129903b60d6821f01da13340088037054e0a5c2d185c510f1087e0088037054225442d180ed099a235414b85c4835b004401b82a10e0503b610f8011006e0a9c07687f310f103b610f8011006e0a9c150888f15fe2bca008c037055e0ab42d1824100221334076849502e2059408b84a90ff21fdc11a40ed806e09040d68363054e03b21b1c1ad048200dc15382e9134506b612080370542258c34c82a10a4a250a008c241006e0a9c150821f0022128c360892881db0afc3e74011806e090410f8011054e1f3c2da8313035d004601b821f048216d415082970b52060417987690eca24a44a18ab908860b0c37286e30cae1a5c36e846d19760f2c2e885110a260d8c67980ed035a0042304cae30585090612082ef006e0a8415382410c120bb44414609848200dc15382a115fe182220acad90829182617688f884831824120821f006e0a5c2d1868f119e0fdc54a88b48d1f13342e24609806e0a84120821f07ee1c5a2e2c50f0b5229ba120c50f006e0a9c14b85a90c12229446288cf0b8a0902304c5a9006e0a5c15082a70a1e087c2d18609099a29ba304c8fb127617144a3824189a6111436e868f0c1100de01b82410d5a0bbc52746ad8d5a0bbc12046ad806e09043568a7d15311ab601b8a2f048223540f28a631496125c6ad88dc897b1114136879306920c6438084bc848300dc12086ad153e1ba2120caaf0d5a00dc120894d16020bb44ca4241848200dc381c88f15fe253a374c2ed159a23c2120c6ad006e090467081e30c061abc65d82e7151e129c4f946c7894e22e2120c2410d591a3626e868c8d630d7454146ad806e2544299caaf043d14062c384bc8723040c2994037872200da15fc5a90626103a14cc2ed113100de14c84a9006e0a6415f85010d321492351c2c30d37110c346469985da29f447b468d8dca1b8c34b8cbb0e0612f2292c5250c6e256a292c9370dca1b8c34b868d159629d45594501806e0a6415f84d50dee1a0201bc03707230bbc14c4037806e29f415f829905da23ba01bc299057e0e442548037119628e40f283b78a1a18dc35883c2872324bc1c840378b6a0edc01b86e911910ede0f28afc87232ab44a186e912810a6615f821f0a020a6453e85af089213342d484d5076e14940af839103ca0c4c128826d06921a6425e439189aa238c452850f0b821a6c10a812b063217b4382869707220eb41fb88b48d37135456e88e48a4b16a40bc830b0aca0c6410a85b30bda357c38283130d8a238c46f856315cd0ede26a896311f61704292815f0d36085409583190bda1c1434b8391075a0eda34dc4d50d4514964b1817906160c6410a87e115e10ede1fb891c8533140410f84cd057e16a414c84df0f9208cc0af86a90b2a13541db852506922a7425e81e50626160c2c38a088a4b1c2c136831311c6237446f43b789aa258c49d895f11c22b2a14cc501043e133415f85a9076e057c292869b144a2624462850f053217040f2831304a2271c660452589aa24ec29283190256085435143b789aa) (ReplayFast.packedGroup 6 0x1f1e4f882dc8cbb19746128149175d19760ab814517310b862ca85a305c10c06286857709e60f12125c7bf0cb9061e14d831503ca0c0410c824b030e0aea346c36f0f8d0bee222868c853b086414e831b061e0bea24cc4990cc5298e187890489d706f42754a458aa208a40b740e38bb617641f583f301c6024a277c55309dd17a638385e8947316842c982de9467003c2b8841902dd0236038808d116d17be2f783a317b2056c5e949f1840e0cc22f7cb7302ae2f4a06bc06501d1013e06b804e8bd717ac2da85ee8d5b129c25489f08cbb19745d68149184519760ae865c8a6f14dc35643cd890a0f32517c5c709191dfe26783ea8efb080c198465b82ae052460d46138efe184a32ac85b02162092329c6530cb61952394c1190e5d1ad635a8741061e1ca2397c4cd0ef913ee21284fa8d6b0c34189872e81bb037404142c185821ad23f7c0b7016a0cb4517441180e201d420845c386ba2a4225cc5a90b85000e10e84b900051fae0cb8704830b061460147d997d6312c0c38c048f97087400147a58fde1f643f587cb15261e9230cc0b9016e01dc03a8618945f01c403a8aa100060a4406985d904b5087603a8073043928ae0a28ba681c328ec3184095845219f412e80e10129288e2ab8578943b181c2ae857894370ef41f54a11942224b2509c38f092528461b0891c93f30adc4fc47ed8fda0942506c22909bd282615c849693f3143415c863c883b107424449d1895227ca42fc85f021620aa4e3c10b12bd0c0614d8219060126de2e0831b062217824d9c1691ab6180a4cec28b06112646374802e931f16bc16f82e3037203fc31a8134931711b430a4981844a0c2a378c6f1005d19ae26a866a8ea713343a9492f8c0a1314255886f80920592436c31b053a0bea29dc55b0a7521a6266816290c315743f9c5bd19c91f56511849b14011c062ca87008197032c027469589aa32ec34a8aed0bd11f1e265816c839716ac13040558812072c19e80548f871f9c39b81e50ee11efe0a2815702b62e5a3ddc1dd04611a0e25886828cb70544329865a839b0b5c1984083839a08ec041479b98f614d464240fd81fa1fca14fc29f008e052a1ffc40b07fe13d23a5c5d904b1157e2af84d90bd11b1e07a8136827306e409c42f98882126417c83ca8d8316a40d7857f0c791ab645f84a511a914de25486c68a531b0435644318ab610c430142f186321b4429b42878596037c14382f088e310bc294879a87fb0ff43a5882110da078c433886f10d2121c217847103e60c6416588611066171c14f82de8f37157424b84f30af11e5624382cb085d1dbe18788f68ea732e40b243fd90de0ff4176883287fb0ff43a5c2ef10dd0ff623b882084cf155c68341b187fa06c4133473986560cc232fc2910cf910be36b8d5b092d0dee06e83fd1a250c2628782ff061224bc1e1434380961e5214bc5a9085d088e11582230021077e200834306f506ae0d581d103be053a0a9c29702a6197c05f80bb09d60edc17784d70e721254333473980b6016439c466789ae152214bc1530cbe12543a582eb0ef226043e183190ec61efa0a9c7c5017e02ec27584c1076e016402b87c7052e05040a98b98852f1dbc3a9876f00b6016402b82dd05c60c6414b82a715aa1e6c382830d0c9a0aec0f182130522199a32fc65f0e960bbc3e2465f8f7602fc05d84eb076e016432f849f0292311a3e9c40903960152364c3a7029d13064c586c90faa1f4c2e484c11301262e1db84a90fa5260602d805905b91f760b38aca8fb70a6c18682fc8fab1b243dd47bd83c60a2c109473986321ef416e87388fa71f4c3b747bb876e135c26a87ba8fa71b242d683b700b601643e387d30f1a0b7418c83230f360c342d98d5e8fa70b1c2e447c789ae1f123dec05b00b21dfe16682cb18591b262e386c90ede1d4e174878c8d93171c17782ed0e711a6e26a869a876f1f741db87bd0efe1d4c36485c715791b263ee86c90efe1d4c2d1805b00b20b8c55e46c98fba1f6c3ea83b70f7a017402c848f0926125426886c88eff1f741db87bd08e60bb43bf4475895a1982239c5c70ca10ede3ea87c70efe016c02c82dd06320edc3ee846f017e02ec27587db017e02f402e855d0ec615c4239847519591f1e09483b78f8e12543ee82ed05de1dfc3a9847703c61f4c1db87d48f8f11bc3ee80bf0176016425084eb188e13743e3497788761b1424b892f95ce078c3c0c21504b1073e2a881ce890f16f424340538122014a1f7c5f10c5d0fb62d6878083ef0fbc2ee83ec81bf0b2c06f40558a5601540fb48f78b520982479c10905b523862dc84a10b952346152814a91970c44130462b888604241e5862b0d6915262a482c28c9f13543274085810a0a4a464c07100ee0fca378c4850de1231e2d0859305c122ee0fe81e08d4716d435148b9889a3402290c19f033603dc290470794c61c1c51748b7805e05dc09e444f889e0d6a453c0731a0202ec017489f8b8e2b5a43cc4a913a120f655388d48fef01cc03a830a8f2b01dc3ca424789d206dc0de81788487091c6478bf3048631ca123c7f70476091c5f847f797de08fc638427784ee07423f9c1b3026905f60ea817c8faf06cc07e81328f9f06d468047cd9a0206d419a4795869600ba3c9c313061a229a0fdc28103f50d5e1ab822e8f13168c0a5476985c6))))) (q (q (q (ReplayFast.packedGroup 6 0x13b434740ad806613340568aad072a0f5c26040ad838e00cc08c85d48067071c10680ad00660074009814719c2047c2cb8474815b004c00e80ac8067004c00e8033015b047432c407b85de0882019c1c70baa00cc0e3820d08ed00ce0198a9f038e0a4417687150e561de418b84a1035d00ce0e382910e6a1c943e2878d02520074009811f08a602b40e382910126016402b83b702ae11cc1258bdd08c601f4019865b0c1a09f403d836488e7017402c8c1c876f016402b824b171212c40e183b686cb0cf41b242d188820b6a0e3c1c7073a2ae20e3cabb0e460b4402e805b00ae0edc0e383a506ba084c0f184730ca20dbc254805900ae172c37286ed08760d9c1e387e30f3e1efc27d4651876e19443d684a914760f1a328c05900ae128c2e586e50cae0f7c081827088e716cc3288760838f0e5c24a847300ae0edc39182d1015a016c0098aaf04261e240f18093067217642ed83f50b6a172c0e386490dca109421d879f092e1e82239c4950e460b4425984730eb20bb43ba475985a21c8c3ac844308e60bb43bd47618b7616dc3c3475988e60b0c37286570796040c1ec80bd01761cce19683308e470b44391805b00ae084c0f187590ec2125c2db82ff0dd6172c2548abb076d1c8e17782d180b6016402b821303c61fec3f287f105a21e3416e8319085d0b463f887fb00ae016c10981e3017e02f402c8723063215c42ae848705a20642391c05b00ae084c0f1842e838f1c8c55781c70e652aee2f883389573016402b824a86030c441804ab3888613fa557c05b00ae0a4455744c18982054a558c0910aa6097a557c1eb04252ab625684b102a51e2608c878910d1297e0a48c1c8cb7016402b865b171e05145d247bd80b6015c37286eb0876181c1e187bd0af11ae62d486f48703297c44883171045061e35786b91aca0de41c08186954f204418a8894953f16e42dd8778953b0c3c18888128fb308c410b44d3899a05b20c4c4d30aed06160c287d90312060c5f34539955a14e449e4a95995215d464e4a8b8b5216ac4fe4a858962227e262816c905f32e40b146f1913e1bc227eca4714ae295427e8a368cab128c41746218c4219545428be09513176c19c4a8587aa310a0e7ca450832073a541c951053626fa535c311061a20aa4c8c55104fd262e177895692e307ac0a3441f80ea107a29cc4dd1261134e1e78538824f134c2228acb08f2057c09381be807f015c01f899090070c3440147c18bde302c11f8c0c8c37236c472842f11bd17e62fc8a2687670ecc24d84a713110ece4b884a112fd077e45282e9112d050e1d9814303bd0fc61b087c10c3501161f8804507d5258e04885530f2122ee113851911752586226811c92b714640f049558b7a13542f6494d8b522b9243cc8790dc9250e212857c926f128c2ff492f867a013a494c485005e146431a46dd8a161b7248cc419045d095e0388256820304bc0804901816e1214480490583ce07b401749018b8e348c1e648f38892049243cc6570bfd217e42f8109020e24b2413c55d14f51dae25388788cc329442528a0689831304330476785de2522361c6c3061a0c5442346ff862a0c4448046d58daa208436a8311120914562da80e0880316f428a43b388020eca347c5f10d1d032e1fd83e2806700cc0654633889224ba0d9c1b31a2d091e20b8246855733cc37f40ff855603fa207c5a7081d09ce2d886328193131c06441f984e607e234ec5950d3918be1b084a31315170e211857c86c7181c53d42218442253431789370b860d8a317c62f125208844a6896312c20fdc48c842512b62ae4544462f8c5e0d8e4b0836312c616d4110894d0b961b8c65d866b12851a9e2ae8a2e8b8712744b142f985220cc2110c22112c50b6e2d582da844317c42da82210ece1dac35384b5104e170c25084a705f224dc4948509072a2a42353c4950b87088426885c312c112d62f884c9096a0c822e1c68106c715744ad430182ce0d8a110c5f104422584180849512c60b0c37586070d4e15f227fc5ab11e50c064b182210d1e209c4b085b505f2256c11b84a7094224a44aa89370b860c0217cc4c51252250c253844302120bda110c2f91252131411042f98846114c17c84ff0992209c09081090c5e25844ad800f0aba3042317c4a712c50be62578963126e108c317882702120be2307c3c30c1e0a6a204c40914b6158c52e44098ab6157452c41f9881214ac0fc45158a2a158c29741a78352069c2a4428382de053c1418570945f2bec2bb43018aba0c0250cc4cb02c913de24780f508d50a6e14d830d05750a161098201850a08020c5c18b09ed193626a8cf68b0f079421d864d14d60f0a0ecc5ad094a042c2c385ad021607622c3c58705b5151e50c851b19ce006600c811c8a0328bc30e812f0a8d0bf6382817f0d2e140417e4a7d862e0c444584a6f882e29ba1e8cbc107a22efa32ac621187918e632a8109020e249a305c5f10c7110362ad8ae686a30d441d2840d045d013e02783fb0c1518b60cd8041033103ee07d862c85830c4416040f381ee03ca53dc4250aed0a7e14f847694df0d2c0e94a198056006c08e49e393c60424085882893c72174083892a8cf319e450c84a70952278a4e8c4a713a128b6440810712c928a62ec8332943319e450c8679094a27aa505ca0b09ae28a24f8ca0f1459) (q (ReplayFast.packedGroup 6 0x19720b3c62110a626ac45a89d50432059c60a43b1919e229445888d5118a0ec440945b9884a16e244dc5a907111e6e544816484ef09dc27345359466085a273c2cd09ce28cc28b8cda859b085c0b0807700a90a1667082a3050906463cd82cd032214d461445d58ef606ba14fccf1053e17543e4489185160a4413087a3102215642bc45e78bce180a3d7c43b0cae180c1e587ae850b0a1419945558aaa29940fb44dd89ba28da3bbca2709ba290236cc5f119f11ac62ad8a2e89d703146994459837a116427545b98db215f2277cce10296011c668444786220b6a084c109069714341f8434388761b143188ad10b89012e558856f0cd213bc0ea807500960d2c1a183d70eed09be2dc849d035d01ae03581ae82d7134401040d1888e036c2e280d104de05aa127c50f078a1ac412748858aa60cf41f5486f86162714079431b86361b7a269c35d0206134a42ec8990bfe226a42bc97512f225544b94855822211ca422c55b09f21b7c54b81b10aed203e2cb879f070a0eda056c4a30159161e18985868ec30c3c3b0480d8b4e2a2a3eac5ad13f102562a880948e171c2c3ea47bb9a3a1eea1fdcaa107f51c5e38b84a3093a215209bc6c711a204da33fc67f062e0c3c422467f915a0c4440742938aa6022414946378ab625a22ddc8470cfd162e406897c853b234c5268997053a26f213ec63704fa051a29dc5bb0b961bac30386e50d8a2bf428786df0ab613e429d831b0b151e2628585a115d60f0a394c7290f11013e2d1844d0896013a423c37106d618dc05f868290870c3c189890a906f214418b88b2905f217418b88bc9017202c42083171151202e1878311101520464178847061e2042417c311062e22ba40bc2ef11e100de2548036901b280c45e829d13591fee25084a713d11e1e3c387ff061e205a3d6c4a90f591fc64cb84a312f91f9647884a311d51f8e412831711251e0e3c188828f8b0c5441b47bf929e127449c47bd86e2011c0b645b7823a00bc1b5800a8b032524251892480d716042dd85b7158625b4035899a8ef716dc3bd47ad894e25d2377ca0b09aa1bba3d1c7a3101a0c4445547a3862e0c3c421478982321e240a587a186e20dac1db479f8b460a94235478d99c2051c08a83b68ea71d4c483830f11211e2e25089b0839303040e481a1864e06823c3c317062222123c1c313062e20523bdc5b90b76260a3bcc2ed05de23e2292c4e30a491dd6451830f12d517be09085ee85632a9c158831710510bf6447888d110a0bf43ff4761862e0c4c40b4759862e22823a9c30d062622a2374c6e9023d0ac61588313154d1cee25884528b13225418b830f105216244854735941e27c426e8a168e57129c25489f48e4b246c11083ad12891be637c8a488a072aec19a8503000e1422391c32b06691c5e3d188568e2b128425389e48e17129c25089e68e070c5408682da831f0c5c0c746f186d60f42347c0fd05b91a1600b80968cdf05c408e41ab8356058232dc2ef0a7118de08d863682e321bc0b84659894e128448f412982521422328c2a706461cec3e446498952128450b44758b9a11d231bc113005d13fe22084fe888b0a541984301888a1374180462f85de24ca30ac111001518360f18ab081ff03fc3b445e584fa11da2e1c5490dd6134430385c307dd01861508ce103de01841ec85d581ee047a2c5c0dd0aed15fe2ad8a7a8a7b0c941fd42fd86220c6c32784d502ce0bf2292c4c50a4914ae25588f28a4b12ac281451f84321032280c291157513ce2ad805c88a715cc229868e89db16a42f243b182ce0ec21eac1e505350f4e14a828f018d0f3e35782e715cd004e310814900260f4c1e783d516f106e60dc8492898306d40cc44b58aa60172005c00b105d107e005841e890b002c3784475801624a2239c00b1209118e005890088a7002c25a40fb801603ea219c00b0a010236005808c8687002c1a143cd80160f32215c00b0ea50fee0058abe87af002c45b432580160c921e8c00b0e050ede005870a81db002c07643658016121219ec00b085509f6005868484bb002c54d413d801604f20e3c00b0a3d054e005853c814f002c05340078016001a063c00b018d04a60058432805f002c01740bf801632e205ec1e50c1d02ee2798a7a815b0d84317857f0b02162c1e240a590b21852037c5530122097202ec607133a15e202dc3ad00dd016626883ee80af169402ac00b0149013e005852480670db450c401f8016045438b401d81ea04d2009c3d116ed002e005805900ae0e5c125400b8016071c02d805900ae004c1068bb10292309a009c0130016071c106805900ae2e2c0ab8c168027002c00982cf029a05240e3805d00ae083423b8bb30f0e1e343c1878b0a1a18dc29587bc8017004c0f18033157202ec259846f073a007c05e81c7052203c40e8865b0c92002c02e8059009e015400e815714bd013e02d8059015a055c0a48c188017016c02b80bf007604a419e800b009e2eda094c05d00b2015c6208149178d002e01d833d07f60f8c027866f1a4a002a05fc1c7017e139a005c1c7017e016402b800b09ce2e6a005c2cf028a002c5d140bb83c6004c0e380f108ee02ec13d8320815b016c02c8057171a05145d0401d80ba016402b8a2b1721004e0098033003a048c32c4033806602fc05d84cd015a2a443c48aad02a6) (ReplayFast.packedGroup 6 0x40c0f181a1007d004e10c80af001a203424a803503de047c07b856d063207ac03082bd09de000c0f480fb0206078c1c780130a9e054c30d82010477203408a821f90f6280451e8317156508064408a5b1482294418b85bd14e1054e16186e50dc610ec32b8cbb02a606862da813a82a70b0c37285b50cae341c2a4855709a2124c2c9814f074e02c60d080b1035d045636b842f040101ae4f08a5714b60d2c503403f835e20bc41b80a511b2065c4394013801a07ac10c80af00860e3c1ce83970746203424a803503de047c07b856d06320af4185828101aa13bc2e7800303d203ec08181e30b6203a40a9803f09a211fc20b86e90a92186c00985c10556357c382831708761e2443a403f901a124c2d9806b0c3600fc08a81d30dae08063f5887483a710bc08a403f93c200fc52b816786c2281a035c06b074e099c210406b85861b8c65d86e50cae10ec035813b8ec604ec17b85ff0b060f0c518413b90ae27cc32789ec80d70b0c3728657034201ac058c317105e17fc43240af801a000c0f48a89043500d600681ef03d2000c10c83390bb6086c0f582bd09de087c01a405190c2274201ac3390aca080408f80f70056176c2ec820f015e13a42458cd307160e3401a80e30662074c22f87d8806b00ac40681e3008608bc141817d001e059c01a8537016204ec1968251075e08ec0288620815f03dc01581e3018202bc551854b0ae200d411e838b072a19c424580450a6a29ba11ec79107ea14d41c68670806b00ac4068035087a08bc0b081670a6e04ec12883af0476188430188a084771ab424b89d082cf18ac31084090026059c1678c8c843f086419c800d03d2000c2ed821b057a13bc0f781eb01f6159419c85d90bb6047c10f84e9092a00ac40681e3072e0e741c784930b261ccc058809306620fd418c845f0462148c31588a31152188210fc02b03c60304551854b092a20341cb839d0ae20fd411781610c56228c3108ae11141086e089827d06d62a4210cc20d001908260ba80d483f328f42ff8a00822b28f44558a4a81d7176c0cd40d5864e15b204bc6eb04a60b0c451403f9102281c3ac8a40801b025c08a85b1028e33842ce85970b420a8c23b8003001a00fc19d80630b460e8c10483a107360e4c407835b026e0354394845d04b2150433c84e501d608640fc8706843332ac64587d318ed07e639a8a9505da07e4644857518fd03ae624814518d9035619c84050bb6059204bc2190e5233842cb821b08ee000c08a85b1028e16742d082a3001a00fc03180650b4603c41cd839306b6025c1188330812f13941d386790966040c04b8331077e0eec22f80d5081203ac6508c97047631e206ac2c30dca05fc32b85d5053a0354187811b05da18da08dcca1047a325a04bc6790966025c12180d50235086e67084770006003403183a3101d08666708115028e11dc001800d00c6168c19c84050bb61e841d181648423281452c834b14a90456108800d99c211dc151800d0402084a075c4091ae632d206ac77b05320bdc220821f1181003606a8729001a11dc09b8218801b11dc147814719c2000c15280f105460a440e880d50e521e3408a82950516165c2d085a302061e7c1c2880f092a0e5c1ad832f001a0eec10d400d874e031c07584cf07ca124c0de83350bb200321f2c4cf074e1f5c0cd83e5001b003420484fd06ea15e43688657068628142ff8a3e86eb239452e89cf134a0dd4503400d8b6a0b0c0d786e50dd6195c30382ed00190a760d0829d0b160c3c49b89b8801b21743ba830f001a15e2197c535077e17642ee80970f9a066a0d0c8d3117a0b94466411b91aa233c17288be81ab0a440a3828f051611dc00181a1026e035408d82198966092a06acce108ee000c0a384050f420edc145828f0522299c0d0813701e20a8c0e882a50b4216742d185b1065e0cd422c84b908c217740b28495073a15541d382190baa204433f80d50f4511862ef8461049512e60e8828b09ce17740b28495082a1c1c32e4415858617543758811143a1e8a197c20705220a3c14585d90bb60cbc29a8a3302ca12541ce838f07ea0d6c1d388911146102437d84b9143e295c523841509ae16e237dca250df6268a10cc2190761224614885a70586175437286eb112219fa10cc13b0baa0864310840900da13f20d0c0f119c20a8c0e885a10b2e168c0a3810308ee22cc08d88b7066a10b40d081bd091b284c24648b78bb214d445b479f8b2e0e741c6879e916f22dc40685370276094c12a86071aca23442bc84090aba2742468c29d094a162a45bc80d116e204433f84f9114522de207825304aa09b420486071aca0d142bc858b0bfe290209dc811101619fc09d87a2916733840a38477101e12b420248af8a9e14d2456c5970b4613a424948ab89aa1972448c607112122a657085678ace294a451ca9d14fa2122450c875146e270c1c4899e913716d40fbc1f7035d214e21080c68c4318844d146458efa0b7a315c06b0b6a07da2b2c4eb066108061008330882b202c20789d884371054015821a854321d451b89c30c5627f20e4c6450505068623b80f1065903ce0e485cf0b6207742b281a101e507de33f8afd101507261508a61039203ca0c8c7c906461a3a028c1f702ce004c02882cf0321004e0fb801312dd188652a887f139a226c51f42198eee))) (q (q (ReplayFast.packedGroup 6 0x1314423804f05e9008600385f10b62338423b80f10b4616742cb85a105461fbc2dd80350dd2018c02182910041010e23b8284804316c467085a1000e168c15180f108ee1fbc2dd85970b3a00d43748063051e008409b824b08ee001c07887ef0b6233842d182a30b76167401a828f00420a2c40681030be21254028827b037a0e7428284c7082a010a028c321000d010e03588a3012e09b430383450af215740fc402199c2165c2d184770db212bc27b8387018e1e7c2718020806b1b6455d82910be20c8455d84c90d9a09ec0da81bd033618a41f48504803f12bc40740138f8205045f28c35047e30ca006c43d0161001e0038cf1001a07ac3e581ef03d2004c09b82190672176c00f84b3072e002a00fc20f04e1004e003814b054a00340f58cf10f9607bc1db83d9070a007c27580130b2e168c0de81b8803f038c0064013826622b2003c013001a007c08780070646082419882030ec9001e00681030026007c0878119000e12cc33c80e3065604d418c81e309ca00d43838c47041e05245e840358b6a172c3718cbb0dca195c21d80d5004f15243b186ee800f00d400681e903de004c00f8061065207ac118832b0632171c08c82bd020616c4074804300da167c28d8027070a0d3421984d10162108c19e8007015e0144330820108121fca028c0510e5502be00781eb101a078c2a4861b015e102408d83f88163083c1d2406d8086003403081e903de004c00f80e90632046415e81e30b62121403680b10cc208043fc87e70b7a26ca036c1e903de03a40f58119057a040c0f1806c8087003403081e903de004c00f810f065203a40f58231057a16c40798042822716f435340438c32121201ac00d03d207bc009801f021e018419481eb0656171c08c82bd0206078c0748043006903fe66d84e880db16c41398485087e186403687b90e6e1e7418782da80db0b0c37286570f5e0f2c3d94043892a08c418c85b10902120c23d80f30f62146c00780270f9e010c664833d10a5010e406804300d61024036861a808716d42e581af0dca1b8c21d865719761e2406a8d070ab6010a079c51700aa00fc45380710b2103a61068cfc80c3004c2e3800d057a191201fc517059a336c2b8401f801a07ac009803f053e07a415e84ef003e018411883290cf203a417185930b6603ca074c20500190186074800c807f004c01f821d0646013c09d801306460034256877d032100fe009801f001a0af42d88115007e33ec2ca859b0b3e081407f403f822a044c009801f001a07bc0f581e903c600fc2ca859300c204ec18c81530bb60034106833882a705941ae836b005e18643d2815311461ae43f341538c9210bc01b413b8226003415e813b0bca0dac2eb8164827702d43be83e6823f0efc234403f807e003208ac49500c3044c009801f001a07ac0f480610b2616cc0718329046203ce18c81e3041a03ca07dc5cb0dca10ec0d7880b092e1e8a079c4e50672176429a8a3303ee1c1c451840916de357a074c20505b9038e106833080c30034009801f007f0af4322832b026a00d200fc013001a0af42e3801f09de00d610282e2803f004c00681eb03de044c22485c7057a07a432283290462083419c85d90ba6176c139821b004e02e42b882cd0a35004e00f8137001a00fc00f8013023212ca00fc013006a173c00681eb0f96086415e81e9003e004428b85b103de03ec2d285b3021e082409983850232040c0f1833100c2122c66f8d49048e15a40ac814f060618a2030c0110a2e0e1424a8397089e0e9c1df83c101e60c94032839d00d603a4057807901c6027c33d83af0d120182079c31905861b94371843b0cae32ec0d080d5847a125c37c85ec80db03cc03680d50acd03ce10889de8087270418788d6806b00340f587cb03d2004c00f8385043200d4021833081ab0c3c4e14043885a13ac348848a806b00340f781eb0f9607a407d8013003e0e1408c8219057a078c2d88043066210b411884eb08be33f401a837501e61a44249859301a903ce18c83a70c8613f423f83a303a500d628b803481c7275417289d2815f27dc4eb8a470696292a030c1f9092e28dc523860113f9010e24a800d03d61f2c0f48013003e0e1408c82190206078c02180610b260cc418c80af074e03561cb844e815f0b0c3718cbb0dca195c0bf843b0b6a06bc09d829c80c300340f581e903de1f2c07d8013003e0e1410c8331085a13ac3488492808700340f7800303d2004c0878055043207ac19884eb0462117c01ac45d042d004e00980350966003409b803f841e092a01ac219000600340f4804f022609f41b5879b0226000c00681e904fa0dac0278013043207ac0f78495006a172415e85b1007e1c1c27285c906720ec42e985a506b2145c071800f081205f40218ca3193208fc5ff40358026172424a8113000600340f4827d009e086415e81eb03de078c2d88035007f173c02b80f2806b0ce42e985a50a2e226a009c2190006003415e81e903d607bc07d8035015e047c277806101ee15b406a8319002620340f1803f0c36054c3308115040328042528a4a82a708ec4068200807f20340f1803f01631cac356842f13a100fe2da810303c60b0c37286e30876195c65d803f0a9e106c0a98593070e0a0c1d381a1016108f64fd85ff146900fe16186e319761b9432b843b0b6a) (ReplayFast.packedGroup 6 0x252200bc01b0006017c0708017122a0c5442540e18252000c00d84a910ce0c544a440178036000c02f8381052208e409482c30dd61b8c3038cbb002e1d6c4ab88230eae2114188827d0441005e1428315002e0a0a068c5b5095206ba02fc5b50252006c00181af09521d9a00dc2ef0036062406884a9000604a4148894f01c21b5400b80030b9e12542d78aab08920bb447884df142a0c8c2e381dd0a36151c02f836b02d9038600187550ea208e42d3825504c232ec368894b0aba29fc36b86fd036205f2068c2ef0252006c00180d109520702068c4a9000604a42d3826d0682244c1fe888f00fa02b60ad81550325006e207818902520b0c37586e30c0e32ec00d830d062a0c4c1fe80ad01a2214438e871b1076211400b884e81a30c5418980ad05220c3416186e3197616d407d80d110fa0644070821506ba09642ec85dd1522218c35d8ad481a30b0c37683670dc632ec37586070dca0eac2da857f01de157c27d894314f61c84068419185861b94362887d0a1e14fc1d6886481f70a4416186ed06ce1b8c65d86eb0c0e1b941d585b5042219f4077855f09f6250c53d871901a3069c07d40ad85861bb41b386e319761bac30385b500060ac43878711100a157c27d894314f607140d38a7280370b0c3718cbb0dd6181c372840f0006169c05681bf0e861d1448d801b0472211400b8220815b0b0c37683670dc632ec37586070dca0eac2da840f000604a42d3819104720a440688531042219f44c886d5015a01e427d86b3128610942af8561013e0f7406c84d5051a0cfc1dc813f0c95064600182b10382109411b87e283130bbc0018129031225242c08957122a208c0e1819105850626001812903d2025418181890413000c17182910b6a0b0c10486eb064628341554303800604a420781898b6a1dac2548188855728a427982208423000c18141e985de000c094832f05560a440f48779046a16d4104867d05da0842197c12903d2103a104c5a70b961b941048859003504a62f8856b05de04a2167c1e50cca00841ae858512ce2a12094c129059e11dc197823105ea0a9c47082fb04150cbe16784770252169c136840f068212840ad81551222207441f888a864f1c5420742e385c60722094c2cf08ee03d4094838105de2494185c4a7081d04a6167847701ea0c2c0e481d30c1204a2185c2cf08ee03d417785a7081e09b41a084a702b60554444890f107e206a094c2ef037d03d625884c50be214ac292863306aa0dac08e802301ea118c09443038562197c36142f591160c5c40e42e5850a18fa171c609037d0b3e28082cf00060aac2d382ed02b60bbc0aa881511060ddc47442cf80060af620782ab85da0bbc3c142a58cb20bac1d942a385da0bbc25388ea84331e4c10c406d8b5e01b208fc517023d00ce2258032853f000c2c4429d893613fa14cc00308b507060e083fc815b1b94375836300350256056891a8037206446588fc802f08a404a801700360a642d0879707510a6652281cf045d0a1618a830d108106362d7818c83130a1449140d18876088431886030076143c36285a706be0a641798189129e1db411086c50d2e1c944a280d1097502b64a780ad12550a6636282990313156c0c442998d860982142c4a701490a0e43388730afe21c20c6c5cd0aa2063213ec67d120d09ee48b8361124d09ce2e3812f08a2106a138c1fb04b109362ab86c8849713342f88573096204a2123c221062a21f44358877104e213a121c231081d09062f88323066d08fe34283e0847b1324312423b8b9e0a9c1918a690466164c31a4233854e0c8c26f8233021d02ce2f884c50a0a142425580b284631e1c3b083151005087e19181fa843b24ac48f8aa51245084611088e9042223c210dc887061e23f210cca63111d08462da85cb0a4e15fa107c07d111d082e4468317103d082640d88cb11fd07e618a830d105907de18a8313100106a613480d90352344a0f7c55b02f907ae0e0882083d30bb43d641d3894e07260e483150626201a0e4c889062e206a0dfc1bf1031070618b8315111d06fe18b8315110d06f624f867280af173402b41b9867a0fd20a9c153107906d61de80c683430f3c30141918dda0d9c27d417f89521e2a0bec5a70be9059e1b086f482a712a425088c2829727dc1b089d6828f133c4b140c5800e03140e4414183fa07fc003413b82ce278209bc24d116104ce2ca8682823727f42528a468233238c4a688da822b172c372865708762bf424b8a2113b6198c4ff410f8d1e05e207dc2691a5d03ce2ca85fc81e30e8c10940e98a1a14ba06ac57708460d0a058c8dd0ac625dc38240af8bfe0f7c1b089d4812f03742bc4093832a06fa040c7d7033101b6265803480d70d4c66d808080c31434296847d078501461658486809f167c30c80be8087143401040358b9a109a010c5a90c79007e4da82da8027102435185e8800f074429a4003804225c400386d9028e07bc2d88cf107b2052c2ce8035012607a40018043101a007c09b81e300c2013c451806d063208c430d827100a2082c00983b30e1617042ae85e0809f078c2f8804f00d5018624a81e300d601b418c80610c3501b62f881c080d716d40f180fa80c3228c4068495095e0144120821e80a31ddc50389a50bf22202027c70b0ff611c438a4021800e2aec10680208087)) (q (ReplayFast.packedGroup 6 0x24c08b806f044e02fa049c1e703da185423940278006009a02fc3bf06d2145c56d40538122153c13f804706de014c25f83bf10a9011e048854f04fe133c2904027804e140402f809d004e024c02340a58b6a0b0c0d782f70dca0ad42c183da8127133c048819b052204a417c4027808e02a422984b1004e02a41778093008e114c24a85b5014a0bb447540a9804e017c04ec4a90ef2017c1778093084a08dc092409385da23a2024c25114da0082013c047004e01242f8832108a601b418c84950ef21b7c03d404980be12a42da85cb0dd6181c0248779004e011c1a781870126027418c8331023e0a2c5118568813b017c2a484d505da036a049c027008e0d3c2da85cb0dd6181c37286970092153c3bc809d06620a2c14785790afa155c21181ab074e0ef41fb836f07a6196c27281870a9e133c1fa80930332058c0af87d702e610fc16684c3034a184c06d40938d8e024a04ec3190a920fdc32d40498ef2009c02384cf002201ec2878049092a0fdc346817f02a62aac08180bc804f011c0138453092a2aec145832106321de42e182c281030b0c3758607060e1b9421d85b50a1a125c3368a7f0ec61574297852d01be35340654049858614cc2ad86e50dd6176430380d4804f01242a7802706ba16a409f82c30dca10ec33680808093009c1ae807b027e1452013c04701de133c2a788c90b521de42da813f0b961bac3038027013a012419880dd05160a540ba85790aae033a04ec13f0a9e0c643b18080804f03bc09f802706621de414585b50a9e172c37586070af215742d4808185de0272013c779008e03bc267854f06320204054818902060664260832d0512085c0b0859f0b2606dc24682a5004d06262da854f0b5204fc2e587630dca062404e40a9850207440548544813b23d44a08927013a252a077c047099e1de409f85b505861b8c65d807b02d2156c18c80ee8313195c175858710b9061e08b8af8814f153c2678d01067a286c0534179899e13041b78178830716bc291859f0b4209ac02b8111073105e62678199117219d2040c42d010104fe3d682eb01b104ae1cb839d0cd104a6054856e81df1b9421d863106ba1bac30386c50b8a15dc2bc83a708460a2c51483ea800b001410940498b421fdc28c8517011a0f5c07780490ced03be28c85170b42153c267812b011a150c1f940d9894e12a449140cf8a9e141c0a782230369027e1d588590d6603bc4a18a7b09f61d1c20581a880130c3413040018d6613ec4a180ef0afe29ec26a84db01b209a41468d130c960004004813f019e0ee404f411f837e0f5a07dc9311246126448940dd82f20abc56f40cd847a08fc680409d89aa16d425186f308860b0c3408549074e1b942ab82c90dba053a041c1890c45011e00180dd019a020c023809d05d6088428780fb092a047c1fb8cfb0d1a14e42d1886f042a2b743df411f81ba02741758221019a020c02385a907ee14e408f855b15fe190417e84b50e1103ee06e809d05d6088429d8778813b03740668083008e03ec179818703060fdc0948197093a261404e8830832f033406e8833132a027618a809c825304a4478418781ba061a07dc0cd01ba011c04184cb0b6a16a407d825104da09540d783af069212540cb81b1131a20d44ca89690fba0fdc4c241b18b522b84159824e81bb000c17680dc832f23c413783f711d9060e4cb849d07ee261a06ec0cd008e16a440b84a9081e065c06e80fa823f251441483891215036e17788ee819b17c40418193008d020e00182a3019a000c16186e50dda195c34b836701b6073c175822101060c6c0c140db8006140415e40cd80060a8c06680db008e153c00182c30dca1b8c34b8cbb01ba103c0d181c10392110c0d885a10d3503762a78291045219f4208811f04c607b429e83fb077a0c641338160819b036c0238003098e119c06682bd092a17c428140db80060a8c00182ed0b6a03ec0d7409d8ab616a457081ef052e03742fb4083800608842da82c315fa1b9437586e30d8a181c65d80db03d22bfc27c840d108a027404141e980061de20e7c003030e1fc43f281e9039e0c5432a883283d316d40fb81e91132185c44e4187800616d402385a90586065c0d786eb0aa6061c2798221062a20d20cbc0030b6a0b0c0d786e503ee20540cb8882839f011c2a985b50b52103c12987f109e6073a0f4c5b515fe073e4ca861712f506fe11683fa832710d426386aa819b17342a984c708ce03342c7858d032506c6335824d0975068e105831504160c4c40441938452068c0e78263064903ee0fc80fa830f1f1447c418390522514495894f094624dc2e881830805011e001804682db213446589a6808f0bbc0234051830e180a023c04711d2005c0f18917092e1abc65d80511235011e0c9801703c6169c023831505d61b0466c802104a212541ae83610b0a143467582bb020605b44bc839f132609bc4c1416d913e25e2023c193008e049400b81e3092e0bfc37582c30d5e32ec25488f1129e014602886d6824b0bb447a4047808e049428087e2824b011c2f8801703c611c428083171129011e00b81e30d823364010849506ba0d842868927098a05b4092804712c1064e17782ed102906461d384ba83130acc010417d90f20b0a094c49d11d903ee47383111029038625486d480bf0bbc55b401b8952) (ReplayFast.packedGroup 6 0x1b2c37a895e8017005c0058031000601cc3e486b5081e0bbc2538748802f005c018800b000615cc03987c90b5201bc17787130e821d3c180874c802f002c018800300e61f2435a80170066103a00bc00b0062000c03987c90d6a005401281f1004601ac08e8017081e1254346406b806201c403984cd033a00c403980030f92002c35a8015017202d401184e900d6112420784950c3a0e2c323406b8062000c03987c900161ad405a801d0cb601ac24a8aab0126054a035c031000601dc03a85490d020c642ab88c702b20bbc0424031800601fc005806b0062125422981d30b520bbc0ad8155094e222440d892104da0b041a088ff14ea063a03fc06b001601fc17780ad08de103c0e482b10346020431c817c815b0b0c20782f5034608c415382fa80ff00c42f8800b15760c8467c8a79051e0c6419580cd00b303b402c406b8062002c035849508a617c40c9806f092a131400b87bd03e200a4065811d0265016602c854880d70bbc018800b0b5201fc037806b048501fe2f8832119f229e419582c3019a1b940368261044214cc14f406b898a16bc2f882a70c160c8c11d810f145200d410180168063000c03f800b0062036429b831303ca01243ea89d08063002c1778031127a0b0c2078219054e0bec4a58081129d00c603f82ef00160b0c37286570dda0d9c20780ad061e03543e4832302be1b8c65d869701ba11bc03585d1128200c44a240ad911202b444640d591fe240c056c601014b0544201409383ca1b2c1c8804880ff002c2d4807f01260bbc55584a903d62084136834107ee02b41078912812701fc00582ef014a024c44687ff0b6a13540e1837e814b07ac207409380fe0bbc161840f0dc60c5c65d88290062209203fc00b00fe024c17780d4812701fc0058093092a1334555844906aa05940b8811106ba0dac23a823b0442253425482188127125418981e50d96134c024407f801601fc16186e319760bbc44788950062224a03fc0a5001601fc19184df0f9200440ba809304460cf203fc2ef05861bb41b386e319761b9400582c7081e1dbc10c89030e7a1cfc335840307fe13540e281a70a9209d403f40a58016036c16186ed06ce0bbc447888d110e135405240db899a16bc00580db054e0c8c3e4801102ee0b0c372843b01ba171c2248a1500ae142c08b89dd0789037607e87c681b7002c15f82c3081e1bb410c830f04360d9c48184d50d66210a06ac4a9111d033e3658220814b1acc44a409f83ca01262d48048812b10d4263854f07d60e9c0b58cc480df18cc302811d005207c403740858dee0882037c3f7002d01a60f6817b00d211cc1b28451020101a61dd83691109003602680aa8017000c005800d00d211bc2e38291157601bc2678091156215bc25e81e703da081402986a903f61194091819e80df000c03782c30dca0bbc04a806b08da020413d406f800600ca034c00d0016000c11c8291157616d433c8069099e2ac425e81e300a62bf403d4069800619e416186ed06ce1b8c65d86eb0c0e1b9432b82ef012a03ec04f8031122d0036005800d0a0211bc177800301b20b0c20786e50dc61b1465d80690d8625741538a0d151e0882034c2c30dc632ec37586070102000c11c80690ebe2094422806e80d724ac0408926801b002c00685010522154c00185b50cf2172c37683670dc632ec37286c50cae103c0358085014a078c12c8215043a033c4f185fb1271033e55a8221141a00c436a406b856a01aa052c94b126a249c41284d703161242042c5cb0dca10ec24b88f715fa2094037c31104422834484406b8cae10ec24b83c311ee160c18a82b70796216a018caa5010100360058017041a081400685c70d522aec035800301c200c4361406b802e078c00186c100670bbc06c400d8a0216d400b81e30cf204543608a0d00061b0c006803184121afc15b80a4801b1b5438b849d0dfd002e01884cd0016154c095836f006623240378146801700c402685010522003424a838f072e0e8c256806b0426022c0fe8291099a02fc0058111005e021419c83310bb20c8c13840858522154402a808504b20d6c1e08739038e0cc2035c00301c60c6432d8548801b14040188291009a133400685c70d421124343839b07160dac0888489091e06ec03581cd042501ae0f380fe801b00c4148804d099a003403580ab011701d412b406b83fa032c0798212801b140401885b505220134266800303ce02ac006841106ba196c3d280e30cda0c64035404d811607b40318371022e0132065c029055207f43b440ab8de210aa018c0310aa6132c1b788c907ee140414880030cb602ac13f829304b2023c06583a3073a084c1f581ff03fa002c2db80f70f92076c1de8739018d032e67d89610d1902ae2a984cb06de23240f381ed017e038c50c8319092a1522018c01703da0a4400180ab0b8e12b42248a8902ca1a1c1c58031023902ae280801703c6000c2da865b015612542e58afd0dca1bac37686e70c0e0d9c21d85a9092e09441238a0d02da1b5435986c28157005c2da81ed03ce078c054800d06ba0f1c035831901c502a61488a8880d71abc65d85ec801b16bc0b285950b36168c226844b017e01ac66d80ab00190276287860e8127153c1b9811f0a9e0db41df877e810f153c66a814f08d2021c20f406f8066133c1b78cfb0d1a)))) (q (q (ReplayFast.packedGroup 6 0x4e0018013125a28245004035840200f43068496803316a41288ceb04c21b443828035000602041b0803303c62ac409d81f514221ea43d38019135500d600185a9125a1ed43db8a07135e280400cc0ad0dfa15e406e854c8023003c00280070006002c0088018805708844b2890d0a3e225a014c3df14220d844d4872c803316a4130870504a20ed41d78409017200644e385bd0a9a125c01580e8803302e42d4825119d609b41a28019092216a4130870504a20ed401980170d3210e428e85bd0a5a15342af80e907c6353406f401f925a26bc1ea88be801f002c0038005003e000c09085a9001e217c204825104c200cc1d78705007a0204608838f074604ec01d85f70966303c5c3846f125d007e00380050016007c2d482610e0a094c2a9800310be048400784090052304433082010dfa17dc02e84f1149d00a620485a904da0d9c1298553052212541848028803f001400380030016217c09085a9001e10241288261075e0ed4382801f182219841008537092e1b5c28685bd0a5e0794143401f8016000c42f84b30b8e1fa400f4005800e000c00585a9000a094413083af0e0a00f4040803503ea2824508403d8b521984100866d0dfa052c27880ac806b16a4130870504da0d1404080af027607d40a58a7713dd0016003800b000616a41368367000a004c4f789f702a205542014013938e14342d4826d06ce01dc22b8455010a25440528946800b001c00980050016000c023801f00621f240ba84df045a08ac19184cf0a9e017c04681b880570ae41434005800e004c00580050006217c2e386510242007c148803303c6264401e821306620b5c329401f805602e2002c54f0006171c328812100be007c14880650ad60cc439c85db065205ec19e8035018e0ef43088069000a023c16b82d30e3e00ba01ac08901ad007e2a7800310be16a41308705006a0c6419485eb0aae007a01ac54f0006217c1988445051e007c2b884130832175c022402b8b520944675801904da0d1430080bc803f16a41288ceb04da0d2405e80b9003206ac22181908027001c2598679001616a4272870718d606b41368347002627ac0a285bf08f1004e0a8801e800f001c005802b002500a652786e119ee21fa009c5a908120984382801300520154098803505b9015625684490006175c139866f0d0d00ae003800b0b52098438284090026171c22484ad022a02ac15481fd05be00a618c85ea803b096c12f81d5043d001e005802b0052018c00e807f0656153c265800306de001c0a088c7040e073200cc95111aa07945414007818228e438082dd000e058c0968018803b007418c83f70b5235743838054803b0be42a784cb06de0fdc383801c805300ac014832b00ae01bc03fc2910e7101be06180c106562a042b881ab045e00b428b8006805300ac01480638646015e3e487310f8d00a6005806f005211242e385af00fe0a44256827308360b5416b805703da018c109407f8892171c2e685af0f7612b4139841b05aa039402b851702e2018c1b885dd06a2058422f8693083901be00580290bae0362014c70700520c642d482610e0a015635185ec80530be438380031502175c014401d800601540a0870105ba00740b1402980aa050438082dd026a007401480c502c501562d482610e0a09441d7859f0a16231c00e816306ba0df421c86fd0d3100d610387388057002c015803506460ca4195817906de04440534035801616bc01a85c7089203cc027c4ad022a02aa01ac5af00560c8c1958329063217343838035009e07f416c82d300aa045402b80ab02220e5c4344055899a22e431680be809f16a413087050b9a032c0268065009e0152032c2a900fd0156055839710d2040c088806f00aa00bc0328101018d032e07d869d01de04542d780cb053203c40554035899a16bc1488295006a22e43e780f7022a2aa201ac291052a18a4203402b8b5200ac07e80c10186061c1368279068e0d241bc85710ad200d409883cc806b061c06080c30e720a442b88569023e0d942a78035034a05042c98182806b139439c828b018213342d780350b9a0b7451c8701131e06cc4578cfb0b6603ac10a849500f2092446a88c5024e233a07ec02b07ee03f2015c4cd01b203f406080c30e721c8c14885d9005605d43e4402b8ae206ac1ab822f022a00b4015827681fb0cc41e980ff0f9203f417088c7022a040408f40ff852203fc07d88c71502050208ac11706e221a2080c3c106d60e0a07dc4cd01f503fe26682dd01f706cc00e819881df16cc2f640e180060382043c54f0be22aec3918599051e0f4c07683bd010e0fba036c18d0be229e403680ee81e7173415481fd03ae07744ad40bd928e28f44dd88cf0a1a02f2077c5f1064233e419580cc81c312ac22980f481bb0a6c18e831f03ca0dea06dc5a9096d03662568449152205c41b583cd025e11d2028c1e500a10356535890d062a2122067c0cf112e0c3c48640cf86260c3445840b9940224b445f804383ca010a05ac5a902ce2472056c55d0bed020e28680828127356c336408580420ae416d40818b52094c12882ff0d1219b450083c912bd01be001806f042501fe0f388ba80ef16a466c86f50572257a037c1e3006501ae4a680cf023100ce2d4825305fe125c024895e80630d7400bc5a9002e1bd446f40178b52) (q (ReplayFast.packedGroup 6 0x1b3c0f18a7b156200ca018c001004e08d2015c00103be17c40148099006601f401580310c0a14940a6815d08522dd2019c00113962472018c5f1000200ac30284ab0a4a10a45be814917c900ae42f85ee805300a417482ed000620aa014c00110720bbc0018814803300644cf82e912b1008602080f7032a047200fc965061a273a00ec1690e12181c36d89b3012e1ac200dc00312be000417489a08033000411a40158aba170465d82c5002a1b5a00bc5c104a217841da8015859603a2009c7ad12fe12944cc400f81261bf2006c1e5000623ea002ca990003000c00280010eba0bbc3f340018006006c00c8005131600842da8013002a000403d857f0da61b9c25485ca800300140108013002a003c11c8065141a034417281810002125400686ac800310942da85cb0d6e1b9437586ed09b20eac30383670001004e002800f0b6a0a440108013002e01ec2ad83f7003e1ab430b85cb0dbe1b9437583190d8a181c00e87730095007600286ad003e18ec17b82e50b06189c26f4017801e004c00b83f7008d005e002802107ee1ab416186ed06ce005a00cc005003a295c52389d9001e25641f6801914aa2a4c51b4019800a291c52b8a0d13860c3400c401d800a003c00983ed12b20fdc148801d0122133c2908ab0803b001452383f7023627f452b8553052221d418a801d14aa1c0c0ec855b0b06078c3c08264803b001452388750386046c50682a08027004c00dc501001d004e009800f000a0a4400e8021003600dc24f8a1e8037001400d4023884a004200dc01b06620c6401186670c5d008e3cc89d9143e294c21284d7150d00864a482ef148d007614885530122014c558801d01c5006e4c58a5680270014009898b006e0b0c37186ed19760d9c01b865b002e1bf45214013948e287c43a8a5714a606f41828aa4801f006c2f88013001e1c8c67c8a790199003e007801b000a0e04207802101ea129c00f4021800a128431740138026003c00d85f1000a16d4010845314f212543a981ae804300141c0830a8027003c00d85f1000a007c009845315760c843918495051e0c6402c4013800a004c070862e803f0bbc4924013800a0e042f8846f03260c9a007c01b001e007c00283ed12b221d407089fd0026270c51b8443021a111c0ad82c0803f17c455d8cf90e4629e414783d309c2033407683ee801f001452b8005143e0fb400d800f04aa32ec52984dd0df9006e00d801f000a1d9a00dc01f000a0bbc4ab801b12a6157434084d5127d007e0028a47003e00144ac401f800a295c00288db062616b400cc00514a615743cc8a8d09aa28da00ac0151229005e17788230c9a24fa00ac2ef13b1004626b84f5060a1bf2005c45d04b500260048b9f0292305a004c14502ae2e2a002c00b00060014039801500461dc43e4879d001215cc393811d020e0044148808b0822078c04e87f8802301c400a802500e61f0c0f881848013000c00580050ee201cc3e4879d061a1f7c00487f90a1e0044148808b03c60082008c50f0ee21f0c39b860f00a2040c08587270e5e1ee2004c00905221042004c0030ee21f0c39b87fd061a1c3403385a903b21b2c0048049004200e43528155020a0544288851309f617ca003c5590341001600280030016001c280800f8af6033a003c0030016001c1488011001e2544110801f0632259400b80190aa6109448e401f8006002c1488a29002f25942ad895f12ee005c35e870508020a1c36b400f800a001c00582b5061a0be418c8323001d005e2ad85bd016210c42f3806109ae135421281428023001c00280030016283406a801112a2259400b831900a62474212801992ca044c4af401785f2001a008c00b000e2834002830d139e26fc15a800301aa014c4e489ab092e157405d4007800a000c005868b019e0a9c19187c902be001c4a889651056225c4af817702ea15741f3894703e61a5424386cf0bc5001e3e4815f00160c4c15a88d511ca237c24b855d119e1a543574005800a17c4001800b0b52001c55d8321099233e43918a790ad60a2c18c825504f2359417383790022040c051819900f2057c00b802b010e033200bc2b90fb604da008c5f114f215ac2d4800304aa0b9c1288ceb04da0d142298495002200ac03680870052007a008c5f114f215ac2d48abb04a233ac136834508a612541478723002222c40f2872d049626ba008c5f108a612542b5829b03ca233c39d85ff117d001e0028501000d003e4e7842f1391001e001800b0b52004400b825505ce00ac0038a2d020e212443f851f1025001e0058003000a004400b800f0be216a41288ceb003e001c035801906c2032445a40198b520954173809f0442259428f890c802f1fa42e382328023002c00280110006217c08180311509004600285f100220c8c1998013054e081c08740138b8e1942008c00b0006001400785a904a233ac00f8007095e16a400b8033017a0d7434c84430022025405a40118b7a020a003c01100660794003401190560a7449d40078a52001a007c00501c2000c005800f054e0c8c08782070481003e2d4825104c20ebc1da8705001e257c4b284970aba1b5c351828701d1003e2d48251075e33ac16788cf102622c418088c4800f0b444624005800a002c00785a904c21c1412883af00220a440038409006a004c00c83230661) (ReplayFast.packedGroup 4 0x7600d800f8cda03541f68cd680171124256809b022200fc1b8836b07ee002c016802507a1002e0008019004e0fdc01f873b003616f422484ad01360444286800306d60d742048291071619b4276846b0d5e165c2c9801d058a002c01c847301d2007c0f981e1042a1e14370800e8033000c000801880170444001803f06e20dac3fb8039005e0894010800a807f02a4548402d805a154428c8042804b15440128075016e00fc0204043844e010200ec01d0f561f9c3e8805b0ff100be017825d1301010610b891902dd00f61898042806b00c401a403b8bc2098417840398892013a002c005002900de08583f0806b00040ef400d801a229200ec7f50ac61fe2006c00d133d005e2d581cb05e2178200ac00312b2000c4b28001003a077c2d488fb003615743ca80150d9e15e41228016803b14040018959000223ec4a8803512ca007410a8039045208842878add09aa251a00ec00312b200744b2829101a6000447d803b0e95007601a8319000600a41f68959000223ec2e08965006e08842ad89b7003900de0018959006a00dc148800111f610dc01dc1e30f2a006a01bc3190006256400088fb042a00dc11082290073243406a886d1aca1a7a01bc001000623ec2e087e10db500d6001895112b20a4400088fb12ca006c00a855d0f2a))) (q (q (ReplayFast.packedGroup 3 0x1a008c01905de001400089a50a1a12540958033084a0044256803712fd004624a8001134a00140088988801300641778001002e00a42298321157614041d184af027208340068008802f000400c82ef134a060400b897f003a0ab418a85f10002267c4d285ad003e00340c689a30ab200ea00fc3150b5a1fb200ec01905de14ac1fb800f072a0e6c059802a802f006418a85f10b7a157400b401980620052007c003007e0dc41ae80010032009c00d800b01521a1c08e80f901ee00741d4800e803b02a43438003007e0dc4005811d01ee000400c8027003616f41b5835d003a04f420483190c3e009c00d86af0cd9) (ReplayFast.packedGroup 2 0xa44005800f024225fc009810912de0284073821307463022005c01905de0024002800700520c5400089a5133e036c4c440078002006417789a5001200144cf878f007a00d41488011000e002c02689890156127c0f38ab1004600ca003c291133e14344bf801302160fc44b78ab1008e15bc0f189a3042a)) (q (ReplayFast.packedGroup 1 0xba417680148003000400c82ef0035000600c82ef0002267c0038029020e0c54024800d00320bbc000899f001200140038029020e0c5402481e30386) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24317 : (runProg 6 (evenMask 217) (s24317,get4 s24317 0) p24317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h63 h64 h80 h84 h94 h96 h100 h109 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4922,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z969 u115 115),(R (R Z5781 u115 115) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1990 7),(R Z7038 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨Z269,(R (R Z5054 u120 120) u124 124),Z269,Z269⟩,⟨(R u71 Z1169 71),Z6028,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2222,Z7599,Z2222,Z2222⟩,Z3690⟩,⟨⟨Z436,Z5331,Z436,Z436⟩,⟨(R Z1472 u61 61),(R Z6348 u80 80),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2502 u80 80),Z3880⟩,⟨⟨Z652,(R Z5475 u114 114),Z652,Z652⟩,⟨Z1791,(R Z6733 u80 80),Z1791,Z1791⟩,(R u57 Z2940 57),Z4344⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4945,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R Z5807 u115 115),Z1049,Z1049⟩,⟨Z2024,(R Z7197 u80 80),Z2024,Z2024⟩,Z3390⟩,⟨⟨(R u7 Z305 7),Z5218,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1268 121),Z6104,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2252 12),Z7729,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3756⟩,⟨⟨(R Z489 u76 76),(R Z5374 u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1574 u32 32),Z6448,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2582 u52 52) u54 54),Z4105⟩,⟨⟨Z705,(R (R Z5501 u115 115) u124 124),Z705,Z705⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6780 u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2962 121),(R Z4534 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4973 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1081,(R (R (R Z5835 u109 109) u120 120) u124 124),Z1081,Z1081⟩,⟨(R u57 Z2086 57),Z7277,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3521⟩,⟨⟨(R u71 Z330 71),(R Z5277 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6200,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3789⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5392 u109 109) u115 115),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u1 Z1668 1),Z6572,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2761,Z4260⟩,⟨⟨(R u12 Z765 12),(R Z5573 u114 114),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1909,Z6858,Z1909,Z1909⟩,(R u63 (R u57 Z3031 57) 63),(R Z4603 u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5022,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1129,Z5886,Z1129,Z1129⟩,⟨Z2175,(R Z7468 u80 80),Z2175,Z2175⟩,Z3611⟩,⟨⟨(R u71 Z363 71),(R Z5307 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1390 u92 92),Z6268,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2432,Z3854⟩,⟨⟨Z603,(R Z5412 u120 120),Z603,Z603⟩,⟨Z1729,Z6656,Z1729,Z1729⟩,(R u63 Z2834 63),(R Z4294 u115 115)⟩,⟨⟨Z859,(R (R Z5750 u120 120) u124 124),Z859,Z859⟩,⟨Z1954,Z6911,Z1954,Z1954⟩,(R u63 Z3228 63),(R (R Z4675 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4929 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5790 u109 109) u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1996 7),(R Z7078 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341⟩,⟨⟨Z289,Z5198,Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z6044 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,Z7623,Z2236,Z2236⟩,Z3710⟩,⟨⟨(R u12 Z453 12),(R Z5335 u115 115),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1497 u94 94),Z6380,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2506 u80 80),Z3884⟩,⟨⟨Z663,(R Z5479 u124 124),Z663,Z663⟩,⟨(R Z1817 u115 115),(R Z6749 u80 80),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R u57 Z2948 57) u61 61),(R Z4352 u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4949 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R (R Z5818 u109 109) u115 115),Z1058,Z1058⟩,⟨(R Z2053 u36 36),Z7215,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3452⟩,⟨⟨(R u7 Z317 7),(R Z5229 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z6124,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2261 12),Z7823,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3762⟩,⟨⟨(R u12 Z503 12),Z5378,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1584 96),Z6468,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2630,Z4192⟩,⟨⟨(R u7 Z714 7),Z5538,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1873,(R Z6787 u80 80),Z1873,Z1873⟩,(R u62 (R u57 Z2970 57) 62),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4977 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u54 54),(R (R Z5844 u115 115) u120 120),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 Z2112 121),Z7289,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3545⟩,⟨⟨Z334,(R (R Z5287 u109 109) u115 115),Z334,Z334⟩,⟨(R u28 Z1342 28),Z6216,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u126 Z2390 126),Z3806⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5397 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u1 Z1678 1),Z6588,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2769,Z4276⟩,⟨⟨Z811,(R (R Z5579 u115 115) u124 124),Z811,Z811⟩,⟨(R Z1922 u109 109),Z6869,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4631 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5037 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5918,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z7478 u80 80),Z2186,Z2186⟩,Z3642⟩,⟨⟨(R Z386 u80 80),Z5316,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6292,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R (R Z2451 u109 109) u127 127),Z3861⟩,⟨⟨Z615,Z5427,Z615,Z615⟩,⟨(R u100 Z1739 100),Z6680,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),Z4299⟩,⟨⟨(R u84 Z892 84),(R Z5758 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1966,Z6923,Z1966,Z1966⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4695 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4934 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5794 u109 109) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2012 71),Z7169,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372⟩,⟨⟨Z293,(R Z5202 u114 114),Z293,Z293⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6060,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2240,Z7659,Z2240,Z2240⟩,Z3719⟩,⟨⟨Z473,Z5364,Z473,Z473⟩,⟨(R u62 Z1510 62),Z6408,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u57 Z2515 57),Z4055⟩,⟨⟨(R Z677 u46 46),(R Z5488 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1853 100),Z6757,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2954 121),(R Z4392 u109 109)⟩⟩,⟨⟨⟨Z35,Z4957,Z35,Z35⟩,⟨Z1072,(R (R (R Z5823 u109 109) u114 114) u115 115),Z1072,Z1072⟩,⟨Z2058,Z7233,Z2058,Z2058⟩,Z3472⟩,⟨⟨(R u71 Z321 71),(R Z5233 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,Z6160,Z1288,Z1288⟩,⟨(R u100 Z2279 100),Z7839,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3776⟩,⟨⟨Z538,Z5383,Z538,Z538⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z6484,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,Z2719,(R Z4235 u115 115)⟩,⟨⟨(R u7 Z725 7),Z5552,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,Z6793,Z1888,Z1888⟩,(R u126 (R u121 Z2998 121) 126),(R Z4571 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5009 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5850 u120 120) u124 124),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z7384,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3568⟩,⟨⟨(R u7 Z338 7),(R Z5292 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z6236 u80 80),Z1358,Z1358⟩,Z2401,Z3827⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5401 u124 124),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u65 Z1698 65),Z6612,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2807 126),Z4285⟩,⟨⟨(R u1 Z828 1),Z5710,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,Z6878,Z1928,Z1928⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4644 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5043 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5964,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z7508,Z2194,Z2194⟩,Z3651⟩,⟨⟨(R u1 Z404 1),Z5320,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z6308 u80 80),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,Z2459,Z3868⟩,⟨⟨Z625,Z5464,Z625,Z625⟩,⟨(R u100 Z1753 100),Z6708,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4308 u124 124)⟩,⟨⟨(R Z915 u114 114),(R Z5768 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1974,Z6978,Z1974,Z1974⟩,(R u126 (R u96 Z3306 96) 126),(R (R Z4702 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4941,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z5800 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z7189 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨Z297,Z5212,Z297,Z297⟩,⟨(R u57 Z1239 57),Z6080,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,Z7686,Z2245,Z2245⟩,Z3737⟩,⟨⟨Z485,Z5369,Z485,Z485⟩,⟨Z1553,Z6428,Z1553,Z1553⟩,(R u121 Z2551 121),Z4065⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5492 u124 124),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1859 100),Z6761,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2958 121),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4964 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5828 u109 109) u115 115),Z1076,Z1076⟩,⟨Z2071,Z7262,Z2071,Z2071⟩,Z3503⟩,⟨⟨(R u71 Z326 71),Z5270,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1302 28),Z6180,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2313,Z3783⟩,⟨⟨(R Z544 u76 76),(R Z5387 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z6512,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,(R (R Z2740 u54 54) u61 61),Z4254⟩,⟨⟨(R u71 Z748 71),(R (R Z5563 u109 109) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,Z6823,Z1897,Z1897⟩,(R u57 Z3021 57),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5015 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5864 u115 115) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2157 u46 46),(R Z7428 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3591⟩,⟨⟨(R u7 Z342 7),(R (R Z5300 u114 114) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1385,Z6248,Z1385,Z1385⟩,(R u63 Z2409 63),Z3831⟩,⟨⟨(R u12 Z564 12),(R (R Z5406 u114 114) u124 124),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1704 65),Z6636,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,(R Z4290 u114 114)⟩,⟨⟨(R u65 Z847 65),(R (R Z5741 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6897,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3201 126),(R Z4656 u115 115)⟩⟩,⟨⟨⟨Z247,(R (R Z5048 u115 115) u120 120),Z247,Z247⟩,⟨(R u71 Z1161 71),Z6005,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z7563,Z2212,Z2212⟩,Z3672⟩,⟨⟨(R u65 Z421 65),(R Z5324 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R Z6328 u80 80),Z1464,Z1464⟩,(R (R Z2478 u46 46) u64 64),Z3876⟩,⟨⟨(R Z647 u109 109),(R Z5468 u115 115),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1779,Z6725,Z1779,Z1779⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4334⟩,⟨⟨(R Z942 u20 20),(R Z5775 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),Z7022,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321,(R Z4716 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4923,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),(R Z5783 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z7054,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3328⟩,⟨⟨Z270,Z5193,Z270,Z270⟩,⟨(R u71 Z1171 71),Z6032,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2224,Z7602,Z2224,Z2224⟩,Z3694⟩,⟨⟨Z440,(R Z5332 u109 109),Z440,Z440⟩,⟨Z1487,Z6352,Z1487,Z1487⟩,(R Z2503 u80 80),Z3881⟩,⟨⟨Z653,(R Z5476 u115 115),Z653,Z653⟩,⟨(R u100 Z1792 100),Z6742,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u57 Z2945 57),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4946 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R (R Z5809 u115 115) u124 124),Z1051,Z1051⟩,⟨Z2030,(R Z7198 u80 80),Z2030,Z2030⟩,Z3425⟩,⟨⟨(R u7 Z306 7),(R Z5219 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1270 121),Z6108,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z7731,Z2254,Z2254⟩,Z3758⟩,⟨⟨(R Z490 u76 76),Z5375,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u96 Z1580 96),Z6452,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R Z2585 u54 54),(R Z4110 u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z5504 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6781 u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2963 121),(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4974 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5838 u114 114) u115 115),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z7278,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3522⟩,⟨⟨(R u71 Z331 71),Z5278,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1339 u94 94),Z6204,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2321 u61 61),Z3801⟩,⟨⟨(R u12 Z551 12),(R Z5393 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1672 1),Z6576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2764,Z4269⟩,⟨⟨(R u12 Z771 12),(R (R Z5575 u114 114) u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1918 u109 109),Z6863,(R Z1918 u109 109),(R Z1918 u109 109)⟩,(R u57 Z3033 57),(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5026 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1132 7),Z5890,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z7474 u80 80),Z2177,Z2177⟩,Z3620⟩,⟨⟨(R u71 Z364 71),(R Z5308 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1391 u92 92),Z6272,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2434,Z3858⟩,⟨⟨Z605,(R Z5413 u124 124),Z605,Z605⟩,⟨Z1732,Z6660,Z1732,Z1732⟩,(R u63 Z2836 63),(R Z4295 u115 115)⟩,⟨⟨Z864,Z5754,Z864,Z864⟩,⟨Z1957,Z6912,Z1957,Z1957⟩,(R u63 Z3229 63),(R (R Z4682 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4931 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),(R (R Z5791 u109 109) u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z7114,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨Z290,Z5199,Z290,Z290⟩,⟨Z1182,Z6048,Z1182,Z1182⟩,⟨Z2237,Z7627,Z2237,Z2237⟩,Z3713⟩,⟨⟨(R u12 Z456 12),(R Z5337 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1498 u94 94),Z6392,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2507,Z3885⟩,⟨⟨Z664,(R (R Z5482 u109 109) u114 114),Z664,Z664⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6750,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2950 121),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4950 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R Z5819 u109 109),Z1064,Z1064⟩,⟨Z2054,Z7221,Z2054,Z2054⟩,Z3454⟩,⟨⟨(R u71 Z318 71),(R Z5230 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z6136,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,Z7827,Z2269,Z2269⟩,Z3763⟩,⟨⟨Z519,(R Z5379 u120 120),Z519,Z519⟩,⟨(R u96 Z1585 96),Z6472,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2632,Z4194⟩,⟨⟨(R u7 Z716 7),(R Z5540 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1876,(R Z6788 u80 80),Z1876,Z1876⟩,(R u62 (R u57 Z2971 57) 62),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5006 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u54 54),(R (R Z5845 u115 115) u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2117 121),(R Z7293 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3546⟩,⟨⟨(R u7 Z335 7),(R Z5288 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1346 28),Z6220,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2391 126),Z3808⟩,⟨⟨(R u12 Z555 12),(R Z5398 u115 115),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1692 65),Z6592,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2770,Z4278⟩,⟨⟨(R u1 Z814 1),(R Z5581 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u109 109),Z6870,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4632 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5038,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5926,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z7483 u80 80),Z2187,Z2187⟩,Z3644⟩,⟨⟨Z387,Z5317,Z387,Z387⟩,⟨(R u28 Z1398 28),(R Z6296 u80 80),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2452 u127 127),Z3862⟩,⟨⟨Z620,(R Z5428 u120 120),Z620,Z620⟩,⟨(R u100 Z1740 100),Z6688,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),Z4300⟩,⟨⟨(R u84 Z901 84),(R Z5759 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1971,(R Z6932 u80 80),Z1971,Z1971⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4696 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4935 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5796 u114 114),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2013 71),(R Z7173 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373⟩,⟨⟨Z294,(R Z5203 u115 115),Z294,Z294⟩,⟨(R u96 Z1222 96),Z6068,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2241,Z7662,Z2241,Z2241⟩,Z3722⟩,⟨⟨Z476,Z5366,Z476,Z476⟩,⟨(R u62 Z1518 62),Z6416,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u57 Z2516 57),Z4060⟩,⟨⟨(R Z678 u46 46),(R Z5489 u115 115),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6758,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2955 121),Z4396⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4959,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,(R (R Z5824 u109 109) u114 114),Z1073,Z1073⟩,⟨(R u100 Z2061 100),Z7234,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3498⟩,⟨⟨(R u71 Z322 71),(R Z5265 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1290 28),Z6168,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7841,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3778⟩,⟨⟨(R Z540 u76 76),(R Z5384 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6492,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2731,(R Z4242 u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z5559 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,Z6799,Z1893,Z1893⟩,Z3018,Z4576⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5010 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1108,Z1108⟩,⟨Z2136,Z7396,Z2136,Z2136⟩,Z3570⟩,⟨⟨(R u7 Z339 7),(R Z5295 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,Z6240,Z1378,Z1378⟩,Z2402,Z3828⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5403 u114 114) u115 115),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u65 Z1700 65),Z6620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2818 126),Z4286⟩,⟨⟨(R u1 Z830 1),(R Z5715 u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,(R Z6886 u80 80),Z1931,Z1931⟩,(R u126 Z3195 126),(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5044 u114 114) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5968,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z7518,Z2196,Z2196⟩,Z3663⟩,⟨⟨(R u1 Z405 1),(R Z5321 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,(R Z6316 u80 80),Z1447,Z1447⟩,Z2463,Z3873⟩,⟨⟨Z626,(R Z5465 u109 109),Z626,Z626⟩,⟨Z1756,Z6713,Z1756,Z1756⟩,(R (R Z2877 u115 115) u127 127),Z4316⟩,⟨⟨Z917,(R Z5769 u115 115),Z917,Z917⟩,⟨Z1975,Z6988,Z1975,Z1975⟩,Z3317,(R (R Z4703 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4942,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R (R Z5802 u114 114) u115 115),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z7194 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384⟩,⟨⟨Z298,(R Z5214 u109 109),Z298,Z298⟩,⟨(R u57 Z1242 57),Z6084,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2246 12),Z7707,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3738⟩,⟨⟨Z486,(R Z5370 u120 120),Z486,Z486⟩,⟨(R u63 Z1566 63),Z6432,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2556 u114 114) u115 115),Z4077⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5494 u114 114) u115 115),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6763,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2959 121),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4968,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R (R Z5829 u109 109) u115 115) u120 120),Z1077,Z1077⟩,⟨(R u100 Z2074 100),Z7264,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3505⟩,⟨⟨(R u71 Z327 71),(R Z5271 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1313,Z6184,Z1313,Z1313⟩,(R (R Z2316 u46 46) u61 61),Z3784⟩,⟨⟨Z545,(R Z5388 u124 124),Z545,Z545⟩,⟨Z1659,Z6516,Z1659,Z1659⟩,(R (R Z2741 u54 54) u61 61),Z4256⟩,⟨⟨(R u71 Z749 71),(R (R Z5564 u109 109) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1898,Z6833,Z1898,Z1898⟩,(R u57 Z3022 57),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5016 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5866 u115 115) u120 120) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u46 46),(R Z7438 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3596⟩,⟨⟨(R u7 Z343 7),(R (R Z5301 u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,Z6252,Z1386,Z1386⟩,(R u63 Z2411 63),Z3833⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5408 u115 115),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1706,Z6640,Z1706,Z1706⟩,(R u63 Z2827 63),(R Z4291 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5743 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6901,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3202 126),(R Z4662 u120 120)⟩⟩,⟨⟨⟨Z264,(R (R Z5049 u115 115) u124 124),Z264,Z264⟩,⟨(R u71 Z1163 71),Z6006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2219,Z7569,Z2219,Z2219⟩,Z3674⟩,⟨⟨(R u65 Z422 65),(R Z5325 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u61 61),(R Z6332 u80 80),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2480 u46 46) u64 64),Z3877⟩,⟨⟨(R Z649 u109 109),Z5469,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1787 u36 36),Z6726,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2902 u54 54) u64 64),(R Z4338 u109 109)⟩,⟨⟨Z943,(R (R Z5776 u114 114) u120 120),Z943,Z943⟩,⟨(R u7 Z1984 7),Z7023,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322,(R (R Z4722 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4926,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5784 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1993 7),(R Z7068 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3333⟩,⟨⟨Z287,Z5194,Z287,Z287⟩,⟨(R u71 Z1172 71),Z6036,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2225,Z7604,Z2225,Z2225⟩,Z3707⟩,⟨⟨(R u12 Z443 12),Z5333,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1495 u94 94),Z6368,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z2504 u80 80),Z3882⟩,⟨⟨Z654,Z5477,Z654,Z654⟩,⟨(R u100 Z1793 100),Z6744,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z2946 57),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4947 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z5812 u124 124),Z1054,Z1054⟩,⟨Z2044,(R Z7199 u80 80),Z2044,Z2044⟩,Z3443⟩,⟨⟨(R u7 Z314 7),(R Z5220 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1271 121),(R Z6112 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2255 12),Z7782,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3759⟩,⟨⟨(R Z492 u76 76),(R Z5376 u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u96 Z1581 96),Z6460,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2586 u52 52) u54 54),(R Z4114 u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z5506 u120 120) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1866 100),(R Z6785 u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2964 121),(R Z4536 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4975,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1087,(R Z5839 u114 114),Z1087,Z1087⟩,⟨(R u57 Z2095 57),Z7279,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z5283 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6208,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 Z2386 126),Z3803⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5394 u109 109) u120 120),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u1 Z1674 1),Z6580,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2766,Z4271⟩,⟨⟨(R u12 Z776 12),(R Z5577 u115 115),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1919 u109 109),Z6866,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3034 57),(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5033 u109 109) u120 120),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1135 7),Z5898,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,(R Z7475 u80 80),Z2183,Z2183⟩,Z3632⟩,⟨⟨(R u71 Z366 71),(R (R Z5310 u120 120) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1392 u92 92),Z6276,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2448 u109 109) u127 127),Z3859⟩,⟨⟨Z606,(R (R Z5415 u120 120) u124 124),Z606,Z606⟩,⟨(R Z1734 u36 36),Z6664,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u63 Z2839 63),Z4297⟩,⟨⟨Z882,(R Z5755 u114 114),Z882,Z882⟩,⟨Z1960,Z6913,Z1960,Z1960⟩,(R u63 Z3230 63),(R (R Z4686 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4932 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5792 u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2007 71),Z7124,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3352⟩,⟨⟨Z291,(R Z5200 u109 109),Z291,Z291⟩,⟨(R (R Z1203 u20 20) u32 32),Z6052,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2238,Z7629,Z2238,Z2238⟩,Z3716⟩,⟨⟨Z459,(R Z5338 u124 124),Z459,Z459⟩,⟨(R u62 Z1507 62),Z6400,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u57 Z2509 57),(R Z3966 u124 124)⟩,⟨⟨(R Z674 u46 46),(R Z5484 u109 109),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6751,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u121 Z2951 121),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4952,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R (R Z5820 u109 109) u120 120),Z1067,Z1067⟩,⟨(R Z2055 u36 36),Z7224,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3456⟩,⟨⟨(R u71 Z319 71),Z5231,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z6140,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2270 100),Z7831,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3764⟩,⟨⟨Z531,(R Z5380 u124 124),Z531,Z531⟩,⟨(R Z1605 u127 127),Z6476,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2634 u52 52),Z4196⟩,⟨⟨(R u7 Z719 7),(R Z5548 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z6789 u80 80),Z1879,Z1879⟩,(R u62 (R u57 Z2972 57) 62),(R Z4566 u114 114)⟩⟩,⟨⟨⟨Z87,(R Z5007 u115 115),Z87,Z87⟩,⟨(R Z1102 u54 54),(R Z5847 u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2119 121),(R Z7301 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3564⟩,⟨⟨(R u7 Z336 7),(R (R Z5289 u109 109) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1347 28),Z6224,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2393 126),Z3823⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5399,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u65 Z1694 65),Z6600,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2771,Z4280⟩,⟨⟨(R u1 Z817 1),(R Z5582 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6871,Z1924,Z1924⟩,(R u126 (R u121 Z3155 121) 126),(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5039 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5930,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R Z7485 u80 80),Z2188,Z2188⟩,Z3645⟩,⟨⟨(R u1 Z392 1),Z5318,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z6300 u80 80),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R (R Z2453 u109 109) u127 127),Z3863⟩,⟨⟨Z621,(R Z5459 u115 115),Z621,Z621⟩,⟨Z1743,Z6700,Z1743,Z1743⟩,(R (R Z2874 u115 115) u120 120),(R Z4301 u120 120)⟩,⟨⟨(R u84 Z902 84),(R (R Z5763 u109 109) u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1972,(R Z6940 u80 80),Z1972,Z1972⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4699 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4937,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5797 u115 115),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z7176,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375⟩,⟨⟨Z295,(R Z5205 u120 120),Z295,Z295⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6072,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2242,Z7674,Z2242,Z2242⟩,Z3733⟩,⟨⟨Z483,(R Z5367 u114 114),Z483,Z483⟩,⟨(R u62 Z1519 62),Z6420,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 Z2518 57),Z4062⟩,⟨⟨Z683,Z5490,Z683,Z683⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6759,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u121 Z2956 121),(R Z4403 u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4962,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R (R (R Z5825 u109 109) u114 114) u120 120),Z1074,Z1074⟩,⟨(R u100 Z2067 100),Z7244,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3500⟩,⟨⟨(R u71 Z324 71),(R Z5266 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1299 28),Z6172,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2308,Z7850,Z2308,Z2308⟩,Z3780⟩,⟨⟨(R Z541 u76 76),(R Z5385 u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z6500,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,Z2735,(R Z4246 u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z5561 u109 109) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,Z6812,Z1894,Z1894⟩,(R u63 (R u57 Z3019 57) 63),(R Z4581 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5858 u114 114) u124 124),Z1114,Z1114⟩,⟨Z2145,(R Z7405 u80 80),Z2145,Z2145⟩,Z3585⟩,⟨⟨(R u7 Z340 7),(R Z5296 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z6244,Z1379,Z1379⟩,(R u63 Z2404 63),Z3829⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5404 u114 114),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u65 Z1701 65),Z6628,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2821 u114 114) u120 120),Z4287⟩,⟨⟨(R u65 Z843 65),(R (R Z5730 u109 109) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6887,Z1937,Z1937⟩,(R u126 Z3197 126),(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5045 u114 114) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5972 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z7541,Z2198,Z2198⟩,Z3665⟩,⟨⟨(R u65 Z415 65),(R Z5322 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1455,(R Z6320 u80 80),Z1455,Z1455⟩,(R (R Z2475 u46 46) u64 64),Z3874⟩,⟨⟨Z628,Z5466,Z628,Z628⟩,⟨(R Z1763 u114 114),Z6714,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2888,Z4330⟩,⟨⟨(R Z938 u20 20),(R Z5771 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1976,Z7011,Z1976,Z1976⟩,Z3318,(R (R Z4704 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4943,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R Z5803 u114 114),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z7195 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385⟩,⟨⟨(R u7 Z303 7),Z5215,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),Z6092,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z7714,Z2248,Z2248⟩,Z3739⟩,⟨⟨(R Z487 u76 76),(R Z5371 u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u63 Z1568 63),Z6436,(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2570,Z4079⟩,⟨⟨(R Z703 u94 94),(R Z5495 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6773,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2960 121),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4969,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1078,(R (R (R Z5830 u109 109) u115 115) u124 124),Z1078,Z1078⟩,⟨(R Z2080 u120 120),Z7266,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3517⟩,⟨⟨(R u71 Z328 71),(R Z5274 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1322,Z6188,Z1322,Z1322⟩,(R (R Z2318 u46 46) u61 61),Z3786⟩,⟨⟨(R u12 Z547 12),(R Z5390 u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1663 1),Z6520,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2743 u54 54) u61 61),Z4257⟩,⟨⟨(R u71 Z751 71),(R Z5569 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1900,Z6850,Z1900,Z1900⟩,(R u63 (R u57 Z3029 57) 63),Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5018 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5869 u120 120) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2161 u46 46),(R Z7455 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3608⟩,⟨⟨(R u7 Z344 7),(R Z5303 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1388 u92 92),Z6260,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u63 Z2413 63),Z3835⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5409 u115 115) u120 120),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1712,Z6644,Z1712,Z1712⟩,(R u63 Z2830 63),(R Z4292 u114 114)⟩,⟨⟨(R u65 Z854 65),(R (R Z5745 u115 115) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6902 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z3207 126),(R Z4666 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5051 u120 120),Z267,Z267⟩,⟨(R u71 Z1165 71),Z6008,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2220,Z7572,Z2220,Z2220⟩,Z3675⟩,⟨⟨(R u65 Z424 65),Z5329,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u61 61),(R Z6336 u80 80),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2485,Z3878⟩,⟨⟨(R Z650 u109 109),(R Z5470 u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1788 u36 36),Z6727,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4340 u109 109)⟩,⟨⟨(R u84 Z945 84),(R (R Z5777 u114 114) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),Z7024,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323,(R (R Z4724 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4927,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5786 u120 120) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1995 7),(R Z7076 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3335⟩,⟨⟨Z288,Z5197,Z288,Z288⟩,⟨(R u71 Z1174 71),Z6040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,Z7607,Z2233,Z2233⟩,Z3708⟩,⟨⟨(R u12 Z452 12),(R Z5334 u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1496 u94 94),Z6376,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2505 u80 80),Z3883⟩,⟨⟨Z657,(R Z5478 u120 120),Z657,Z657⟩,⟨(R u100 Z1796 100),Z6747,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u57 Z2947 57),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4948,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,(R (R Z5814 u120 120) u124 124),Z1056,Z1056⟩,⟨(R Z2052 u36 36),Z7202,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3446⟩,⟨⟨(R u7 Z316 7),Z5228,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),Z6116,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2258 12),Z7795,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3760⟩,⟨⟨Z493,(R Z5377 u115 115),Z493,Z493⟩,⟨(R u96 Z1582 96),Z6464,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2629,(R Z4116 u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z5537 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,(R Z6786 u80 80),Z1871,Z1871⟩,(R u62 (R u57 Z2966 57) 62),(R Z4545 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4976 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5841 u114 114) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z7287,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3534⟩,⟨⟨(R u71 Z333 71),(R (R Z5286 u109 109) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z6212,Z1341,Z1341⟩,(R u126 Z2388 126),Z3805⟩,⟨⟨(R u12 Z553 12),(R (R Z5395 u109 109) u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1677 1),Z6584,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2767,Z4273⟩,⟨⟨(R Z782 u32 32),(R (R Z5578 u115 115) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1921 u109 109),Z6868,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u121 Z3060 121),(R Z4622 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z5036 u114 114),Z194,Z194⟩,⟨(R u7 Z1137 7),Z5902,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,(R Z7476 u80 80),Z2185,Z2185⟩,Z3633⟩,⟨⟨(R u71 Z370 71),Z5313,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z6284,Z1393,Z1393⟩,(R (R Z2450 u109 109) u127 127),Z3860⟩,⟨⟨Z609,(R Z5423 u109 109),Z609,Z609⟩,⟨(R Z1735 u36 36),Z6672,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u63 Z2840 63),Z4298⟩,⟨⟨(R u84 Z891 84),(R Z5756 u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1963,Z6918,Z1963,Z1963⟩,(R u63 Z3231 63),(R (R Z4688 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4933,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5793 u109 109) u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2010 71),Z7157,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3353⟩,⟨⟨Z292,Z5201,Z292,Z292⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6056,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2239,Z7639,Z2239,Z2239⟩,Z3718⟩,⟨⟨Z472,Z5363,Z472,Z472⟩,⟨(R u62 Z1509 62),Z6404,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2512 57),Z4053⟩,⟨⟨(R Z675 u46 46),(R (R Z5486 u109 109) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6756,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u121 Z2953 121),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4956,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z5821 u109 109) u124 124),Z1070,Z1070⟩,⟨(R u100 Z2057 100),Z7226,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3458⟩,⟨⟨(R u71 Z320 71),(R Z5232 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z6144,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2273 100),Z7837,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3775⟩,⟨⟨Z535,(R Z5382 u109 109),Z535,Z535⟩,⟨(R u96 Z1641 96),Z6480,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R Z2635 u52 52),Z4200⟩,⟨⟨(R u7 Z720 7),(R Z5549 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R Z6790 u80 80),Z1885,Z1885⟩,(R u126 (R u121 Z2997 121) 126),(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5848 u124 124),Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z7383,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3566⟩,⟨⟨(R u7 Z337 7),(R (R Z5290 u109 109) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1349 28),Z6232,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2394 126),Z3826⟩,⟨⟨(R u12 Z557 12),(R Z5400 u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1695 65),Z6604,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2806 126),(R Z4284 u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R Z5584 u120 120) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z6873,Z1925,Z1925⟩,(R u126 (R u121 Z3157 121) 126),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5040 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5950,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z7495,Z2189,Z2189⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R Z5319 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z6304 u80 80),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2454,Z3866⟩,⟨⟨Z623,(R Z5462 u124 124),Z623,Z623⟩,⟨(R u100 Z1749 100),Z6705,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2875 u120 120) u127 127),(R Z4306 u124 124)⟩,⟨⟨(R u84 Z904 84),(R (R Z5766 u109 109) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1973,Z6955,Z1973,Z1973⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4700 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4938,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5799 u120 120),Z1025,Z1025⟩,⟨(R u71 Z2018 71),(R Z7188 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378⟩,⟨⟨Z296,(R Z5206 u124 124),Z296,Z296⟩,⟨Z1235,Z6076,Z1235,Z1235⟩,⟨Z2243,Z7684,Z2243,Z2243⟩,Z3735⟩,⟨⟨Z484,(R Z5368 u115 115),Z484,Z484⟩,⟨(R u62 Z1520 62),Z6424,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2550 121),Z4064⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5491 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6760,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2957 121),Z4408⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4963 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1075,Z1075⟩,⟨(R u100 Z2069 100),Z7259,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3501⟩,⟨⟨(R u71 Z325 71),Z5268,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1300 28),(R Z6176 u80 80),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2310,Z3782⟩,⟨⟨(R Z543 u76 76),Z5386,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z6508,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,Z2738,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5562 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1895,Z6817,Z1895,Z1895⟩,(R u57 Z3020 57),(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5860 u114 114) u120 120) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,(R Z7417 u80 80),Z2151,Z2151⟩,Z3589⟩,⟨⟨(R u7 Z341 7),(R Z5299 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z6245,Z1384,Z1384⟩,(R u63 Z2407 63),Z3830⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R Z5405 u114 114) u120 120),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u65 Z1703 65),Z6632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,(R Z4289 u114 114)⟩,⟨⟨(R u65 Z845 65),(R Z5736 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6895,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3198 126),(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5047 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z7561,Z2207,Z2207⟩,Z3671⟩,⟨⟨(R u65 Z418 65),Z5323,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z6324 u80 80),Z1461,Z1461⟩,(R (R Z2477 u46 46) u64 64),Z3875⟩,⟨⟨Z631,(R Z5467 u114 114),Z631,Z631⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4332⟩,⟨⟨(R Z940 u20 20),(R Z5772 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z7016,Z1977,Z1977⟩,Z3319,(R Z4714 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4944 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1047,(R (R Z5805 u114 114) u124 124),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z7196 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388⟩,⟨⟨(R u7 Z304 7),(R Z5216 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),Z6100,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2249 12),Z7719,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3754⟩,⟨⟨(R Z488 u76 76),Z5373,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1569 63),Z6440,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R Z2581 u52 52) u54 54),(R Z4103 u115 115)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5497 u114 114) u124 124),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1862 100),(R Z6779 u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2961 121),(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4972,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5833 u109 109) u124 124),Z1079,Z1079⟩,⟨Z2083,Z7267,Z2083,Z2083⟩,Z3519⟩,⟨⟨(R u71 Z329 71),(R Z5275 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6192,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R Z2319 u46 46) u61 61),Z3787⟩,⟨⟨(R u12 Z548 12),(R (R Z5391 u109 109) u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1666 1),Z6532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2744 u54 54) u61 61),Z4259⟩,⟨⟨(R Z754 u80 80),(R Z5570 u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1903,Z6857,Z1903,Z1903⟩,(R u63 (R u57 Z3030 57) 63),(R Z4602 u115 115)⟩⟩,⟨⟨⟨Z141,(R Z5019 u124 124),Z141,Z141⟩,⟨(R Z1128 u94 94),Z5878,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2162 u46 46),(R Z7462 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3610⟩,⟨⟨(R u71 Z361 71),(R (R Z5305 u115 115) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1389 u92 92),Z6264,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2423,Z3837⟩,⟨⟨Z599,(R (R Z5410 u115 115) u124 124),Z599,Z599⟩,⟨Z1718,Z6652,Z1718,Z1718⟩,(R u63 Z2833 63),(R Z4293 u115 115)⟩,⟨⟨(R u65 Z856 65),(R Z5748 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z6909,Z1951,Z1951⟩,(R u126 (R Z3210 u94 94) 126),(R Z4668 u124 124)⟩⟩,⟨⟨⟨Z268,(R Z5052 u124 124),Z268,Z268⟩,⟨(R u71 Z1167 71),Z6016,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,Z7584,Z2221,Z2221⟩,Z3689⟩,⟨⟨(R u65 Z428 65),Z5330,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u61 61),(R Z6340 u80 80),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2501,Z3879⟩,⟨⟨(R Z651 u109 109),(R Z5471 u124 124),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1790 u36 36),Z6731,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2939 57),Z4342⟩,⟨⟨(R u84 Z948 84),(R Z5779 u115 115),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),Z7035,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3325,Z4921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24317 ok24317)
