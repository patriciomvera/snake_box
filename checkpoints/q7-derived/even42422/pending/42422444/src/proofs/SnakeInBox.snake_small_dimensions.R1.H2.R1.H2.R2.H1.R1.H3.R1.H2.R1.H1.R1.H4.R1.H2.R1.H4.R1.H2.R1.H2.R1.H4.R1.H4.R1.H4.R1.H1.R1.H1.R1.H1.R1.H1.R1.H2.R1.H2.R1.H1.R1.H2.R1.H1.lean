import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 909828289194442764) (lf 57349)) (node (lf 53328528777241) (lf 100061329932299) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 125356540198966) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 9371981927318366765128) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 972858889278717972) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 1026906483658555416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98530627489893313900199942) (lf 139653681234026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 1103500665089097736) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731785) (lf 3416479) (lf 107764488110112) (lf 2214731785)) (node (lf 35737416622125) (lf 1008918473160097816) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 105558753935412) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 16443179088) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 425995) (lf 882802289357127728) (lf 13745439023113)) (node (lf 16644571321) (lf 7084387479601361141788) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882121) (lf 8265006138411358617658) (lf 66526426882121) (lf 66526426882121)) (node (lf 140203773386943) (lf 828759097586614280) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204357) (lf 3309867) (lf 7010456383720266088468) (lf 1204357)) (node (lf 3422904355) (lf 918839882200645639) (lf 3422904355) (lf 3422904355)) (node (lf 1597507) (lf 112163071557696) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 9372062994310682837068) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 3227993) (lf 1044925283570057238) (lf 1400971)) (node (lf 24741897609229) (lf 15435874328) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852103) (lf 8412535047308448284716) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 1103489670777962516) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3422740499) (lf 94560952975371) (lf 1044928583044513828) (lf 3422740499)) (node (lf 3959857203) (lf 1117015860944044056) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 123151745466420) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 134704670638160) (lf 8121147495) (lf 8121147495))) (node (node (lf 87421711769747) (lf 688135) (lf 909834889216999492) (lf 87421711769747)) (node (lf 855787295844221098) (lf 8412634117704157593628) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15034163400) (lf 1008908577555529786) (lf 15034163400) (lf 15034163400)) (node (lf 3227907) (lf 1044942874816839688) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 7010510426915794632724) (lf 1409359877)) (node (lf 55528894341157) (lf 1144026463994478599) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 139651399532616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 1053968763756265556) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 972878684648833046) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 5771788312) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 918828887621337132) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735147) (lf 134704670638112) (lf 8523735147) (lf 8523735147))) (node (node (lf 29139004465171) (lf 128649974185995) (lf 855785095410728998) (lf 29139004465171)) (node (lf 34638307581975) (lf 126454307012636) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 864791189650931766) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 6493920521460625080328) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888187405) (lf 15704612970) (lf 130857454469230) (lf 18143888187405)) (node (lf 69823350956091) (lf 11543150636) (lf 69823350956091) (lf 69823350956091)) (node (lf 696397) (lf 9371864829330008408128) (lf 696397) (lf 696397)) (node (lf 3293449) (lf 828743704692031500) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 999900282278887444) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1026943867054456843) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 15033172054) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 9150639026026098540640) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 3539313) (lf 1044953870872805398) (lf 1695889)) (node (lf 4228243499) (lf 102260353220632) (lf 4228243499) (lf 4228243499)) (node (lf 15772262603) (lf 864791188308672564) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452495) (lf 1103492970520854566) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 30238247673875) (lf 85767544340487) (lf 8781623047872106397734) (lf 30238247673875)) (node (lf 100617327796375) (lf 864776894657495068) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 1144014369366638646) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105533) (lf 7305586267904576503816) (lf 2105533) (lf 2105533))) (node (node (lf 4228128799) (lf 1116987274916986924) (lf 972885277557784644) (lf 4228128799)) (node (lf 106115691372703) (lf 12885426228) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587343) (lf 918844280784126024) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 7453178237092054122508) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548869) (lf 3227941) (lf 1044939576550342668) (lf 548869)) (node (lf 87045020344130017658339344) (lf 900822189115768890) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926222913568) (lf 105565599039546) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 1035940071327039564) (lf 6913040483) (lf 6913040483))) (node (node (lf 79174032212100) (lf 3244369) (lf 1044957169273520148) (lf 79174032212100)) (node (lf 129204227498147) (lf 1144000075715018776) (lf 129204227498147) (lf 129204227498147)) (node (lf 113812943986883) (lf 864785690750517292) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108541542600) (lf 1103478675124649996) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436088337) (lf 3441023) (lf 15570763808) (lf 5436088337)) (node (lf 4362477585) (lf 5772050456) (lf 4362477585) (lf 4362477585)) (node (lf 1062962225558880396) (lf 1144019866924613684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 134705745215550) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346057) (lf 12483354682) (lf 1044946176036126768) (lf 48929945346057)) (node (lf 1414164371814629418) (lf 8633913981795782049820) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769429) (lf 8633977048683239768122) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153061708313116862) (lf 882806691161735176) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1204359) (lf 3457325) (lf 101165002129428) (lf 1204359)) (node (lf 12013838499) (lf 1116998268757737483) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 125357211287616) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542276) (lf 128649974693972) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 80999653353768227677749252) (lf 3162463) (lf 747680006884605974) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 94561490010136) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535120437257) (lf 837764094328520748) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 134705744871444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403094675) (lf 102263641554968) (lf 855785095276511268) (lf 10403094675)) (node (lf 12282388643) (lf 1144040757645852696) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 1035951066443415604) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 1103512765085892696) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537361555) (lf 1106006) (lf 127556503666756) (lf 10537361555)) (node (lf 855786745484361882) (lf 1008892084881096732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005387) (lf 9150593969139103825978) (lf 14967005387) (lf 14967005387)) (node (lf 3318163) (lf 1044943974328483848) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 7305676346494193844244) (lf 2483134469)) (node (lf 125905692565667) (lf 125351037140999) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 125358016593996) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 1144042956669141076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 647185) (lf 3391851) (lf 855766397941694486) (lf 647185)) (node (lf 6936768500368374268044) (lf 136347495333912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262138234951729288) (lf 94563772039212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927727) (lf 1103478676735262756) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801155093) (lf 10469212171) (lf 101166210482214) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 774704901304713244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 900819986669961270) (lf 1728707) (lf 1728707)) (node (lf 136905775456473) (lf 7305577260705321746440) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10477894764999764770828) (lf 17046757502) (lf 1044942878440718398) (lf 10477894764999764770828)) (node (lf 69823216705591) (lf 109962706092076) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1035933474257272896) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7453151215494289850380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3195205) (lf 7305766418486741418004) (lf 1105927)) (node (lf 100617059360931) (lf 1117018060974129252) (lf 100617059360931) (lf 100617059360931)) (node (lf 1026932878649893058) (lf 125359358771296) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143526599) (lf 9372063008604333998182) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302663) (lf 3473779) (lf 855768595756744730) (lf 1302663)) (node (lf 7449600047) (lf 105558753935384) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 1008906378532012084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 1103478677137915946) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84022336846697872777953286) (lf 85770967367708) (lf 127555698245674) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 1008892084880834588) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 8634085132875273601078) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753864851644) (lf 6493947543058389352456) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 6375596059) (lf 105557411659787) (lf 127556637032518) (lf 6375596059)) (node (lf 105015911309487) (lf 704564) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338129) (lf 109956934828104) (lf 6510338129) (lf 6510338129)) (node (lf 3326231) (lf 828752500785184780) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 6272568606372032331796) (lf 286731)) (node (lf 87046201075363972785569808) (lf 102260219002891) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744817) (lf 12482953274) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181459523) (lf 8634085144969901506636) (lf 7181459523) (lf 7181459523))) (node (node (lf 109960827576452) (lf 3391829) (lf 101165136347158) (lf 109960827576452)) (node (lf 6862972516324592599178) (lf 12482723864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 1035922479140732972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 134705744805900) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 1105931) (lf 127556502716448) (lf 11879456905)) (node (lf 864788446912544912) (lf 128649974677528) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465223) (lf 1035940071326974004) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 134705745264708) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233353) (lf 12885426187) (lf 8781623053369664536624) (lf 48930482233353)) (node (lf 11584834533905444192282) (lf 864776896133988380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426865689) (lf 9371864826031473524794) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067201) (lf 127555697967112) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335435) (lf 3244337) (lf 972858889278324756) (lf 1335435)) (node (lf 15235080355) (lf 1144024265575612488) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 139650862661696) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 1035951066443415636) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 86321394720901) (lf 3318163) (lf 828759098526138390) (lf 86321394720901)) (node (lf 97318390292621) (lf 1008900880973791256) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 9371783753541599313964) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 134702523662358) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 112155286503435) (lf 7231979450987862016036) (lf 12013723795)) (node (lf 837769598262853778) (lf 102265050841116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465225) (lf 1144050653250650164) (lf 5436465225) (lf 5436465225)) (node (lf 17114800375) (lf 828739306377019400) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627475) (lf 15033171979) (lf 127556637884486) (lf 12550627475)) (node (lf 12953559213) (lf 1116978477548601372) (lf 12953559213) (lf 12953559213)) (node (lf 14899888330) (lf 9372062984415078187066) (lf 14899888330) (lf 14899888330)) (node (lf 3482023) (lf 8781623031379431981064) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 792714903646765076) (lf 4630814725)) (node (lf 1026915284114751620) (lf 128649974677515) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042021381) (lf 139651667968076) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 1144037459110920278) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 3162479) (lf 882787995705966614) (lf 385055)) (node (lf 8707709974640019669132) (lf 100061195714584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175202411205714526218) (lf 1116987273641623596) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61030076833871) (lf 134701180911652) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 83418980840614172431630340) (lf 85765396856843) (lf 1071957877524906022) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 7527046286976412385308) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933397) (lf 8412634131997808754742) (lf 5704933397) (lf 5704933397)) (node (lf 136904835801273) (lf 8191020976244990836744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86321998758028) (lf 819749693805658123) (lf 972881979022901310) (lf 86321998758028)) (node (lf 69823216672799) (lf 123156845821996) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913153249393488019486) (lf 1026926274868330560) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211535) (lf 1044916486805815308) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3162439) (lf 7305793440084505690132) (lf 581639)) (node (lf 1035923583015338118) (lf 1117021359777448042) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 139653010145376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941351) (lf 1103472077786349576) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695903) (lf 3408249) (lf 127554354970656) (lf 1695903)) (node (lf 16040468655) (lf 1116998268757737496) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 864793387331960884) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449747505) (lf 1103490772168654896) (lf 7449747505) (lf 7449747505))) (node (node (lf 84023517546408279781031942) (lf 1026906483658555403) (lf 882806693846089776) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1144000075715215388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 8634103147273783115830) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640382) (lf 972852292208558088) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671579287) (lf 9328820276) (lf 999910174259544138) (lf 10671579287)) (node (lf 140200551866527) (lf 15704342580) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689952801) (lf 1144024264971288648) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 7010510422517748121612) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 675621313334919188) (lf 548899)) (node (lf 3422855203) (lf 1116994970222805003) (lf 3422855203) (lf 3422855203)) (node (lf 1153027620231151800) (lf 128655343566906) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 9371972922318135263308) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3359063) (lf 127553415413782) (lf 352267)) (node (lf 8633913991695749628042) (lf 688152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 7084369473998944649260) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 1103472078591655956) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 85771235328024) (lf 828753601907441700) (lf 1812111379)) (node (lf 105564995960976) (lf 125351037157400) (lf 105564995960976) (lf 105564995960976)) (node (lf 6375989323) (lf 125351037141044) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1103512763877933126) (lf 2040053) (lf 2040053))) (node (node (lf 32437673631771) (lf 13422911560) (lf 972881985465417790) (lf 32437673631771)) (node (lf 105015911276715) (lf 9371810766343270563868) (lf 105015911276715) (lf 105015911276715)) (node (lf 103971162662587912732344344) (lf 1035930175722389562) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1157564758855778496) (lf 1044939576281907208) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1597603) (lf 3424565) (lf 7305649324896429572116) (lf 1597603)) (node (lf 1351717) (lf 1008918473160097803) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 123158724870216) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1035953265466703956) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 95118293049477) (lf 3391845) (lf 1044931880639922198) (lf 95118293049477)) (node (lf 103915460059277) (lf 100059182432280) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595147913) (lf 9150449846254446313516) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 134705744887830) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 9060401176) (lf 1044939578160955428) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 10469670940) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510223433) (lf 8264979114614571089974) (lf 6510223433) (lf 6510223433)) (node (lf 17114783927) (lf 5682263782215928414216) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236557) (lf 15435874315) (lf 118759604551760) (lf 18143888236557)) (node (lf 1564735) (lf 9150593952646429409308) (lf 1564735) (lf 1564735)) (node (lf 122059885199514) (lf 918839882737614912) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 882806691967041556) (lf 13221568645)) (node (lf 1368103) (lf 123151745466379) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 15435874388) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777123) (lf 8634103170363527299168) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187979) (lf 3408241) (lf 1044943975268007958) (lf 1187979)) (node (lf 3288719399) (lf 1116992771199516696) (lf 3288719399) (lf 3288719399)) (node (lf 13893214411) (lf 9150593961442522431532) (lf 13893214411) (lf 13893214411)) (node (lf 131407411994831) (lf 1103478676869480486) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10000416900) (lf 837755296490422283) (lf 7969849215037097885734) (lf 10000416900)) (node (lf 135802102669479) (lf 8633850931400998748188) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704818709) (lf 1026920777310175286) (lf 5704818709) (lf 5704818709)) (node (lf 9187586568371679461560) (lf 6124994647185017716744) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103364630315148) (lf 94567060389932) (lf 1044957172092092478) (lf 103364630315148)) (node (lf 106115691405487) (lf 136350985551916) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 8634085138372831739968) (lf 15101321423) (lf 15101321423)) (node (lf 3326223) (lf 1044917586317459468) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3293511) (lf 7969885233938512265236) (lf 1630343)) (node (lf 1400875) (lf 819740897712504856) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 128658296356966) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 1103489669972656136) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 3506553) (lf 101166881308704) (lf 1140957193)) (node (lf 12819226791) (lf 109956934729752) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 1035930175722176564) (lf 44535388872717) (lf 44535388872717)) (node (lf 24696717360) (lf 134705745100848) (lf 24696717360) (lf 24696717360))) (node (node (lf 100065692762246) (lf 11543085063) (lf 127555698294832) (lf 100065692762246)) (node (lf 12886417590) (lf 819740899725983772) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882133) (lf 9371999931821271629878) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304358887647) (lf 7305658325498614562824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966579351) (lf 136347495333899) (lf 130857453862992) (lf 14966579351)) (node (lf 9371810785588751548574) (lf 105565330604086) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332287299617) (lf 1144024264971305032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326235) (lf 7010555458514021908492) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 90117) (lf 3277089) (lf 101164465651724) (lf 90117)) (node (lf 53330676293661) (lf 1026920777309929483) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 126456051843126) (lf 35738356162593) (lf 35738356162593)) (node (lf 17181712606) (lf 9371999941716876279880) (lf 17181712606) (lf 17181712606))) (node (node (lf 9740205138888510980100) (lf 3342667) (lf 999880487445594132) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 1035913683047514136) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217785703672605851654) (lf 139654620758136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 134705744773128) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473609) (lf 3359103) (lf 108863999754272) (lf 3288473609)) (node (lf 4362477615) (lf 1026932871938015256) (lf 4362477615) (lf 4362477615)) (node (lf 129756131049668) (lf 1008911876090232884) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023669) (lf 134704671424600) (lf 2023669) (lf 2023669))) (node (node (lf 48929945346069) (lf 1138740) (lf 1044942877501194288) (lf 48929945346069)) (node (lf 1531963) (lf 7527109337371195686940) (lf 1531963) (lf 1531963)) (node (lf 48934106505241) (lf 9150449853951027707962) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153061708850118878) (lf 7969786148149640167432) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1335429) (lf 3375405) (lf 7305604288900155785236) (lf 1335429)) (node (lf 6644129827) (lf 918839882200645643) (lf 6644129827) (lf 6644129827)) (node (lf 4765294659) (lf 12885590080) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 123151745466452) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 3277145) (lf 828753600967917590) (lf 1663115)) (node (lf 26941055082509) (lf 15704342552) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 9371765739143089799212) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 1103490770289606676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5570224147) (lf 9060122648) (lf 828759099465662500) (lf 5570224147)) (node (lf 3557187603) (lf 1053967664244621336) (lf 3557187603) (lf 3557187603)) (node (lf 13893198023) (lf 136347495612468) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 16443572304) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008792731) (lf 1106004) (lf 107764488208452) (lf 102815008792731)) (node (lf 855787295844221082) (lf 8633995046589074866204) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16644833497) (lf 8412724206189379584058) (lf 16644833497) (lf 16644833497)) (node (lf 3252619) (lf 891787498379329544) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 7305658332095684329492) (lf 2483101701)) (node (lf 55528894275589) (lf 1144026463994478603) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 13690896460) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1117019159478976596) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7526974222789667537028) (lf 3359079) (lf 127555698081814) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 123151745187864) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296258756) (lf 8486421102795223040044) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960527) (lf 16443572256) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801122323) (lf 136348502523928) (lf 882806693175001126) (lf 46732801122323)) (node (lf 65424633159703) (lf 128653330300956) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 8265006136212335362102) (lf 5839151171) (lf 5839151171)) (node (lf 25233924214) (lf 828743704423596040) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214830101) (lf 16644104312) (lf 7305793463174249873470) (lf 2214830101)) (node (lf 35738356211759) (lf 100067101294636) (lf 35738356211759) (lf 35738356211759)) (node (lf 696349) (lf 105558888316992) (lf 696349) (lf 696349)) (node (lf 3326217) (lf 7010429357724455305228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 127555698065428) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 1053965465221332999) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 15301640278) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 9371999954911015813216) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 3359091) (lf 8781623039076013375510) (lf 1302667)) (node (lf 7449468971) (lf 1026922976333217816) (lf 7449468971) (lf 7449468971)) (node (lf 13893198019) (lf 918834384642424884) (lf 13893198019) (lf 13893198019)) (node (lf 140203773452463) (lf 134701315129382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650343447) (lf 85770967351324) (lf 828759099868315690) (lf 30238650343447)) (node (lf 105015642742935) (lf 918820090991247388) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 1116992771199778870) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007277) (lf 675614716265152520) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 1144008871808172043) (lf 127556502814788) (lf 6375612447)) (node (lf 140200686117047) (lf 13422362676) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587295) (lf 918844280918343752) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 1044919785340747788) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 1044943974596919308) (lf 155655)) (node (lf 87046200935750735069642768) (lf 918836583665713159) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421881) (lf 109963645616186) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181475939) (lf 1053954470104957004) (lf 7181475939) (lf 7181475939))) (node (node (lf 900799099506311300) (lf 3260753) (lf 6125012669280108625942) (lf 900799099506311300)) (node (lf 129205167038635) (lf 11543085080) (lf 129205167038635) (lf 129205167038635)) (node (lf 127007083520195) (lf 918828887084269612) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 134702523580428) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5436219409) (lf 3473791) (lf 127556100014112) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 123151745450008) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 129756131000460) (lf 109956800512052) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023651) (lf 1103512763341062206) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 12482723851) (lf 972874282441506864) (lf 18143619751945)) (node (lf 1414164371814629402) (lf 9371783744745506291740) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332377) (lf 918836584202731578) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148553160883421374) (lf 891813890416492552) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335431) (lf 3522861) (lf 855765297221861396) (lf 1335431)) (node (lf 15235063971) (lf 918844280247222283) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 126456722931776) (lf 5570617411) (lf 5570617411)) (node (lf 195719848542244) (lf 136347495612500) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000833945388945089052676) (lf 3211615) (lf 765694405394120726) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 918828887084204056) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933166948361) (lf 8264979109117012951084) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062978719843958954) (lf 1103512760522489876) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013707411) (lf 102258473893899) (lf 101166076264484) (lf 12013707411)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 16040714439) (lf 1117015860944044084) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 134705745477726) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550643867) (lf 704523) (lf 1071964475802632260) (lf 12550643867)) (node (lf 12953559227) (lf 1026906483659014172) (lf 12953559227) (lf 12953559227)) (node (lf 14967005339) (lf 9371954898024021098554) (lf 14967005339) (lf 14967005339)) (node (lf 3326211) (lf 972852292208951304) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 765693305882492948) (lf 4630618117)) (node (lf 125905692565637) (lf 125351037141003) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 126457528238156) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1144050653250650196) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3441003) (lf 7969849206241004863510) (lf 253963)) (node (lf 8707709976289488486564) (lf 139646432870424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874296258696) (lf 1008900880974118956) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523735119) (lf 134702523777060) (lf 8523735119) (lf 8523735119))) (node (node (lf 46732801187861) (lf 10470121500) (lf 972878685722574886) (lf 46732801187861)) (node (lf 105015777091763) (lf 6715389547731715719196) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 8265042165009354391606) (lf 1728659) (lf 1728659)) (node (lf 136905775325369) (lf 7453151213295266594824) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86322065875085) (lf 17046683659) (lf 891817185193279550) (lf 86322065875085)) (node (lf 69823216705583) (lf 112161729380396) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 1053947873035190336) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 666609716033650700) (lf 3260685) (lf 3260685)))) (node (node (node (lf 73735) (lf 3227973) (lf 855765298430066708) (lf 73735)) (node (lf 127005875298467) (lf 1117018059967332363) (lf 127005875298467) (lf 127005875298467)) (node (lf 918844288368394372) (lf 126458870415456) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526567) (lf 9372063010803357253738) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433735) (lf 3506547) (lf 828753601236353050) (lf 1433735)) (node (lf 11879702699) (lf 105558888153112) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 1026920777309929524) (lf 1679437) (lf 1679437)) (node (lf 1144045712696787118) (lf 134705745051690) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84023517438318590189256710) (lf 85767678558219) (lf 1044943976610185258) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 1026906483658752028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 9150593966940080570422) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 7305604282303086018568) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 112155286732811) (lf 1044953874094030918) (lf 4228112407)) (node (lf 105015911309471) (lf 15033172020) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338081) (lf 1008916274136907848) (lf 6510338081) (lf 6510338081)) (node (lf 3408153) (lf 7010501415318493364236) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 828744804740546580) (lf 548875)) (node (lf 1335331) (lf 102263910203450) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 123157785346106) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 9150593979034708475980) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3473749) (lf 891795194289324054) (lf 1138699)) (node (lf 8633859947400709554314) (lf 12885426200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 1116987273641361452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 58830516477995) (lf 1103512759985618956) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 96766755176584) (lf 9060401163) (lf 127556636950560) (lf 96766755176584)) (node (lf 105564995961004) (lf 136347495596056) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376005711) (lf 1144026463994478644) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 1103512763743715396) (lf 1859763) (lf 1859763))) (node (node (lf 10330573015638421454868) (lf 12886040640) (lf 882809992917844030) (lf 10330573015638421454868)) (node (lf 105016045559979) (lf 8265006121918684200988) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 102260353433658) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 1071957875511640072) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3309873) (lf 127553281196052) (lf 1597579)) (node (lf 12013887651) (lf 112155823800327) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 112163608428616) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425541) (lf 1053965465221333076) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 95118293082253) (lf 3342687) (lf 7010555464011580047382) (lf 95118293082253)) (node (lf 130304007577771) (lf 1026915279751708696) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 864785692092792876) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 1103490770423824406) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 9060384792) (lf 7305766427282834440228) (lf 14161207443)) (node (lf 29140480991253) (lf 105563585773596) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223439) (lf 7084387493895012302902) (lf 6510223439) (lf 6510223439)) (node (lf 16712130791) (lf 7305541231908302716936) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 15301927012) (lf 1071965575314260038) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 1144000075715477532) (lf 12953559197) (lf 12953559197)) (node (lf 14899888282) (lf 7527172407557188288576) (lf 14899888282) (lf 14899888282)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 7969786154746709934100) (lf 9463472261)) (node (lf 125355399856260) (lf 136347495596043) (lf 125355399856260) (lf 125355399856260)) (node (lf 97926090784102505085681668) (lf 704596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427854647335) (lf 1117019159478976598) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647199) (lf 3285391) (lf 1044942875756363798) (lf 647199)) (node (lf 8707709976289488437388) (lf 100061329932312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291179273090748661770) (lf 1144008871808499756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 134705745002532) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85771907383428) (lf 85771235524636) (lf 7231979452087373643814) (lf 85771907383428)) (node (lf 105015777091735) (lf 774704903452196892) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385285) (lf 9371864823832450269238) (lf 5973385285) (lf 5973385285)) (node (lf 9445854497302812360920) (lf 1044916486537379848) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103364630364308) (lf 837764092583575563) (lf 127556100161598) (lf 103364630364308)) (node (lf 96111964126363120197550110) (lf 125355869110316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357932668928030) (lf 1116998268757917760) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244303) (lf 8781316788803793485836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3211591) (lf 882786896194338836) (lf 1122439)) (node (lf 1035927981061849222) (lf 1144050653250650123) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878649892996) (lf 128658162139236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 1103473177297993736) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 3424633) (lf 101166210138144) (lf 1695919)) (node (lf 11745452199) (lf 1144019866924613656) (lf 11745452199) (lf 11745452199)) (node (lf 5167996997) (lf 918836583665713204) (lf 5167996997) (lf 5167996997)) (node (lf 24696963152) (lf 1103492971191943216) (lf 24696963152) (lf 24696963152))) (node (node (lf 100615985488019) (lf 1053928081825431563) (lf 891813893100847152) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 6863008536317934354460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 9371972910223507357750) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 127552475889672) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12819095707) (lf 9060401204) (lf 127556905467978) (lf 12819095707)) (node (lf 140200551833759) (lf 16643981364) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510288977) (lf 1008916274136924232) (lf 6510288977) (lf 6510288977)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 7969669061156398088212) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1144016568389681163) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231151792) (lf 136351925076026) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772475619) (lf 9371981929517390020684) (lf 15772475619) (lf 15772475619))) (node (node (lf 614411) (lf 3408215) (lf 7010501420816051503126) (lf 614411)) (node (lf 1417261) (lf 704536) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 7527091331768779194412) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 1103473178103300116) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3422724115) (lf 196615) (lf 6494019616045590200356) (lf 3422724115)) (node (lf 105564995944592) (lf 126450683002904) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449731147) (lf 126450682986548) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 134703731048522) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 13690830855) (lf 127556101013566) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 900805693018800156) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048137830297584074776) (lf 1053944574500307002) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162371) (lf 7305793433487435923464) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 738671708118220820) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1026932871938015243) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 125357748158536) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132901) (lf 1053967664244621396) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112710479093893) (lf 3424613) (lf 855785094336987158) (lf 112710479093893)) (node (lf 130303739125901) (lf 102258474123288) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 9371810775139363586092) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 134701180551200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 123154362794008) (lf 1044942876695887908) (lf 1220629)) (node (lf 169328347742228) (lf 10469687324) (lf 169328347742228) (lf 169328347742228)) (node (lf 5436416017) (lf 8412553067204515938358) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 666607513789169672) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214830107) (lf 15436177510) (lf 15570763856) (lf 2214830107)) (node (lf 35738356244535) (lf 9371972895929856196636) (lf 35738356244535) (lf 35738356244535)) (node (lf 794709) (lf 918839882871832640) (lf 794709) (lf 794709)) (node (lf 3211529) (lf 6124985642184786214924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 891813891221798932) (lf 10000375941)) (node (lf 56628540137507) (lf 125353386082390) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713432342723) (lf 15704342612) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643271) (lf 9150612004428334268512) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187975) (lf 3441009) (lf 909809593470238742) (lf 1187975)) (node (lf 4228259887) (lf 1144014369366392856) (lf 4228259887) (lf 4228259887)) (node (lf 129206509478091) (lf 9371954890327439704108) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994799) (lf 134702523793446) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85771907383428) (lf 837755301926486044) (lf 1044939578295173158) (lf 85771907383428)) (node (lf 135802102669463) (lf 9371720694350722990108) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544182333624451366932) (lf 1035927976699134006) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445854496202495295672) (lf 6493929528659879837704) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1302559) (lf 1026915279751708683) (lf 891820483728162884) (lf 1302559)) (node (lf 106115691405471) (lf 139649520484396) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114603743) (lf 9150593972437638709312) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3342663) (lf 8191246162823429537812) (lf 1122313)) (node (lf 58827831877675) (lf 837755296490422296) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630151028807) (lf 136354877866086) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 1103490769484300296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 3539321) (lf 855780690384781344) (lf 2214731789)) (node (lf 16040452263) (lf 1008916274136809496) (lf 16040452263) (lf 16040452263)) (node (lf 5436448781) (lf 1053944574500094004) (lf 5436448781) (lf 5436448781)) (node (lf 974947) (lf 1103512762401538096) (lf 974947) (lf 974947))) (node (node (lf 100066162565254) (lf 11543830572) (lf 1071957878195994672) (lf 100066162565254)) (node (lf 136352328261814) (lf 8264961085922410414108) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603545) (lf 9372062982216054931510) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358887615) (lf 7969741112153366380552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966841503) (lf 139646432870411) (lf 1044957173836922968) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 112162400469046) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490649) (lf 9150593976835685220424) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 1044931879968833548) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 127555697999884) (lf 155653)) (node (lf 35736342700049) (lf 1116992771199516683) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 128655075131446) (lf 175926223028272) (lf 175926223028272)) (node (lf 17181712600) (lf 1008918473160163404) (lf 17181712600) (lf 17181712600))) (node (node (lf 9740205143287027277830) (lf 3178833) (lf 127553281589268) (lf 9740205143287027277830)) (node (lf 129204361732267) (lf 1053928081825431576) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821735768226848774) (lf 819749693805723692) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899593) (lf 1103512759717183496) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957257) (lf 3383707) (lf 12348686368) (lf 5435957257)) (node (lf 35737416605713) (lf 1117004865827602456) (lf 35737416605713) (lf 35737416605713)) (node (lf 112713499443340) (lf 1026926274868150324) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007267) (lf 16443572408) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768329) (lf 12214919222) (lf 891809488611885104) (lf 18143619768329)) (node (lf 34638576115755) (lf 837755298235498524) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882073) (lf 900822185693216826) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153061708850118846) (lf 1044931879700398088) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1597573) (lf 3391789) (lf 693635711844433940) (lf 1597573)) (node (lf 11208532131) (lf 105558753935371) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 12885606464) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 125351037157460) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 3342681) (lf 7010510428015306260502) (lf 1155085)) (node (lf 1351106279510458404) (lf 16643981336) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166964745) (lf 7084387488397454164012) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458690250) (lf 134700107169812) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3422773267) (lf 9328558104) (lf 7010555471708161441828) (lf 3422773267)) (node (lf 3959873587) (lf 1144039658134208536) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 139646433148980) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 134706147213392) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671595675) (lf 688139) (lf 972885284000301124) (lf 10671595675)) (node (lf 855787295844155546) (lf 9150503880653881835548) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16644776136) (lf 8486511182484352008250) (lf 16644776136) (lf 16644776136)) (node (lf 3260675) (lf 7969885227341442498568) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 747678907372978196) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 9328836692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530236715075) (lf 13690912844) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003056068993060733092) (lf 1144040757645852756) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7231979443291280621590) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 125351036878872) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 8633995055385167888428) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960495) (lf 1103473179177041956) (lf 7449960495) (lf 7449960495))) (node (node (lf 29139004497941) (lf 10469212167) (lf 891813892429758502) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 136349911810076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151123) (lf 9150449851752004452406) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161176) (lf 7010429355525432049672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214830093) (lf 16643981323) (lf 882809985938522174) (lf 2214830093)) (node (lf 69823350956087) (lf 102266124582956) (lf 69823350956087) (lf 69823350956087)) (node (lf 630813) (lf 1008911876090396736) (lf 630813) (lf 630813)) (node (lf 3178765) (lf 7231790286609372577804) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 1071957876316946452) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 1144037459110920203) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571875973) (lf 16643981398) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805324288199) (lf 9372063005305799114848) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433739) (lf 3391859) (lf 747682203089240090) (lf 1433739)) (node (lf 4228243495) (lf 1144016568389681176) (lf 4228243495) (lf 4228243495)) (node (lf 15772278987) (lf 100061195714612) (lf 15772278987) (lf 15772278987)) (node (lf 1144045712696983758) (lf 134705745018918) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 47830836387863) (lf 85767544340491) (lf 1044931881982099498) (lf 47830836387863)) (node (lf 135802505322663) (lf 85767544537116) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 1144014369366655030) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007229) (lf 7969669054559328321544) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 102258474123275) (lf 1044953873959813188) (lf 2080595991)) (node (lf 140200686117039) (lf 13690830900) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621381278) (lf 8265060189303468556360) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277079) (lf 8781343810401557757964) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 127552744718348) (lf 548871)) (node (lf 87046201075363972919820304) (lf 918836583665713163) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421873) (lf 112162668904506) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 1117004865827668044) (lf 6778806339) (lf 6778806339))) (node (node (lf 109960357789828) (lf 3342673) (lf 1044919786011836438) (lf 109960357789828)) (node (lf 102816082649251) (lf 426008) (lf 102816082649251) (lf 102816082649251)) (node (lf 127007486189767) (lf 94563637559340) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080077512) (lf 1103490769752735756) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 9731940489) (lf 3539327) (lf 891820483057057824) (lf 9731940489)) (node (lf 106114751783085) (lf 125351037141016) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 109956934729780) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1103490773510832196) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233365) (lf 12483387450) (lf 127555160637488) (lf 48930482233365)) (node (lf 1414164371814563866) (lf 7527136358968959959068) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865737) (lf 8486421110491804434490) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249067257) (lf 101164197216264) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597575) (lf 3178801) (lf 891794094777696276) (lf 1597575)) (node (lf 11476983971) (lf 109956800512011) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 128655746220096) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 139646433149012) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 1044928582104989718) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 94563637493784) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852041) (lf 8633913990591875072044) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071985919098699946) (lf 134700240994326) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 105557411430411) (lf 972878685588357156) (lf 14161191059)) (node (lf 12550824099) (lf 10469408796) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 1144037459110920244) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 134706148212846) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 15033171975) (lf 108863999836230) (lf 10671579283)) (node (lf 12685107373) (lf 1035913683047972892) (lf 12685107373) (lf 12685107373)) (node (lf 14966939803) (lf 9371972912422530613306) (lf 14966939803) (lf 14966939803)) (node (lf 3350935) (lf 127552476282888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 828759098391920660) (lf 2483200005)) (node (lf 94569074278532) (lf 126450682986503) (lf 94569074278532) (lf 94569074278532)) (node (lf 55531042054213) (lf 128656551526476) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 1035951066443415638) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385035) (lf 3457387) (lf 1044939577221431318) (lf 385035)) (node (lf 8707655931444491223180) (lf 837769590141796376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874296242312) (lf 1035922479140995116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523735087) (lf 1103489671851704356) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801122309) (lf 774704900767711243) (lf 999900283486847014) (lf 46732801122309)) (node (lf 101717107957927) (lf 6862963500321660567580) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 9150485880549023481910) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956185273) (lf 666607517010395144) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 17046790270) (lf 7969885257028256448574) (lf 103914386186381)) (node (lf 69823216705567) (lf 11543412780) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418591) (lf 1116998268757901376) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326221) (lf 7969660049559096819724) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3293509) (lf 7969849205141493235732) (lf 188423)) (node (lf 127005875364007) (lf 1144039658134208523) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 128657893703776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 1103458883646619656) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695879) (lf 3252619) (lf 828759098794573850) (lf 1695879)) (node (lf 11879702695) (lf 1008911876090232856) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921925) (lf 1035927976698888244) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144045712428351662) (lf 134702523875376) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84023517546404981246148614) (lf 85771235803164) (lf 127554757984298) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 1035913683047710748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 9371954895824997842998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 101164196823048) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 9060384820) (lf 8781623065464292442182) (lf 6375596055)) (node (lf 140200551866551) (lf 15301640244) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018385) (lf 1053952271081701448) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490073) (lf 1044925282898968588) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 7010438369321756573716) (lf 286739)) (node (lf 2617548835) (lf 1026922976333217803) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 125356808634426) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 9371954907919625748556) (lf 15772459235) (lf 15772459235))) (node (node (lf 106507) (lf 3490133) (lf 82468741054486) (lf 106507)) (node (lf 8633913991695816810634) (lf 13422362648) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035941177416278150) (lf 1144008871808237612) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1630363545429098570) (lf 1103464382010146836) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 85770966892568) (lf 127557845057568) (lf 1204243)) (node (lf 97318457409680) (lf 139646433132568) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449747535) (lf 5772050484) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 134703462613062) (lf 1728691) (lf 1728691))) (node (node (lf 10330573015638421454856) (lf 13422878792) (lf 891817192172601406) (lf 10330573015638421454856)) (node (lf 105016045559963) (lf 8412580074508629049372) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 1008908577555513402) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 7305766411889671651336) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3375413) (lf 828752501322055700) (lf 1335443)) (node (lf 15235113123) (lf 112155823800331) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 13422461000) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 1117015860944044116) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112710479126669) (lf 3514795) (lf 7305703369191469744150) (lf 112710479126669)) (node (lf 103915460059301) (lf 1053936877918584856) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906183) (lf 8265006130714777223212) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676941) (lf 134700241387542) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 5637341195) (lf 855774094523088932) (lf 12013756563)) (node (lf 169328347856932) (lf 109961632350236) (lf 169328347856932) (lf 169328347856932)) (node (lf 5436448841) (lf 7527109351664846848054) (lf 5436448841) (lf 5436448841)) (node (lf 16712130743) (lf 1044912088490803208) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 15301640203) (lf 111063023091786) (lf 1286173)) (node (lf 12684992669) (lf 1144000075715493916) (lf 12684992669) (lf 12684992669)) (node (lf 14899822746) (lf 900825484228100160) (lf 14899822746) (lf 14899822746)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 1044931880505704468) (lf 10000343173)) (node (lf 1026915284114751620) (lf 139646433132551) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 15033172052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 1144040757645852758) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647215) (lf 3309935) (lf 891795194960723990) (lf 647215)) (node (lf 1433647) (lf 1008906378532012056) (lf 1433647) (lf 1433647)) (node (lf 12175328513094859710474) (lf 1116987273641639980) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 110621361574202983892762670) (lf 1103512761596231716) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85771907383428) (lf 819740897712504839) (lf 7305766428382346068006) (lf 85771907383428)) (node (lf 135802505339063) (lf 8264916049926136627228) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385237) (lf 100061330178102) (lf 5973385237) (lf 5973385237)) (node (lf 9445854497302812360888) (lf 8781316786604770230280) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103364630364300) (lf 918828887084204043) (lf 1044953873557159998) (lf 103364630364300)) (node (lf 96114251527134608588390430) (lf 126455380754476) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424395685918) (lf 8412724209487914467392) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260687) (lf 7010438364923710062604) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1044942875622146068) (lf 1237127)) (node (lf 1035927981531652230) (lf 10469212184) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1103478674856214536) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842271574581133446) (lf 3449251) (lf 91264834125856) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 918844280247222296) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 102260219002932) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963120) (lf 134701986218032) (lf 24696963120) (lf 24696963120))) (node (node (lf 819742003734659206) (lf 1116978477548142603) (lf 101166881570864) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 9371981917422762115126) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884026638398) (lf 1044925282630533128) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14966579355) (lf 5771788299) (lf 1044953874362466378) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 17046683700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510288929) (lf 1053952271081717832) (lf 6510288929) (lf 6510288929)) (node (lf 3277083) (lf 1044928581433901068) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1044917586854330388) (lf 1106053)) (node (lf 3422871587) (lf 900825487650652224) (lf 3422871587) (lf 3422871587)) (node (lf 1153027620231119024) (lf 139650460008506) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 9150639015030982262860) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3490135) (lf 7305649325995941199894) (lf 1155211)) (node (lf 26941055131685) (lf 15033171992) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 819749695819005996) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 1103478675661520916) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570207763) (lf 1105944) (lf 828755800930730020) (lf 5570207763)) (node (lf 1466419) (lf 136347495612440) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 136347495596084) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 134705745313866) (lf 2023543) (lf 2023543))) (node (node (lf 10404098780955983101962) (lf 13691314252) (lf 1071961177267748926) (lf 10404098780955983101962)) (node (lf 105015911211163) (lf 918820091528314908) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 1116994970223018042) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3187075) (lf 882780299124572168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1044925283435839508) (lf 1089541)) (node (lf 55528894275619) (lf 1053954470104891403) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 128656283091016) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1117018059967332436) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552835717) (lf 3457381) (lf 891813891356016662) (lf 112711552835717)) (node (lf 103915728511141) (lf 112155286732824) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502109321) (lf 900814489111822380) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 134701985955872) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029715) (lf 125351036649483) (lf 828755801064947750) (lf 29138736029715)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 9150422830154240180278) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1144050661371723958) (lf 6051198663690790535176) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 15944730714125) (lf 15704580202) (lf 127557845844056) (lf 15944730714125)) (node (lf 35738356244527) (lf 9150638988642703196188) (lf 35738356244527) (lf 35738356244527)) (node (lf 794701) (lf 8486421113790339317824) (lf 794701) (lf 794701)) (node (lf 3227913) (lf 6272559594774731063308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 101165002522644) (lf 11074117765)) (node (lf 56628540203047) (lf 136348502523990) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571876035) (lf 16643981396) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 9371972933313251541088) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302673) (lf 3457393) (lf 1044946174291296278) (lf 1302673)) (node (lf 7449485359) (lf 864793387331960856) (lf 7449485359) (lf 7449485359)) (node (lf 13758980291) (lf 9372062976718496792620) (lf 13758980291) (lf 13758980291)) (node (lf 140203773485263) (lf 1103489671985922086) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10470203524) (lf 864776894657298443) (lf 882796791798988838) (lf 10470203524)) (node (lf 105015642841255) (lf 819740897712701468) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775721031) (lf 1053942375477051446) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105589) (lf 828744803935240200) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 1053936877918584843) (lf 7969885260326791331908) (lf 2214846491)) (node (lf 140200686117051) (lf 12214255668) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101321375) (lf 9371954901322555981888) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 828747003226963980) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852209157) (lf 3162443) (lf 1044943975133790228) (lf 40133852209157)) (node (lf 90067113590792198824411146) (lf 900805692213133336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687899719) (lf 139653412798566) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 1103492968507588616) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3187075) (lf 127555160375328) (lf 3288473613)) (node (lf 16040583343) (lf 1117002666804314136) (lf 16040583343) (lf 16040583343)) (node (lf 5167947789) (lf 1144016568389681204) (lf 5167947789) (lf 5167947789)) (node (lf 974899) (lf 134703329247300) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 11543863340) (lf 7969849220534656024624) (lf 819742003734659206)) (node (lf 16644513974) (lf 8412535038512355262492) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769431) (lf 7527136375461634375738) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304358756543) (lf 1044928581165465608) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 35736342749209) (lf 900819990092513334) (lf 1071984269159415896) (lf 35736342749209)) (node (lf 9371810785588483047582) (lf 12214501430) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140752589668568) (lf 9150611991234194735176) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178785) (lf 882806691430170636) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 7969849200743446724620) (lf 286725)) (node (lf 53330676293657) (lf 864793387331960843) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 139650191573046) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 1026932871938080844) (lf 1859683) (lf 1859683))) (node (node (lf 110510650499205) (lf 3211601) (lf 1044953870738587668) (lf 110510650499205)) (node (lf 102815948431523) (lf 1116978477548142616) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217821735768159698950) (lf 837764092583641132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 1103463281961631756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288604689) (lf 3408255) (lf 118759604551712) (lf 3288604689)) (node (lf 4362477613) (lf 1144026463994478616) (lf 4362477613) (lf 4362477613)) (node (lf 129756131049612) (lf 1116998268757737524) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007251) (lf 134702925742142) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233367) (lf 12214255627) (lf 1044943977012838448) (lf 48930482233367)) (node (lf 34638576050203) (lf 8264979100320919928860) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 900822185827434554) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061708849987774) (lf 855785093397463048) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1138823) (lf 3440941) (lf 792714901499150356) (lf 1138823)) (node (lf 11476967587) (lf 105562176667712) (lf 11476967587) (lf 11476967587)) (node (lf 5570601027) (lf 123158187999296) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 126450683002964) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3342685) (lf 7305658333195195957270) (lf 42334217805837)) (node (lf 1351106279510458380) (lf 17046683672) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933703852101) (lf 7527109346167288709164) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690218) (lf 1103500665894404116) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 100064618266648) (lf 1044931881579446308) (lf 10134659219)) (node (lf 12550856883) (lf 1117019159478976536) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 1026943867054456884) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 134705745428568) (lf 8523800679) (lf 8523800679))) (node (node (lf 102814874558611) (lf 1138772) (lf 999906881764573252) (lf 102814874558611)) (node (lf 846779546229620890) (lf 85767679016988) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136354476007624) (lf 8634085135074296856634) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293443) (lf 8191246156226359771144) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 7969741118750436147220) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 123151745449995) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021443) (lf 123158993305676) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 1117021358502264916) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 3359083) (lf 7305766419586253045782) (lf 385041)) (node (lf 130303739076749) (lf 126450682724376) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 9371864818334892130348) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735143) (lf 1103475378200330276) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190542357) (lf 10470088732) (lf 909828290939273254) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 139648446742556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12470386349580669698066) (lf 9371810780636921724982) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 25233924184) (lf 7231790284410349322248) (lf 25233924184) (lf 25233924184))) (node (node (lf 1946329101) (lf 17046683655) (lf 7969876249829001691198) (lf 1946329101)) (node (lf 34638576148527) (lf 105564659515436) (lf 34638576148527) (lf 34638576148527)) (node (lf 1567305452520833052) (lf 1026926274868314176) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 3195149) (lf 7305577262904345001996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231979442191768993812) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1053967664244621323) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 17046683734) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 9150639029324633423974) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695883) (lf 3424627) (lf 101165404782618) (lf 1695883)) (node (lf 7449468967) (lf 918839882200645656) (lf 7449468967) (lf 7449468967)) (node (lf 15772246211) (lf 100061329932340) (lf 15772246211) (lf 15772246211)) (node (lf 1144045712696983726) (lf 1103512761730449446) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832447000599) (lf 85771235786780) (lf 972878685991010346) (lf 47832447000599)) (node (lf 135802505322647) (lf 85767678754844) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907527) (lf 8412724203990356328502) (lf 65427317907527) (lf 65427317907527)) (node (lf 1941693) (lf 1044917586049024008) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 102263909990452) (lf 972886377069412422) (lf 4228112411)) (node (lf 140200686117023) (lf 688180) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 9150503904843137646664) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 855760899175350284) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 5682272796012252938260) (lf 155659)) (node (lf 87046201075363972919787536) (lf 918836587893719098) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 12482936890) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1144026463994544204) (lf 7181492323) (lf 7181492323))) (node (node (lf 109960827576454) (lf 3277139) (lf 747680004065984534) (lf 109960827576454)) (node (lf 129205167022243) (lf 12214255640) (lf 129205167022243) (lf 129205167022243)) (node (lf 927851487757353094) (lf 1026915279751774252) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 134699570298892) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 9059893259) (lf 107757508788256) (lf 11879456909)) (node (lf 106114751766673) (lf 126450682986520) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465227) (lf 112155823800372) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 134703328395332) (lf 2023603) (lf 2023603))) (node (node (lf 48929945329673) (lf 12886007872) (lf 1044953872617635888) (lf 48929945329673)) (node (lf 1414162721943142426) (lf 864776895999770652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48933972287513) (lf 8633995063081749282874) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067233) (lf 972878683709308936) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1204363) (lf 3211569) (lf 81369229426708) (lf 1204363)) (node (lf 12013854883) (lf 1117002667811340360) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 136352327729216) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 1026943867054456916) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017453136398098442) (lf 3277151) (lf 8781415873493153955862) (lf 81000834017453136398098442)) (node (lf 103915728511147) (lf 94563771711512) (lf 103915728511147) (lf 103915728511147)) (node (lf 119310502125765) (lf 9150422824656682041388) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726117) (lf 1103472078725873686) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403111059) (lf 109960223064088) (lf 127555698196516) (lf 10403111059)) (node (lf 12550824083) (lf 100066027552796) (lf 12550824083) (lf 12550824083)) (node (lf 1071978770998051014) (lf 1144039658134208564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550660251) (lf 15033491552) (lf 972886383511928902) (lf 12550660251)) (node (lf 12685107357) (lf 1053928081825890332) (lf 12685107357) (lf 12685107357)) (node (lf 14161633435) (lf 9371999934020294885434) (lf 14161633435) (lf 14161633435)) (node (lf 3449251) (lf 1044953869933281288) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 7010555462912068419604) (lf 4630683653)) (node (lf 125355869642914) (lf 128649974677511) (lf 125355869642914) (lf 125355869642914)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 1117015860944044118) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385031) (lf 3539307) (lf 7305793441184017317910) (lf 385031)) (node (lf 8707709976289488486540) (lf 864791188308672536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 1053936877918912556) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1103490771363348516) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980732527781374738436) (lf 85770967089180) (lf 127555698212902) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 7084324429206577840156) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704933445) (lf 918834385179476022) (lf 5704933445) (lf 5704933445)) (node (lf 141303956054201) (lf 7969660047360073564168) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914386137229) (lf 94561490010123) (lf 1044943977952362558) (lf 103914386137229)) (node (lf 69823216672815) (lf 11543429164) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357932668993614) (lf 1144019866924777536) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162383) (lf 8191020978444014092300) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3342661) (lf 1044939577087213588) (lf 319495)) (node (lf 819750800901554310) (lf 1117021358502264843) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026930679425286276) (lf 136354475212896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941383) (lf 1103463281693196296) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433759) (lf 3375481) (lf 127555698114586) (lf 1433759)) (node (lf 12819243183) (lf 1026926274868150296) (lf 12819243183) (lf 12819243183)) (node (lf 5436448843) (lf 1144014369366392884) (lf 5436448843) (lf 5436448843)) (node (lf 9372022478413690945710) (lf 1103489672657010736) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84023517546408279848181766) (lf 1008892084880637963) (lf 855785096081817648) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 1116978477548339228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 8486529194683838267446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 891787497707929608) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 5637570571) (lf 1071984267951456326) (lf 6375858207)) (node (lf 140200551866543) (lf 15435874356) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018337) (lf 1117002666804412488) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 828753600296828940) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 7305586274501646270484) (lf 548883)) (node (lf 2885984291) (lf 1053944574500093963) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118384) (lf 126456320278586) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789635) (lf 9150611993433217990732) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3539285) (lf 972859988789952534) (lf 221195)) (node (lf 8633913990596238000266) (lf 13690830872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035941177349128326) (lf 6863008545114027376684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 134700106776596) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 85763786211339) (lf 1071975465952673824) (lf 1543675923)) (node (lf 864788446912544912) (lf 123151745466392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5302214727) (lf 123151745450036) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 134705745281094) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 13422362635) (lf 104465953325118) (lf 1269787)) (node (lf 103916399583387) (lf 8486367050803601473564) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426767385) (lf 1026922976333430842) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248821441) (lf 7969849198544423469064) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3391797) (lf 7010501419716539875348) (lf 1597587)) (node (lf 8338730055520019054755) (lf 112159246434380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 13422477384) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1144037459110920276) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552868493) (lf 3375461) (lf 792716003158392854) (lf 112711552868493)) (node (lf 95119232770189) (lf 1116987273641295896) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 8486367059599694495788) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 1103500666028621846) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 9328820248) (lf 7969849213937586257956) (lf 14161240211)) (node (lf 169328347856916) (lf 112160655638556) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510223437) (lf 837769591886659638) (lf 6510223437) (lf 6510223437)) (node (lf 17114783975) (lf 5534689829625983565832) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236565) (lf 15436144742) (lf 127556906319946) (lf 18143888236565)) (node (lf 864795044787617948) (lf 8486511165991677591580) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14094516378) (lf 900825484362317888) (lf 14094516378) (lf 14094516378)) (node (lf 3383707) (lf 666609712812425228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3309887) (lf 855785094202769428) (lf 11074084997)) (node (lf 125355869642884) (lf 139646433132555) (lf 125355869642884) (lf 125355869642884)) (node (lf 97926681115943859833552900) (lf 15301640276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13208400242012121219110) (lf 8486529217773582450784) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81605370723245044590002182) (lf 3375473) (lf 7969885235038023893014) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1026920777309929496) (lf 3288719403) (lf 3288719403)) (node (lf 12175328513094792527882) (lf 8486511174787770613804) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140203773485287) (lf 1103475378334548006) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10470203538) (lf 819740903416971292) (lf 855775194034716710) (lf 10470203538)) (node (lf 101717107859607) (lf 8486276978811053899804) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1008906378532257846) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 6051207670890045292552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 846763051944411276) (lf 94563637493771) (lf 8781623061066245931070) (lf 846763051944411276)) (node (lf 106115691405495) (lf 128654404042796) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913288357382309134366) (lf 8486511185782886891584) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293455) (lf 675616915288408076) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3260743) (lf 891794095449096212) (lf 1368199)) (node (lf 8486322024707295297670) (lf 774704900767711256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47833655337027) (lf 139653278580836) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 134702523547656) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3473785) (lf 1071950177184858144) (lf 1187857)) (node (lf 16040452267) (lf 109956800512024) (lf 16040452267) (lf 16040452267)) (node (lf 5436448837) (lf 1008908577555300404) (lf 5436448837) (lf 5436448837)) (node (lf 202317522141232) (lf 1103500667773452336) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 86871553228934) (lf 1144000075715018763) (lf 972878686393663536) (lf 86871553228934)) (node (lf 136902151184567) (lf 7527091322972686172188) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603593) (lf 9150639002936354357302) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358953183) (lf 828753600028393480) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819095703) (lf 125351036878859) (lf 127557845057616) (lf 12819095703)) (node (lf 9371810785588751548590) (lf 102266795671606) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6510223393) (lf 1117002666804428872) (lf 6510223393) (lf 6510223393)) (node (lf 3293467) (lf 828759097855049740) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 828747003763834900) (lf 1138821)) (node (lf 6644097059) (lf 900825483422728203) (lf 6644097059) (lf 6644097059)) (node (lf 1153027620096901296) (lf 109964048269376) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007331) (lf 9371999943915899535436) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3178841) (lf 738672807629848598) (lf 1269899)) (node (lf 26941055131661) (lf 15301640216) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 8264961094718503436332) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 134702523645972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 196619) (lf 7010528450110397169700) (lf 1812127763)) (node (lf 3691421747) (lf 139646433148952) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 139646433132596) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 1103512764146368586) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404224882845061103626) (lf 13690830859) (lf 891820490707484740) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 8265060165114212745244) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930377) (lf 1144016568389894202) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3522869) (lf 828753600833699860) (lf 872488965)) (node (lf 29140078338053) (lf 1117004865827602443) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235375299) (lf 136352864600136) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1144039658134208596) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552966797) (lf 3506533) (lf 101165136740374) (lf 112711552966797)) (node (lf 97318390243469) (lf 5637570584) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 900814489246040108) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960551) (lf 16443179040) (lf 7449960551) (lf 7449960551))) (node (node (lf 46730922074131) (lf 126452897726488) (lf 828759099599880230) (lf 46730922074131)) (node (lf 30239992635415) (lf 125354795368476) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 7527136373262611120182) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 6124985639985762959368) (lf 2039929) (lf 2039929))) (node (node (lf 1946378261) (lf 15704342539) (lf 127558248497246) (lf 1946378261)) (node (lf 35738356244511) (lf 9372062967922403770396) (lf 35738356244511) (lf 35738356244511)) (node (lf 794653) (lf 8633995066380284166208) (lf 794653) (lf 794653)) (node (lf 3260681) (lf 6493920523659648335884) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 972878684514615316) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 139647037456470) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 17046683732) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726957799) (lf 8634112177562782056544) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433745) (lf 3482023) (lf 127553415806998) (lf 1433745)) (node (lf 3154468903) (lf 102260219002904) (lf 3154468903) (lf 3154468903)) (node (lf 129206375243971) (lf 837769590141796404) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485231) (lf 1103490771497566246) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 918820090991050763) (lf 891803991053746214) (lf 1237015)) (node (lf 105015642841239) (lf 837755296490618908) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775720983) (lf 1116992771199762486) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 7231799291609604079624) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 1116987273641295883) (lf 1044943978355015748) (lf 2214846487)) (node (lf 106115691372719) (lf 12482723892) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862815) (lf 9372062987713613070400) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277077) (lf 7010456379322219577356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9739988966106397196292) (lf 3195211) (lf 909808493958610964) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 85767544340504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687948871) (lf 136355146301546) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 134699301863432) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3219847) (lf 104465953177632) (lf 5435957261)) (node (lf 1450033) (lf 112155823800344) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 918839882200645684) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 134703463465030) (lf 811059) (lf 811059))) (node (node (lf 18143619768341) (lf 1105972) (lf 1044939578966261808) (lf 18143619768341)) (node (lf 136352328261814) (lf 9371765730346996776988) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348761) (lf 864793388674187322) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310388927) (lf 8781415865796572561416) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 35736342732825) (lf 100064886947894) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371806279240076607646) (lf 123157516910646) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101313240) (lf 8634112164368642523208) (lf 15101313240) (lf 15101313240)) (node (lf 3211553) (lf 891813890684928012) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p38228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36443678d8ca70701dc17680f4a70312a429e537b83ce025c9bd537f81c203cc18a537d868220529bdc11f26f30d049775377807e02b29bac0e106314dc6287806b08524dc29b9c06b26e3128c24147d38fa6035a9b7c5270dd54db617e86eaa6d70bdc37547d38fa61ef404147d98fb2035a9b4c06b030a05aa9b3c69109ad4d963de88888f4701ac3d15329830a4ca29b1c7cf01ad4a96952826091cb24044728700a6c30f045fb535f885e11aa9aec06102a54d660359358a6b70404042c06b01094d66021807ea5b3061408082d910294ae62008318902b01ac96c88b1102a097c00a800725714b6603587c10fce4b62967d2cf04c921564698854a6af0a6c18852c18036035c960879e904322c44105355824e4d4a0bcc07502f14d4e03a81f902ed4d460a3814519e921ae476886aa69f049c954534d88360e0243dc85910f54d2e1ba837ca693103c18c5347824e05629a2d30f25174a2c983480d901a035a9a1c05d056e4d06113824c8fa31f4406b522d81ae14f491687cea67f2c44204533da5e6082299dc40f06e94ce61a8841aa66f018497f533580d603e4054808126671ef43e4529b80ee4a6a998c2ef07f54c96077932484fb026413e4837920220da997c3c108094cb6431874710ca23ea995c90710972404425532980d604040ef820902d24c9e3f18800a64b037418c5323a61e4c86190928ca4a301cc02a9250a62f043c98b531f911a21643e6531d80c2056298dc2ed06312c46479885e950b2a140a28149175d2a16588814b15094c6647d930ea62f0afc18a531585da09ba989c0dd01d24b52988c075024e05e23d9c7b311294a6e176929aa61f1c7c3a148f391ea23ca986d30d15451f5e3eb80d6a61b164462d489192022242985c17f066d4a061908336909310149408848a6131ca42e58772a60f0c8419a530583e60ffa981c32507920e2a481c90512064a3a3edc7db11fe1eea980c849120a23bc3a147ad821a1eb297fc22504994bf607086eaa55301d40fb92a8a5f709fc97cc0d72582206a40cc8fd1031493e02b924ea5ef086c3288266902323b440852f586a605ea979c8010f7b23b43de417b80ea05ea974c06f25d14bc60c28208a5df01b406b92d102e14bb64828848a5d74a2c3a152e9808201fa41bc83706691f1e47f87c6a55f1c0495788b6a5b70264037821b25b609fc973c80f25cb23fc40d52cfa59e2042971c06f25b54b2e0ee81b901ae02ac406c7cf11fa1f123d6c09d00a603023d4c87b01ae1eb43ec479d901a20543ce87a90f7221e496548758fa6035a3d1c0d70f9e1f4c3ce87a30f7221d4965d2cb01054b8621192df81ae120c3e992dd91da21d296dc21b04c14b6603f800502d14b5e054830b0f8e20be47f882ea5ab015404452d3a5a2035a966d2cd01ad1f8e47687e2a5a31f8c967c8ed0fa54b363ea924302d120ce3d48832a597002424147e191fa1f82964c06d008604040c292c780fe4a7e06b929f0f711fd646987f4a56b4ad440652c583ca05a2961c8fd10191fc647f87f090e323f443852c191fe1f4295fc7fd04154af606b929f0ff94aee1ff82ef083d204e086808882eb049c0ba47e58fca234c40952b982d201fc95bc7e1256b23f43dc52b38ffe4ac647f87daa55f241447142578142095a956c7a910294aae48388c992022322954c35302e94a9e177810f06294a9640a80d70f521f5a12bc2f50529093e127802304ad4a8e25e808ca543086c12f482d8616035c416929f91fa1f3a94ec07705f24a6e112826e811b01cc04648dd92161bd43d8c7b111b94a6638f87b70ee14a5e03c842f0925482e01280390499211e088831487f31c7c90543f787f203bc1fb47b58f6a211a93ed27d109108c611782310e2d4a561d992708f671ecc47c5293a4fe1ede3db8902a52302d4285528f8e3e1dca93bd27710914a3619b928b91e24a2648088368f5f23cc3d7885f08091ede3db88ef0e894a1e17f8404a50b03cc2f252838e6a1c643ca83770ead48ee91d803aa5031edc42d527f8e561dca420c905108120e641c84070f5e217a93ec905106949ee0b3834691cf239c38052798e621e123f6c7b30fd949de48288ee9133241444c527587460e941968292a4e723d441c4625806a00dc3125271816a0752937c705244149b617a8290a4d70c241028408a4d30bcc149526788a6006c43388fd0f35499635884e10a05498e3b786f324c3240c48288d6a4bf1e343aa525d8e560f141a2525b804200dc23552598452089c1d3525787460e9c050822705ea0a4a92ac227056a0a42929c07324a30444044524f80e61304046524d875a0e9a925c79124930ec43b4524789423ea2247c079091d491643b924391a61f92920c491247f196c3328716a47b039c076803aa47708a41158716a47301e4291848ea46f1d442d352358a5a03d23acc7330eb148ce0398088915323f4454475b8b3e1d6a918c7190e621d5a917c073097e022a916c8fd110948ae17886eca44f1ae491352299faa061c80352278e0e48961da8768a4471c1c910c3b30ed1487e17b8294a43b08b4148521b8e8618ac90cc8f11173240445c52178e0e485635c8768a427018c0ec5211825a483e09b81d2a41b1c7c33e86bd24171d0c3b8920991de481e4828902a40b1c943a25203860e1be2900c32507760e228ffc3070549) (ReplayFast.packedGroup 6 0x1304045543f80b60562a1ec0dd062950ee0fb8176a76f010c041466f8c464eda334c6690cde1c5a21dc43b08721c5a140c09905c20e1c1405439a56a0982a1bc43508d550d60108176a86708549ac92b504bd50c625b808aa85f12c4248542d8a2622d2a15c07503ee03d2a14c2ef274d509e2098768a84b0cf40bd5423807e12a427c808128434ccc055541f8d621aaaa0ec0212465506e30a8640a82f0fec1fe83af282d50661788314a82f0c9c1d343db87b603d2a0ac1fb2469202610b827f1012091aa09c6ed0dd6186c35554118bf214f2a07c4230901503635982d0a81705dc01b848ea813082c05594078f8e1ffa9fac52d27e950162948496a46b0bf491a54038a521252a00c6150d554ffe3ee87c8a7fb07dc99a53fba5e6082a9fcc42f27ef14a424753f58f024f729f9c03502b14fc61908388a7df4c1c93e8388a7db13e405553eb8072094a9f4c3352512217420253e78bf2082a9e5c63d27950b1e16382c50ed14f96217848ea7c322d43ec87b910f64f829f1c7510b494f86041800909014c9e2f7855f04164c9c0b553df8ad205c295fc8b5257d4f7617e86eca7b7155c0a75259a4b209323efc7df0f494dde4089376a7b3192c24b53d781064ad495053d58f7a020a9e9c52b085e12429e8c05724654f3e2118482a79b1acc16542cd83ee05d2164c2cd0ece0b223bdc2fd0ef60fea9e5c42f096211ba9e4c8850a794f1e3588768a78b1e0417e83fca7831d449e0489d8c7a11ba380c89d0e014f0e0fb817aa783179c2d353ab8f7a02129cec7bd00fd4e3e217846ea703208413f537b8d660b3a21ac43508661c5a9bbc1e90a2621d29b9c1e911694b1603f92b725894da617e877b07f948c63c692309013202440e536780aa48ca9b1c127262605da96ac0fd00920a8c96a5335824e05da97bc4b509294b6e0c292c4a5b31d44345437380b64d1a1b5c36b0e1e0dca96bc81f10aa0f4a96ac09525ad203604a880ca54b01bc95252cf80de4b3a965c0fb2595490603c9240a593145c9c7479d80e21e72923c1df2591241608293809203026c9b348ff85ca4dea47ec07125ed23d604a933491db077c9d548eb80f24e72474c1df26d1239e0ef92d891c714449b948df812a4dda46ac2df25b5234e030824c91a312b4923475b8e321d6a041c06b010501fe035807e810301ac040425f80de097a056c095015909fe04c827e833b025c0ce419f812e067a241c071090502a604a80a889a7026c269448180e21202243c071090d1216038848484c701bc131426780de099a130c06f04c10996037826482e301b40b8416b80da05aa0b6c06d02d905be036816e82d301b40b444d18136134226ac09b09a902ae04a80aa815f025405744d78136135a466c07525a9231e47a88e6908b23d442248bb91ea22ea412c90110491e8647687a0914323b4450480991da20223eec8ed0fb922d647e93628f3723f43cd487d91fa2342432c8fd10f9218e432886290a32194428483f90ca20fa415c86510551fee43287fa913b22d444e4895916a2252462c8df1199230e46f88c4917b237c45e47ab920a1eaa459c905118d216648288c28b8f21642e348b190b222ca452c8591149223642c888c90df216443748af91622352405c8b11015151e4698546914f234c45748a391a6228a401c8d310051e7e47f879e90d323fc434480791fe201a380c8eb0e01223e47487008f57238c38045c7914e171a2a3c88f0a8d006e3d5801a8f4f1e9c00d47a58f4a006a3d0c7a100351e7e3cf801a8f371e6c00d533d820201ac99e52a180de4a82962c11f00da4b120cdc1dd03354c5603b9314a4d30284934526d814249b292fc71924bd1d6638c8758a4ab028492a53bf80ca48ba062c09d0189190e38d864284df01dc13744e9814613a213bc07704ed09ce03b827284e301dc138427580ee09d214cc0a105310a46050829085270284149429581420a5290ec0a124390a5e05082968ea71c643a9449180f212420bec07502f9023e039808e8187027406140c1813a03020bbc07502ed190638d86408c931c6c32446458e361912323c71b0c8d022e039808a8eab1c643aa47578e321d5a0d9c09f0365124e03c8492892b01e424a5239886e48e29dec78f0ed14eee35a8768a7730644105533da67a01fa0bac07502e9066e04b8119036e066a9dbc62100754ed63cc8768a5d320ec414c8df105133ee08192e8950b2a1467d482f85b6041c201830a903720bc40d52158f2e0ec490a53b38d72140a9d8c05b02a5125e03c849690af1f8c429441d9162215a20bc41d0ec2105a9d7c1eb1029220e42c88828fdf23f43f753ad812a03f4151804901514eae08b817f02d14ea616893a7821e0c629d2c03908e14e8e1128252a5f308941284281a5f20a029d0c05724a5487e050921ea73f0bdc37747d580e6015c04540d78faa035a409c05300e6204a9cec4b90115022601580230111203640680aca7372dcc1e28b8081230164048539981ea00bc0bb539785e20c623efc8d30fbd4e562018208a7272f1c5e283c117b54e4643887b8a71f01ac04d87a926e12386470886510c610229c6d327041d4d9e2149366a717018c0aa52cfa59e035a950c2df25414e26439887f91fe21fa9c3c0a105d603d23e7c06b01ae1f3c47e87b90106001c95252d181ae4b440b553859b1e)) (q (ReplayFast.packedGroup 6 0x184c33c55bd803a00ac12955298eca54a2addc4c1011d56e691995b7804609baadac7bf10ee128c2408009010156ce35086a30ce951860f09460ab630b6495255af8f3a0982ad6c7110e2a08daad5c1350256074aad4c3272b4f0eb41d155a583e205daad1c423093a1202ad0c2152b3f0b9c130559d8906035413053d58a7a4f54444558180a65602951c0592545566e28784ed2b331344229888190d62202acbc52b09215656333951aab270bcc1598314ab23038406f87810ddd563e39c8784ab1b08c4137558b875e1da2ac4c06d03da1f5aac3c43f0e2d561606d80d90862018c01d558385be099a0aec1cb02b95606086808aaaff149c34e843f09d155f60cb84cf0b695316459883496d705dc1ba4ac5875653124f6c9ed158a2a040a48baa958b05140a58b0c93db2b145b581471a31258e48a89330296248a4a7c9ed129e05244b149ed828e05144f6539980ea4e62abdc07704e200c407a557991e222e4314557787561da2abac7370f0555ce3908740a4931e5c924557180aa0232ab7c44d2adb182c31455318e720f8ca98556b8d2a4aac3b755698ece07540e9805b0189495630a940124aa1a92ab3c4e10a1155463099550a95f190c3208065295d559630a82850d4d52b6a568336aac71b04a59c60b29661a52ab0c6bf0c1e1a52aafc3b50d7202fc167555d88ba119401d555b878a101aaacc2ff0de9555e89e91470d224542aaac7332aa71e543aa5439a872020aaa8c6810c81553e1dc87849fe70a8c7f9554d8a6a1bcaaa5c0a3013e16d2aa4d2070ee1551e35e8770aa8b4a249405543866e550641f88fb0e8954fe38d86b70ed154f6315953b917a20eaa99c31f028a0cda808c31f066d403e93993069ff30f241fc4a4585420a747fc49ff9fd60a7c892496d8c1618aa48cc91912cf0ecc492493784f61a5a492c09d005e007c04f815903ad246648c896d12ae170c4ff49199232259c492814b126d259e0a3814513e1246648c89530292259a4b6c0a3013e29142e1895b1232254c19283370b6e16d441a853f12da172444c872f02ce15ec2b74a45805e007c0a995330142027c49b8a1313e20c9419b8835108229143978167068e40441c3900eaa731cbc93d5537907e225aa9ac01f00620932a99c0e3005e05f2a98c7910f0d54be32c8716aa5b0ec404e801f014200c49259529a8be0b42874c8c5109d439e16780e501b20c62815c01f0062094a7f3c3472a5a1d0a7efcfdf2a5240ac0de8fe69fbf3f7c874501faa5a0d1a7eec09d013e439c7ee81c1203d54b63da88faaa5700fc040933311bd279e0a589e6918f231c484502181ca036418a4fdfa04207047ef5529836e06e47e1552785e608b41385525a56e05a2a91c2ed2a35548602f80c4aa3f315c621844b186908d611982350e2d547604c82d70fad546e1128270a713145c21484872712135aa8cc06f042a1e6aa17c42f285d545e3288484aa2b047c968551385ca07bc43a4245842a0912a88c5ed0ba9543e08782b1018954360f9839d0365542e3478292aa131c9c3b855078a561252a82c2eb0629540e17582ad2a03089c1484903920623baa7fd2190e8553f6a7580f5013e0e9aa7dc4f109da3f12a7cd47b0d2d53de37a94f58f6223daa2bd457090153ce7e681891f6553c628884a328ca1212a77c03f09e202aaa76d33301514f6e02793daa9d7028417a80f4a9d31ac435354e785f209ba3edc4ab0aae1f6c04054e5822e047c7da47db8fb6053a968c06d25a1538e03294e18c7a094aa6fc065007553763c78782a9b71874a6cc73b0e2d206e16b830b103609f2a6bc2d7042e0a7413f54d581e6038413880230115534e0f8812f02f952d629194b4a5a7077c969816ea9a307cc1ce82f507e9533e1ce926ca99b0ee413c83a0a9971bec3b754c987f60e6ca0b431b821e0312189c31b01be0c4aa63d27310bd53161eb832707414a4e1e49292a98702fc0ec54c185de0ffaa5fc6090c5552f63638770a9771e543b4415d825206ca0abc15d0042055aa5cc6c10ee152de17a83fca4ab0bdc92a54b5886e1242a59c62908e722ec465446988d2009423954b180be13fca57c43108d552b637f8628a9570f041c654a9812a026415354a7863e0f141a354a58e22190c3208065086611aaa51c8b310452136426927325015286145924ca93f1b0434c549d8c2a1a92a4dc4e10b6152660d585b2a92f186401d54958e3e1d12a49c2f507f552464348886a91f1c6c9dd548d8c32185c01d548b8136026434c5489875a1da2a43cb11080d0a9e18382a6a90b0a2c353548385160e82a40c321071d51fe1138292a8fb026c04c9478a8f723cc46554798c161a6a1c8c32507920e42982c2f5073a4c12a3bc06f10f24b74956947590ea004413054738136146c45a547180420932a37c42f095e123a447c6571186223aa36c05f018551ae0308252a8d31f1c4395467890651969c88082a8c7011c03680fb28c623b43f087c4a8c70704054546185b6100c1e9545f8e36094aa2ec61b0d49516e16d84030fae10741e95459808a127c2419457a7220202a2ac0530185514e0f8812f0365514635c8508a89f038406f93dd289b186c375544b85de0c52a03c0a9280e082aa24c111245f0164917544783d60d040b4544581fe012c27c80aca8031abca005443836604dc2d8544180ae) (q (ReplayFast.packedGroup 6 0x142a327c0731e8e3d3219fca27122615cc07580db00e601a449c81ff040a25a419f95f503964a6418b864f11fe3da24f9c913024214740f1902d0ae601a451b853512721bcc102833e93b301cc014801d02b239ba162c75f0c050af603a8073057a3cdc7b38ea10ea2581a15ec56901d601cc01589d9058a27cc7a98f351d420af453483af1f0a0a4479c49f38eca1d9c00e802b0ea209349248380858b007401582c5049927662b4876709323d2c3b380731ea63dd43248a6913b227cc1208a5a88f7058403b8073289a3cfa0b0c47b0952058403c944d20ed40961a088e6a03306147aad3fb00fd3d2e3a8960a8a770a8c056447b80f201f40b08075219e577488643978c2619021a1c8f70e8d058603e849f094601d48689025024101f624c802d003a11ac014801d02b20d0caf4812100ea01f42b4901880fb0d0c09095e90a3a412c24c8639205a15cc03b8075072e42143a89019208a07b423d8fcb09fe140483f84290a76414404d82d9020601a4817887500fa4b740b08487002a096c977447b893218e43a884eb08f6414479ed6090a77571c20ac415284d11ee07c803f00ee4114034801d00560b6423d880d20760a6c31e8250872f01cc7a64343824257a428e904b205a126403a807309463cdc7a98569072e4f040398f4b0c7a3cf429d83429e97025404d8f2f09fe3d2a1a1c07300ee3cfc10a834300ea3cdc0f680690fb222c42ea92a50ed603b407580730c961b1c3768f54872f57a4251904b00e63d4c8168751072d57a6825902d289a01e483e95418ea254ee24c85a4a5c7085412f510f881e571a841c27b240141ee36386548f671ecc3a350738d8e0f14a84504ba096513482e504ba09600740398029094605647a1504b80f2513482d50498e461d12821d28d0e8540e607580e90f2e1e3c1fe502f82060b6445a92d10f72001403f502da89a01e4816902f20f212b483b502f894a128c840502d80f201ccb098f48a04b15a44d4502384364a92534c029003a29a280bc24106763df6a9d86309ea30b7c97142bd857a234a7a2c903261d3d067b583ad03653ce67be829f13b111ee16c821505462034056847b0f9220441304ea1805200740a94a69876a056a4d7c7310ea522de0c381df041d194e97590108c9f289c18389d88c7300b400e871b08dd15ae0d5832707450486a2681208acb5504940442b805a007423786b508d50ede88684a3221d0e5e24c868c843f23c49449010843b0d048e54121ab8226bc090807900e63d2483b907d095a41e40828f471d4641ec03a901700ee410cae0849901b600b400e85fb205a077c0c2889d0c7211bc81c87690c4e010c10a93590f761efc4038803048e082c107829b036a10041db80c11f8e06e41509023072e4122090c12109464214ae089af0932048424f8ea1094a128cae080db00ee01d4016801d210640648229073210217ec817810103be572c44e863908de40ec3b48627008608549ac87bb0f7e201c40182470416083c14d81b5080203041db8fcb03720a848128397209504860398f512b8201cc03b8f3f00ea3cdc7a180691e76077cb0b8f4f1e9a3d1caf48511093604243a8812108fa15942b5821d0686087c04d80971e9616b479c434380e601dc79f80eb01b60b9416c8f4526923d0210fc1df01ae1f5c40192ad068508760398f4f1e861d4403b8f3f042a087c10e8f3d116e23bc31e862d0e8229a21a1c1df04ce0cf40b3837f0802083a10ec21f043a1eaa090c07300ee3cfc03a8f3700d2244c52e833f06860b941a0887525de4b7400b81210246121c329864f2c350d0e03996111ea90cfe32882e710ea4b742438017085a10ac9778343067e586e3a096198f5623bab0bc1872c2b158449c56139e9e12847a656119e8a0fe43c08a5eac1f21dc96e924310ea003c0b5560d8c26190ab05c68d0d16184c323560981d6036c34686b70629058616c80690fa21f5cad8879f255a194c32781210246097c3d5816111de1d044a152cb812e4b2ab03c3b3070158163048628ac070b949be5601a5120cea750c02d003a1c6c2378ea0a1cb077c87255ff893e468a44ec02d003a2272adec63d2b794e769ce87c8a7ff07049ff55fd8fc205a2849c07900ea424c0c0902cabf70e6c19855f98e3e1dbaafbc4e10d4957d635c80bf0a1557ce1e0928eabe30ebc1fd55ef88521342a8ac1e52a2957b641b88f0a6434c843a353ff81564ffc0a755ebabce3e2a41cc839250157a60398f52a8cf00640039466ab9f01d40398f66a4bf1cc492f5071875e573a7a3c0791e8e128c25490709e8f01e40398f4909363d1aaebc07500e6575a960c5bb135d05860b181612581579e25184a9233d5796a3480aa8c7300b400e863908dd578e35b924aaaa71cd41bb9552a7d30c7c9f4545988465162af0d53b0669577e07680e90bc957760c2891cabb73e3c0c38f5cabaf40a4aeb8f4300ea01ccaecc17f1eb9575e03a902900e63db2814d029030a062c8095029a0520604848417184ce1f940b8544d805200740ac467b8cf2513433d55d58d8e1dbaae9c4012b8d574620288631219530e1da94c2ab9f06ac0e955cda5120cdaae5c18503164062ae4d5c508dd571e07580db06310c46156831092c70eac20d494f929e258a49fc93f125e11f449c55c580f201dcadf55c3935e57062dd89a2ab7f) (ReplayFast.packedGroup 6 0x19447a55077835616d2828c1ab209716cc38a83a6a08b025c04c9480a077037c0708293007213a281cc52d05ee03d2816c52928dd406638783a09faf09041544fa79f4e276c35789dc9f4f1adc3598a669f2f23cc3a14f95844a09ba7c2c32706d93e0e1ee87849ef70f8cac74f7985da09d20a8c55702a13dbe01a802104a53dae11282729ed351ec3a24f638c2a1abc3214f61830a580a7afc6f929ea1d1a7adc1031e953d6638a83709eaf4adc0404f5580ae4bfa417c29d105d3d3629382f70d421ba27a5d4672b5d3d2610d95829e8f1e3c3c34f41a36e4704348916894fb29fc53e858d150d3cfe8148f8e9c071cb439187291cd138068148f5d2052061c7b6421d894608726ffcdff1c021afc7014dff8d8e1b046ff4f3d8e76184c33a4f3b874e0ab492b4f39889e11346194a5f807e297a79bc073021a48d279ac21505ca097a799c10d28a9094611382508f6f1c7c3db4eb3884a13b42684ea187fe0ff41d583a699f71984acb4a69845a49a252fc0f929da01fa52ec12f255125a6358862109be1a92373cb2b167e09045964361814601d41b4836104621c5c21f803a8dcb1b9407986e6927f0a2c165493b8e161c14388823111ff0bb4138489d80be03022bfc4a709f2012c07f8511084615fcad1887325ba21a444484530b1614f22bfc4a709f2012c07f857b0afe114ca48853c8f5315ec2bf85851c6918e604b80710aba07a43d495a282cb108c28884f90096511440687c902ca4b742404479822256ea23bc08f011a03841dbc025091d0cfe39086092af21d0a162d6190e850846328959e80fb01d419f82c5042201f41db84a5212e062c48e43b780ea01cc7b284a11ec50e560e08394867f0b141db807500e6573c108833f08ee56f47ab447780ea0b1403983b71ec6126447f8211067e18e4ae7875100fa3cf47ad810b0a2201dc7ac857300d2013410a891d138624444d482d908fa11dc39195b104c21d0440788ef11f21e7c44c87ed023a06540f1856e876f126410882c5067e18e403a88ff00fa04ec0758077005a007401580410946437c8548751212a572c080846f08d6227431384eb213e08549ac87b90f7621943e3880708f6091c7eb829b1e7a52c485b90db053a145c21484d32a1642aa19fc075067e127c25190d0858b084403c893f058a127c1db893b11fe0844162849f094624fc8f18751093225a403b915d00fa060403484791e7a4602162c93b00fa23fc162817f2a761d4452f42c5927e24ec47f821100e629744a187510589297649d84990e7e169249fc93b11fe550403e8a5d127e060452fc0731ee5297603e817f127f24ec47f8211093200b400e8a5d0e96572449f4a5d8932169449d47b78f6e1dba0b0c04702c1296e10a95b0946f070c1054a278f5e1d1a4f9c27d104254724ecc33d29a111e60ef8101022e33ec16c87b90f7a1f8496188e908fa11e4a3a49698c723c3a49dc93b00fa060448e493b80fa24ec10881832c2924ee1088969127611e449c493b92d201cc03e8f7100ee3dec47f89d9067a0d047cb80731f5614e449d90390c09276648781df00e6045c03489d9259a04247d549d980ee01cc7bd82d905ca3e0c8878f9692d301cc03e817f1ee1244e386871506e923fe03e813b2bae2472468c1ed0e9f15a40b54395854602a215ec307081108768ef84a923d1084603e82bd042204ec849891c842301f415e8041093201e403b80750202062c1ca821d0e9e077c85390d5216a12a429c8cfb219e43643dd87bf100e200c108807500f201dc853802d003a2274237909d0c4e085418382468e9f0af403e818b00f201dc03a874f22be43548c288d119f51d3e15e807d0316040402085391ea908761ca82bd020201f4020807900ea087429c88ff0e9e42f247fc49900fa0af41ca821d095a23fcae9891291ff01e403a8eb321ae23fc86c4913831601040ef933c843b0e5415e807d00f201dc03a91ad22be435408b95c70802103c10e932891ff1d4479e48d183be062c08087bf10065704105474f83be4062327c7c7015110ae0ef810120310e5603e81b5129d0af603c807300fa3e2c1ca842b1f4a3dbcae18fa30bce01cc03c80751ec2077c08b817f02d61f8c40087e9116239ec06d801d0212082c15e81b503823ccc06180c10d721da42fd8fa70a26174223dc1c101f602aa215c07900e601d47b0818312710e5603e807300f201d47b08f8b2b863e8c1ca8fa5030623442c086050e9a250a1cac07300f201f403a8f61072a05fc7b7439580e601e47d195c30bce3e2c03e8f6f02120af403980791cf612642d287510f2611ec2158768857b01cc03c80751ec2077c08b80771ef203ac0748069057a082c40087ff0fc61fc44769447067a3e5420583f507060e540cd8f6a857b01e403981c11e6603a406d807900e600a400e81b5036e3d04060416183825022090c04701f64ffa03ec16100fa01e403982bd00fa0584090847b80f201cc7d482c59f42126c7d64121a05a048424c9236824305840908073289a3cea090c16100fa01e40398121057b3e2c7c4849b1f1904860b0807900e60484a268f48824304842e482c5024201f40b0833f0ad20af219fc07500e63d7c24d8f62857b01f40b0902d13b2048423d82bd0ed2193c3c787970e9e14740f1857314be2974513871f0e8a23dc3d889f3067e)))) (q (q (ReplayFast.packedGroup 6 0x75ab5dd55d0c815ae653496b786a20e82b5acd210b6d52de1d394b707455ace18386f4ad2b008c01a9694ad6311943224e158e2a152cb3080232d29311e62a85c1188d0c1671b85c11c290c06182830101ad1ece22187b29c6b16ec71a56af81c2179271ac5bd1a1d384e71a8e128edf1b04395876e9c6b16ec2de8e0c9c2738d42e08e12ad5b149427456ab8d820c1cb4056a991ee230c32b56a78d7a1e0ab52c2fb04dd5a8e10b87a1103a09f2b50c6130c895a7e36086f2a9b3008c01c846a9bd71c6c30994d89bc337842de8deaa9f353e43a154078d6a02eca03569d8e561dc22c3cd6b0b0e35323d9c7b30ab55a6e18f872506895a560ac9694ad1b355c2c68d4aa4eb038c93a532b813a028c283492f80fa24ba013c09f004e5a426fdd68b074137ce6f9932b2d1a2c4c3d48e2a9be75a6c6f98dfaad37388c71a85811bd54ebe860914b1f1e45dc82f919905ca0d040c08103275d37ee6fd85771c9d35d638f87250e4235d2b4cc60f0d7e1a5ab4bc7250e46339a690c5250bc92b065608ac30b0a3482560c5950afa2b02b4ac3af03a55a4e36087b6ad230e8c1d280a12d155a3e04f80a107495a362ca857d0b262be2b45c32d065e00eab44c30708095a1e0a792b304155a163c883dd0f0d5a0e36095f8aba357443b84b6b87ae0c9c5b55681a9ee4c3ab3fc6c70de559f633c86772cf714ac247527581de07ec93a55af8d6a56bab3cc71b0d6a562aab2d565104d59de36086950df61dc2b3ad1ff1052218420256738276074ab38c32707da0e8ab37c32707da0e82b1ecac507ae58f2b36c2410e3e59b280cd28911351cc63c687308f130eac3c48791203135e638f87251af159b6987966ba43623c437f8836acd31bf4af0566784822f42b32c24117b1598e53483a0acbf1c44386965eacc30e9c1d182f50525597e135867cacbb1c4c1d0565ba4321d023a2c60f0e8954f6a9e833aac5f0c9c1f483a0977358bc5d285bd177158be2e285bf1c2554260838a5aa5571b3cb1792ab2a11596638c83270e6a1c5ab2bc24118ad1ebe3d78742acab0c9c1d454ffa9fe55b2b26d62f25565932b29c241178d5946387826f0cf9593e0a49540ac9b1b3c393876eac970c7cb0d4e518af23942565c1471595592638187050ce940661ee9018ac8f296c7dd474588fa16043a24b7b8b762dea3a2d6470e89216642c88eeac8f23dcb22c8c30ca9590e12096418c121c8490d54978c92190c2339496a50f0ee49434df38af216346f9563f8b5e1c5aaf6d5ed240958f65348f84ac7753343b8563987720e82398c7310f0558de3908742ac6b0904b19c31f066941461d79050ab0f10f4ac3563184820ceab17c60f0d9e1a52702c7070ed12e7e1d5832707ae0e8a5cecb9f1c0a2e742de8ba89c0b16fc2e28e04973f17042dd85c3173d58b65d885c51c1936e66dc85c5171d58ae17f82caac53531434d562787721012b12c54b036216caa6dc32729b5588e21b852309d158868e891cd0936471ab0fc4c300b2132a80cd0190f0d57b618f95ecac3b16043a05541aa821d12b0cc0f107f9585e1d894baac2b232c45d956ca8eb0eeca3a533d8f1a4cf2517c07d145d584e1e29474ac230bac14c560982764a02b03c197290157a601b802502b1577618f8338abab052419b55d38e321e4c3b4533fa67e1d12ae7c8b311ad572e39583c50ee157260d181d4ab7b0fb4ade55c18f221e0a162c60f0e420b12adec7390f1549f693e93f0ab6b0f04987927727e122fe44a88beaac310fc21886409ed31c847b49560ab63565ca13d427121137d62bc858d1be956be23095508f130f743c455a591e21d0aac1c67f0c26560a1cbc67f072d567e464959b91b21bcaacbc7272ba9560e3998674aaf31b1c7205565a4e60cea544c14b02922a22996d32d08115506b0088f088e7182c239956eaa77009412955378e061da2a94c30f05a51e263c88788a9771c64a5d551da90249f4983447388e61a6aa8bc6bf1c89240e4818744aa2711f432a55118cfa19dc341848eaa17118432354f18d824a62a4ec83f066d4a362bc928c843f087c902528d863e052c94692049a471c7c3948d22a92323144858770a8eb521c902545588ce092c323542791e64c3aa11c6c72a11501e233850aa5a701b496953ff909648029f6c2eb06314f56a3d949ea78b54dc19d53c1845a0bcc14c47898f121e1c39b8f4ca77319f4343533d8e621e1a0adc12902b54cae2c385890aea37da994c57d16114c9e1e4930325ff4cac3b852c98d8e3fe2949c71f0e4a33ba93cc10527a949a63959292a4ab03eca03523783c64c9a140c1e70501054602781508c73147431c4395820e0e520b0c0fb02c148d63b19528a0f71c9c83d521d820a56d2522c4252b3527fe52289fea30b01bca89518182024ee28afc5132a21457608294f0a21f04149644f37813a3cda49fc6b3127d14ee024853aa21b1d9c92a50db83d2067a122c0430489435e28f9516a1ab03fc9f650d181fe508a480c517120123f617188fc91eb00fc47a4eb38a1e3aca23dc04708f5433e3599564a16f04bcad250b5878a49fa855c1fb278923b603688ec91d7044447548df81f2237a3adc7930eb53dee3c88f7aa1531abca4e493b8cba24ea4d7c78d135d429e3c69278a13f0bcc90e509da076031401180250526425607984e8a127) (q (ReplayFast.packedGroup 6 0x190286ac04b21a95b4638982292da151c601a9470a12f10c401d4f659eca40c47a7818520353dc608b816a9ecb3dc47b2818b212d3dc60bf81811ee15a3617a8298a8771a4413f4d4986e250ec1b6473d8c2a1cf22c9d68d0b263522bb9c2f904e11bbe17e86eeaee306840e954a78e56529aa8ac5692a2936c66d883bb1af55dbe1718808aedb0f04203576b89ba140a6a6c54b03523534b5685b69a9b16c42d984e9035248f26a5c1a50b65239e8608f8f22ee452c47391069a9335246a585891a99407e38f901f2929351639d975d0e2d34f669e8d44ab8b57145f0576980820202bb3c8b30d2d5d966038c1d077630c29b0d75b26c22fe2bb1c3712ec304cc38b5167a2ee44b414e9166aebf185435593410c855d76194975c943b01dc0758a1c8e7b1cf4353575d865600eabadc3c507923022817c2fb04e1360e037902e9a8b360c1e48d44aeb306a42db4af18b7616f47074ae995d22bc2babc5c9284d5d5605f8506aea71c541b6575187824bfc1c645878b0e357a6c3c58d1b0d5d3e8cc91770806441aba6c3c107112b961dd8ae4ae97062c7c0574580c60562ba0cbe70af22fa2b9acd7f0792350269ec3c5078234f2b8bc1a50b6d577e39a8a30ab8b4c1c60455ab825604b438b53b58e3e5c5a518c32b06d928be98383c124f91cf635986151462190c124864100ca1aac218873d01460ed438d97350ed21e6451786150e361cccae287172b5600ea517c73d0d6618543558a310c82190c032824908625cd429380a30dda03ac077803b035228ba518c6b32bbe1cf435983b50e3618f45188397276928c630a86b30d56149c376824b04921cf430a86b30d56149c05180eb01de139c01d81a90a9628be2f285b294130f04a11473d8c2a1acc355852701460ed438d87692bbe092412584e10e7a28243208431145e1cec36d95c52e8928be32084310a4e5cd405186ed01d6037c01d81a90b6617ec24b94af2466132a504c6b30c2a1aac29395df2096092c12486bd0c7a5d0437695511411287603a80e907f60daa504c6b3076a574c0518a09145e139cba24a098146139cba2807d14622874b9f8a08ae8b0ed401d974503525d2605981d4932b01f44ca5745ae8a03d2ba3c72318cd5d160d285dd00765d0e2a585b2ae831acc30a86ab0a4e1c6c1da87692bbe18f412582492ba603ac06f86db2e821a2a72ac7211ca95d0605184e7007606a42a585b30bf6125c91984c4ae7f0f041fc55df876a0b4416580b3272d1cf682586b3076a574c30a86ab0492092caef864108625cd439e53e987764fa2b9ecbe50b822f9ab9ac52701461c342a5803b01d65714376473d876a1acc30a86ab2096574c38d82490496577c32084310d1e1cf432586db04de5cd2b9dcc5d0b82313ab9ccbfd2e6f17045fd573586f60a6c8a788d522d1577e29380a30c2a139caef870d0a9600ec03b807901d601f43768681145e28c44fe8a0907924832aefc4e70c2a1c6c39e865f0e2e56ac198473d8a4e028c37680eb00761cf4ad58716a0970ed430a86b305161a9caef81ab20960e9417e878103f6505aa13d4272bf15cce40c87fcabbf1854359828b0d4e1aac051871b2a7a577a1edc3d907b5577e71483b50356412c1d2924b2bbe5052b98c1a3074954f635992489c530ed4059830f059d2bc65788dcc95d32ba4575c57915d216445754df78a9213a26e9c3b92971370e120953c95d3370c2c28ae895fb5cc457e858f0af637da578cdd30af62bc26fac3c507f12c262c6859716112abe6fa85790b222aba6faccc90b0a2ab265fcdf50b1a15e465f4df59992160465e4ded9bea37b42c08e289b6b36d42c08dc2ae6338ac58985831bdd2bf657e857716395cbe6688cd50af62ada7becf7d0669587e265961f24655ca613c9728ae5b06ac2db572b8546297ab94c4cf0d355c9e06f80dd07f95c963058694ae470df420c57218e7619dab8fc71f1b815c761e28404ae371b04a7b94949bcf113c6f3571984822f32a89c6bf2a25566e45c959aa4eb0ebc0d19274ae2f1ca43958d62ae2b1ccc3c9859f2e271a0c3a957118f26167c302570f83565b4ab86c3af07e2068c1d14de7889a379ab85c5bb1c7559a6b34862aae1306ac1d15707a84e5a0a481c71f12055c1616d810b10595c0e2e485b4ae030c1c90185f708115bfe0d58b9e9cb7396c2dd8e3cadfb4c7c29e482b905647fab7dc10b10350d0e45e8342adf35854b7356f5adea1d1a4f9c2d713e5592e392964aadef1d04b7ad21912d92c5e2c88579162d5526aa488d6a0330cdc80c856eade7035c45385d0acc70c9cb318f84ad93230445c886311b21014b6486f4ade302ec0ec55d5863e5752b77c24117b55bb62dd8e48add7065c0e956e98b76347aa65d4cb0d2d339e394872b19cd5246a4896e78c161a5ab72c6c10d2d55961209565055120ae4b6882b11815b8e2dd8bccadc316ec68c56df84825786af0896c91c3238437c56dd860e480cb6dd6cf08095a560d59694adb3531c19b47eba5121faab6bc1ab075e5a56b4a96d5865e5b4ab4ac3af2d295b4e0e9943f03a95b46320806504995b3e3d888608f6704ec3d956cd826605e2b65c7370f095b2635e83b9214d5b1e1838c22ad8b1b04b4056c3899e140ab60c4cf0886140ab4ad6952cc14fce01193f29c2b0ebc70a56bf8b7a16ec62156bd80be) (ReplayFast.packedGroup 6 0x5162316c8b9106e1bfc31658b5820a040c77a58b3a70619dac58c11702d9098e10a8262b15f149429686a4a5d71c949759632a7d701949f5846eaccf599c63458ad8aaa314ac55c2bf049d62a637f8334acaf2f3438d9656b14f1c6c38c868cb14b5ed420d58a385162b12957d2af0c51628678880651761627e17382d91df5627610a989b85b20982c4cc7c708f5219e4388866b12f13fc23855e581fe5fcc27895e4b12b041490e538f8e4a521a5d8c71b271d2dbe5d8814916dd2c662c88b18b127052c59e57ed809e5fb2c48c73b06e9623e190988d84f60e3ac45c6b33113186c3535887aac213a2c42d14f21860d048cd54f98c1e1afca7c562b8776480420282792c555efe17f97bead930c1cb64482b84f620aac41d8270cf96206ad5803ab0ff0db41b881f72ec605daaa7c4050d7a553ac3ec241274961ee143924cb0f31b5c7bd58778d6e190ac3ac4e120ed61ce296852528b95e260fa9788996f32eca118cb6b0e317c4106586f80d6040c16b80d6a5ab100c16d92d4b0db1d9c0ea586b807200c40158023075e37eab43c11703be5a1a440c42509a6220422a579580a65e52c34c3c9064a0e22b1fd63f074d4db6296936cb0cf171429d52638d6a1922729c129025a16ca721c6c70e4e498a593ce53164e15ec72157538e1a5d4aa73c22506c6539a849c51f212561962b09456b0c703e4041586183c204243ec585f8dca1ba42968786b0bb0bdc14c585ba4020eec42443e78f220f9c3c35859889618a24f3c9e71425615e012808aaccb31d4b328bf2a9eb53d437c585580860202aedd5db03220614860585384ea09c41ac8230b0a30ecc0ea584f846a0a42c26c1f3073a510ac25c22d0cc609c2844d0890ad241f2c04c63d3011612621485170905611e01f8080b08b0c941c55843a70e2b141be584183ea06cac1fc1f902f560f610b829d10354e360ef938cb077077cc1c938da71a05a2c1cc17f1f8160de04c82d7053a20b2c1ac1b9009202aac19c86f0f9960c602b8253049a60be35b8640b05b0ed435995d2b0571e4c30253e782124f9ac14c6130cfe190ac13c22d05e609bac12c127262605f2c11cf953043015cc0fc0df24656076088931ab03701540ac58198a4610dc24b58178026605600c92a4a8231284a08581388625ab2bf4c6af2fd1604629086d4b01f01b403783489ee31f8c3d085431ee1603627085b6b017176c2d9566b85f609d2b34c1492b994e969d286fb2cd14e96b35874284ab01949d28254b013019412a4cd98ebe0e5a665c26b0499231e38885b30b6e10fcb564773918e1dca558cccb156216245564ab799a233642c58ab6999716542c88ccaae5f2abcb9748ab8ba206743f888aab00f1ac4a5d58058d7a4a62b82c51303de5c12c01c8c31215600627385b0a5af20fc9834221870a088496b827cafff042c289882caf7f182c45e88c52f7e18aabbbc6c12eee106c17f9680ab3f567c34a57fd80ca425abfdc7930b3e1d4a7adc2d91eb51f4e03587d292fb028404e82c912f95e460208119036e04040ce979101015fe60f6855f1ee15fde28e95a2afeb14442b095a2afe7145c2148480afe304640ee819cafdf17bc0f191808fb701043ed53df83da4f7abf6c423093a5fae2ab8452a6d71a849b557e98c2a1a9abf3c10301055f963918564afc70ef420257e18c365212befc1170a8a15babeec25d0cad5f6e0d597d9875e0e8abebc6a109d15f560a590108f131c343c485b0929f253c80857d386420e2abe8c2c306295f3e08082092f9b4bcc04057cb893e478aa7ad4f50e855f2603c8077228a15a48a64f73830205fc7b957c780ee01d4389870b06e15f1619087aaaf8715a447457c1864a0eec1a257bfadce08e413c82caa9070eb4a4157bda90a0a2cb2e54858d665212bddc673205d0e560238394a8af05fca2b5451817e5142bdcc7970c05515635c94549e6f07ec79b493f875a24fa29dc0fd0a75559e3589566af1f1adcbc7416580da0592966c06d2599516e0f0945aac1f01b4b07545783be3dc290ec4a9008a0202474c185243a128c92188e9002e0014a2b57b780ae48eabdac30f061a03d2bd1c78f2f455ece0319436af63496cba257af80aa022a371c7370dc61e12bd6c78f0c015eae0a59280af53018c23557a785060e92a43d4870e855e9626c85b087cf0f9c1f280f4af47176c30156d9adb25db2a94c0b32a515e8602c808ca5fb037c97e579f8d4e427c33e579daef60c52bcdc09f014616dabccc3550e2d5e5e386870f0271009e1d7809f0142038c0729417004d5e5608680c4af271c4c385836eaf231fc43dd46718ce21c5a6f2c3b303b12b361e08acc9bc337842dd85c11bc9164e39d86788b0f164c2c3578f8c320924321578d83b20754094931c9b6336c46ef4e558076069cb484e039c06395249bc60f126d576613d94aa9b6f0d6c38b42a584f60a926dacdb50af216346db5029a0523db4aec8f42a98b531434b578386425e0abc5c5c117c9469e14e93f0a2c709e49f8511d8ec207627f9d1631fe64472578d193234e1db48d5430595e20c1284bc0a3212d5e260fd83a2af0f16ec62f5785878a0f0464b578387820e2abc0cc0d2eff17046074cb5996616ec65a574383525d0abbec5e50b695dee17582f10d4d5de613d8388aeef0ee41fc575f8c2a190cbaf977580ca))) (q (ReplayFast.packedGroup 6 0x6147db598f8ad21212923c33d304e3ef4171809901de09bc1128fb9004609d406e92331e5e491c7e8851f0cce3f1aa06c0f101ba03bc331941906321ba4a9383b128194b4e0ed82e90a3e4b4c2b48fcf03ea3ed4a72809725994b4eb0792d3013256560098fbd090e192ca9354e39fa23cbc08080ef044a5654a8d8fc70c96198c7e9851f28b2538c7e252dba5b63ed2cc6d82701323ef2cc5c2ad0629662619e826eb30f04143e95985b2d208b47de82251f7200e4018802b32223f1c2b48fcf282a615408959838ce66442a70c2e31fa60b5c7df996930a924ee0fb817c86d3609c7de422f927614441768105094608bccc0803d008601147dc8fc5044a5382117c0711d0e1ee43de88710906192ca93827104ea3ef4117836306d21c5c7e1994d03de079c7e785ab1f696606251992cb2ff09bc01a8178b2fb143ccbdc42509a565e62148482b2ef003c0b459759f960bb47df82fb326565ce1c3819e82e307ac0368341002221d49778811002a099a008c00f002205c2cb7cfb332db0d8c7e159698cc63f42bb0c1312ec14ad695a8082b0ab3f2ccb680f702223cbc7e58fb732d23eec06f98551f8e65bc13858559f6e0444797818503be02640358fcb01ee128c474856930aa3f3c3dc87bd116a65341718fc332e34fd47e9596f8072038424b596d8a1e1444cb5cfc930323f1acb4c099030a077c16f9433248e580c19e85130a2a3f047e18fcf1fa6659e20790aab2cb0614c9d59638ad264ea97ad2f51f8165860c88084b2bf14547e5595d8d4216dacadc68f0531656625c866729aa1242cabc01f014603647e48fd101163f2c25c99471f8d655632586ecb2a701cc08880f4b2a33ef41568312b29f078416d88b4b29b02641708874a9bf10d4a6f5947b2866534ca38fbea5734ae4107594db29a3f3ca2494fb1f8a0444084850f08f248cc7e680212822222496e97f526a63ecaca6d44929f6042428785f10a7a222496e97f30aba11e47e65947b28e652e0ef81dd1f6642dc7da5947b09601c404d850f02121f4443f88b5110a651c084850f1f9a5044a7d9949897e5e82ca3d2a3328b3acc7e25647a806192c3339646b0970b5416b82d905ba3ef47dd984b1fa5650e24d8fc500b21264046594185b21444038810b01c214b42938fcf1f92026c7db81e30be222d44428fd13282126c9178fc4b283144429e922f29f544960f681e9224a3ecac9fc6f11f7d64f62078fc0b27705f47d959378a2a3f4a044c08901c264dcc9cc4b91fa164de01c848eb26b123c070808ab2671bc47e9593188463f12c97c6f11f9564b60828082b25707847db592986ae3f02c93c3511f81649625980908623038417a8310a047026481159239f7a53447da401980320842c90c10b05ce5e162519092aa5f14447e5543980060044a1c537d9f6653cc9be52f1875e07628f0d5271f794496a698fb4a123076c0bd4fab8cbe54ba7cfc4b119f538be1da80b303b136c66d88f9f094647826d8c49b093e3eaa658c5910b2a38ba579cc5f0782303a572cae5193232941e48cba95cb5e1465183bb19612b6e5658ae515e52b2e5658ada8313441c7b68189212134f669e8db09a8748146b94ab79a860f246c04ab182024bc2556cab1156d2aa65448b1494ef29dc5548b5302922d22554c145028e323253bcaad14ee052c554507fa24a41fc27a8fcaa24b13e42768fc8a237449488d82db223d449616b82e12249647e27688809cfb39e4c4b8e7caf7714acbdd591d8e364e8abddd7bb0ce600e424b416f83be15840b7552b81f254aac4bc05f0e36625ac8dc88710fe134ac4bc431312d64660f287f50339645e38c83811d3d64565468a99029629d2c89d8ad0e32644c62a857918dd644e38c85750afa3172c88c52b092d643ea93952305a1643638c83811ced642e38c837b1e092ec602f8bb0b21310c42375907a5a2583c567c01709012b365418bad02922db2565cacd159d2a265448acb16e164161ba96d1049d640e6748c9f0482359ac80c3c1078a34e2c7fc5bb0b7e2ce2100d8ff040e080459958ff984e07fc59e58fdaefa03d2c7dc135036563e61388374b1ef35846cf83bb1b9d594e5f09653185163d61d98156b1e7128c24d8fa0b1e3044404758efa95e11a2c76c023007211ba9a3c063268d284e1dc969a941f284c2e08a0eb1d7028c050809f07521c542db5277a40a49dc900577d81ce038c051809f2ef9489635c9224b1d300cc24b5767854a09ecbb38822b1cf504c35458e58302415ab6cc3212db1638e38d86b72491638635a932ab1bf028404f8327249963760dc820ab1b74b7424158d990f66182c6bc0e701c61792c6ac0a1013e0eb41d258d387560e92c68c3190591525e35a9496b19f1ad432058838c26620aa4ed56d29fe230437e949c970f633c5c385bb1709633e2df85c31b29633601b8549319716dcc20d8410b612e5e5cc9423172d63266e285bf171d596eb2d956cb18f0eb415882ef074e07cc07a58a5876a6292ab1c50b0a0e110c2679562b18b0eb4c6282871bf5631601d81b12d21630e26c85d90b616306145832f03624932c5fc0a101465002c5ec28b075a24fcc5dc2d1021e030ac5cc32302820cdac55c71b315562de227956cb1433a0cc5b8f229573128c25498a094f32ae4568814b14f16286c508f16b16f128c78b4837820a) (q (ReplayFast.packedGroup 6 0x2241789953003e23ac7e852b78c963f4426092d8a46f0bf408893489eaf0404452c19101011e8e3d187d583c63eda3d1c4a30e9e147c03882e3013222d43dc88a50f4619447dd95230fa91e8e04c82e30a3e1d3c25187a2914b1d3c251864b0f4521563a7807128923edc7e281e309364b82417c2ed062a14941408fc926e221cc43f882f12023ef2417c5251f924dc443d87c309461d3c15687d5a76e3ee22eac2e328750a0632582811f760bb47bc8319062a0ec4c8786b70d0e0ddc7e042818baa3cbc32585110e9e01c404486511fa614b417886e924564fd4347876b1f8618e49c380f51f7a027c10d82811f6918e617280751f6607ac1a095c71f6e10040c283d510a621543f1997701ad17560448fb732ae651c7e485252706654c7dd82f10ca23f4a1dbd60f0901076e9fb8fd1004a23ac7df8fb7020e10dc7e4809b085e3f147e5907f0a1e076c7e685f9094e14f4443826790fe3aca0edcfb7020e652cb23924f1f7102260ed8f2f011212642ea8fc701e203741db41db81123f2c2ea8fc701e212b425499311f9902267e5874f03b6144c7e780892b723cba044cfcb03b6143c7e485d51f8e02247e6825d896e48e2044c0891f763f2c0ed85131f9e07ec7e181f91f660d047db81f529ca1d3c2fc8187256e4e320edcfcb0e9e076c12e8fb7105e3cbc1338fc303ee07cc0fd8fb329ca3f3c2f886390faa3f342af923702d61fa445285c30b311f5641794e28c733d5c7e5874f0baa3f1c0448fbb03b603740c38fcd096e1f54c788fb914b63efa133cfcb0e9e09744178f2f1eae3edc2ea8fc701123eec03781db01e2037417280d71006099c7d981f91f9e17c495b820f332e18e295bc0dd01de100420183191f7d18e60fc86391f9d099e0448fbb00de3f2c3a78f5703b60b9443a88110baa3f1c1a08267002a666496690d7830e3f327abcfcb0e9e17547e380891f7603c404d8097019a3f247da843703e207cc0fa8fb31f863f3c0b8855f091e12dc7e6482f9f6e3f2c3a780891f7620bc04b8003001e3ed40f881f31f663f0c0c28f57288d20be7db8fcb0e9e09740448fbb03b61f3c1728fc303ee07cccbf8fb31f6a539404287bf037664623a7c1091f6d097632585d51f8e097479799390baa3f1c078849484bb192c2ea8fc703b603c412e874f092252d42178fc91f8a026ccc2425d81123eec172825d1f8665fc95b882e8e9f192c2ea8fc701e21d3c86b8fc522bf50bc7e850d7808a54923a7c5d51f8e076c2578fc5008a1f4c04d92d28bab3f2c0448fbb03b614443a78fb303ee07c40fc8fc31f6a3f3c7db82e5012e04248af8f2f0946175486b855d1f9a3f4425d8fc5330b01143e950d781123eec3a78fb303ee3f0c1728fcb1f6e04248af8f2f094614447a586511fa61d3c7d981f703f203c4077864b0dda3f4499e868a8bab02247dd874f1f6607dc7e182e503b607c47da80971f963edc08481f91f9e01bc8af8f2f0946144406b88a710ea4b742f880f101de435c2ea515fa2be6612a07c49b281d457e7e585110e9e3ecc0f88fb5012e076c0448fbb00de3edc08481f71f860b9406b88a710ea4b740fc8fcf01e203bc24c999d1f9a15748af90d7890a435c3b5864b0dda3f4a3a7cfcb0a2202247dd81db0e9e3f347db8109333615a47e781fb03ea3f0c7da94e505ca0d0404b92cd030a538ea718f2eb33b13047e8599b9f963edc288810911d23cbc3a78fcd29c70374add8fd08e9f3edc2b08fcb0942144408485f9030e1d3c3f4888d114a14f42e085988e9f061c0448fbb02de1d3ca71598581ba023a95bd2b7010965fe0fb8fb7030a3ecac98d46f1f895496c9880891f7601bc0ed92c7012e3ed40f881f32a49656611a8298ab7302247dd81db03f207ec7d98f611f8554969be8fc2a9c70d047e1535985324b6e1c1819e9ec33d847db52d3b0323f22923c1071f6d1d3e0ed81f703e607ec7d994e50e9e3f3a922c10326b120be0fb81f31f6e4b6c7d94089811203bccbf8fc0811320bc7d980dd1f6e3f44cac95b9067a491c7e98fb301ba03bc0448fc725a6192c138802300724914045408981de0224a06c66704e1491e923940ca5ef6644797524781ba008c919882f9f6e3ecc7978101030a491c7e9940d044a08b47dc8fbd008601fc3dc87c10fc220cc97b882f1f854bde0ed81f3330a53940b552479e5e0614caf92470086538c7dc5247830a491c08081db25ee01fc0079524a5ef4bdc03581db0202491c96292c71f6a0ba40f98fc2b33303c406e9997896e0ede1db808aab73037407795b8b32b1fa443d8484b2b3061c04784c11f994b4e06e922f1f8a0cf47db8fcb0a3e108c084849b25a6120c7e1887703e607ec92194e527be3f3a922cfb7098248bccac8fcd1f8a3f1c7e5816f248a5fd2a06c0ef32d209c2417c82f1fa250347df46399f9a037407799311e5e3edc919818700463ecc7e086391f760d5c13746399f9a3edc0c38fb303e23ed406e82e50c723f42cc9c55d2fee175445388768c730644797922f1f8a023c25c8fc71f96042431c52f7a5ee64c67e681911f6d4bde7db80ef030a3ecc7e092f732fe3eea97bc0f132be3f440c28fb31f821d44cc98fc70202076c03581f71f860ba40f88fb5012e21d496e92f70b4a126425d99310905664e25a85a4a5ef192c32892f71f8d65fe1ab997eb323) (ReplayFast.packedGroup 6 0x1fd4a128fc3022a4b3c97ac33d25b60ffa375c4d51fa600bc0148089003203d407b94251f8649b47dd812f1f6a031c328851f25e916e6267812f026616da26ac5b900321bb47438089025e04c409994251f861bac26a8fc90c9619a4b078fc689ab1a7435084d50e2d1bae2dc80190dd5583e01780290112006407a80f7284a3f0c9368fbb025e3ed4063851725eb4bd49e1c1dd1f6d4bd604b92cf067a4f0a86dc3ff0706436a2dcd4251f8604bc09987810b6513563bf83671d410066097813300323f1c29485230b7100667e5926d1f765bcc00c8fbd0a1a01bc0978fb5012e031c08a84d51fa614b42938fcf1f9207a421480d70fb21fd4441819d0b8a134226ac21b0a1a04bc7da80c7004208443288817204621ec0f492f51f9e10a42928fc8803350947e180191f820d4c84840198a1a49b47dd806f025e3ed404b80c70042035c3eb88750fb21fd495692dd1106583c7e984d50a463f1c7e5865100324bd628680e10906238c97a44d5825e3ed404b80c70a1a49b47dd806f01ae1fd43ec88832c1e3f4c43a92dd01c250947e18115004200d47e484d505320e0c86d8fcf0a523f1c7e5865108524dc424192f59e5e126404544d59f92143404b80c700de1f6444188750f7a1a3c854850d006e008426b84d5085210942758fc71f8a11b424c84b3095e3cbc97a8084ac1f143408a80350a5614b42938fc71f9e3f2486d84292c1d5096be187f5284a04bc7da83b9026604c401a983b2fea3ef2c1dc1e7022a65cabfad95d2b4d5f0ea1296f3025e3ed40f3926d1f7601bc04b81330262031c74380d71f9614442878fc71f9219a4c0c57bb8a263f2aa12d4252de71d3c7e554259fa65bcc0978fb5012e031c0f3926d1f7601bcbdd87d911061f5c45792ad006e5f0c7e794250ca23f1c7e8981909263f2425899451f9550963b683b924da3eec098812f018e00d404498110d1e569c7de94251e915f0ebdd8037280a3f1cc1f926d1f7619440978fb5012e031c0f3833d259d5eee28f851b32d55bce04496f30e7605eab79c64b1fa604bc7da81e7077249b47dd81330262031c01a8e870e2e186cad38fbd32be408aad3c2992b4e0a4a936d92924d9583e26b838332b555fe044817a818f0b5401a80c704de55fc7e980c71d0e0cacb0796478a960e4ab07c0c705aa56e601a8270aaff031c16a803504de0ba4abf8fc2ab4700dccc1557fb24e031a936c03504dd3cee25199431e5d19c6195812f06c603321c9c66b0ce10336ad38a690751031e16a8037004200a40178fbb05ce3f4c06680c72d160e4c374854b1d0e3eac7e843939f760b7c7de82e51f86031c1ce82e71fa6033e2a5995c818f3eec16c8fbf011200bc16a80cd32a63cbc1728fc300523edc07a8fcb05be3ef41738fd301aa031c01b80351d0e0a64936830f07ea524c19587812afe1b5c7e7813332223eccbe18fc6819b3eec7e582df1f7a0b647df82e51f860b9c7e980c705aa045401a80891d0e14b47e795a3019a0ffc1fd8299067a0cac7db8401081e1a7c2f8976306ce60ec7d940cd85ce3f4c2938fc90a563f1c214852d1f9e00a47e582df1f7a0b647df82e51f86035406780cd022a00dc010802f07065a2c1ce83931f6a436c3f987f91106135c759868f1f8a3cec7dc82150f42010c79794491fa1568e1738fd30a5a3f3c7e582df1f7a0b947e180d501a20b5408a80350ed61b7414c8383073a3ed486d87f91162174c2f88fb6aaff1dfc34f8716a5eb022497a94f2aa4b07bc84883531f85548e03580790bda15cc289874f01123a1c43a88b50f7a221490e92d329e6028c21b8523092e548c0bd865b0042152c6a2552380d617b43a780892de6157ca7dc1771f65539628a8fc920fe4b4c34884253235538e01c84973032124c7e485291f9e14347e88499096a12e42588fcd1e5e3f14a7d85ed008a49e2a23c6871fa150ee17880f5063214b4a98538d83d61ef4036874f329a3ef43dc800f116a0b947dd99692a4d47860f5806d0e9e06149a4938d0f721ef443887e102d2003c00b92e11fa65eec7e3851111c6653432591e0a71b1d3c743921d1f8a10d4040849909463f1c7e8866709254d260f5806d0e9e000c0048005008605a47dc87e90fc6548c43d864b11c63f1c3398fd325c31454174887494b301bc7de80990f7222d442ad92b1f851966044817686c317c40f18fc70a220d847e884c11f9a1b1ccc943618be2078c2e48fc70a223f442608fcd0bfe1574cc986cd14b22152117cfc51f8e108c2888071014612643a780890a4a19647e98fb7045e01cc088995327064e1c1778fbb1f7a3f0c32881e131b66532117c0a30a4a19647e98fb71f8e3f1424c80891d0e3cbc263822f0c9619447dd952305da4e0c7dc80672a4e3de41388fbd006a61542d483611f6508be211851100e21d3ca2c8483030a21ec7e08fb3045e60fc85b8fbb06a63ed41738fc3012e618232cc5251f8e3f1424c808905e2654c2638fb70112149417899531e5e14443a78e8725c2192ca2c81851f6601d49a9983f004200dc09986591a894b8602285110e9e3d349fa8fbd1f8602640f082e10fa536de43d8fc50e9e022474392e11f8e1444bfa95a328221bc47d9855d09d63f4c7e7957f02ee60fc7e0832b026636da970c6f11fa23f4c96cc66130314b4e3a78fc920fe143c29e48eb8a56))))) (q (q (q (ReplayFast.packedGroup 6 0x1f443f892f5012e0c447dd80191f6607942058fbf248e033c32580c7259d0e1e2058fbf06223eec00c8fb306820e1a205c3f51fa60c447dd80191f66079404b81db1f8e031c08a802f01120bc4b79840b32a63cbc7db8fcb030a14447e09515259a3f3c19e834132ce3f0a205c3f51fa600647d981e5012e076c7e3806d018e1434293852d0fb23f247e78fcb10f6102a067c3f51fa600647d981e5012e076c7e3806d018e3efc92386d50fb221ec06785270a5a3f247e78fcb081710a42b48f3b0901033e0ed8fc700323ecc044819707ea3f4c7df819f09ae0cf41888fbb06823f0c7e080cf1f9e15a492381e5018e025c03686d50fb222c43e887f1022a102c3b585d68817022486d40cf805e00a407a803700421e04ac890ab07fe102cb4580cf074d1b5600c8fb306223eec26b83411f860cf40cf83f51fa6065c0ed8fc7006e0084014802f0112143428e851701ea3f3c7e487812b221a841ff968b1d41135e0ed8fc72a5e3efc1c38fc3248e0fd47e980191f66079404b81db1f8e031c08a92ef0ad213569fa8fce870f067c92383f51fa600647d981e5012e076c7e3806d018e00d41c387d10fce1f3c43f8fbd07060a6434786a11f9210a426b438783b654bc7e3419f87ea3f4c1888fbb00323ecc0f280c7022a0bf417b8fc31f7a0e1c26a819e87eb0c447dd80191f6607940ed8fc7018e194428f83f50daa3efc92388af06824b4c7e146d587ea076c7e383111f7600647d981e5022a0bac1778fbd1f860e1c1a086d511f90fd6b7983f50dd764bc7df43f580323ecc1888fbb115e3f041a08fc303b63f1c28f81e5018e025c03687d10fe21bac08a8089081e4b6c1fa48af83b63f1c28f80191f660794063809706223eec32892ce8dd7076c7e3851f06223eec32880191f66079404b80c7067a5bcc9674311806a0c44375924711fe3efa375c197062222bc01a921d05e60be41768fbd1f863efc37587e6a43b0c44adc48af83b63f1c00c80350a3e3f4c17d8277065604e62a58138862300d418882f908f3649c1374311ade6192c7e18fd10cc60c440ed8fc71fa6147c00c81972f2e3ecc0f2809700da031c08a80350fb24bbc43d85690ac23f3c7e688af1f7e4c5423c8fcb06560dbc797875126e216947e484bb045d22be7e8866326b11f3e00c8fb3012e01b43e747e780323ecc04b806d070e1f3ea2d8fb68623076c7e38fd30a3e00647d981e5012e01b40638115067a49b47df9247304e1f447de87f132e5076e00c8fb325ee49047dd803700323ecc3f383411f86031c457864b03b64874797833d1f824f8c7df840f1f961d3c8118fbd29a23ed404b92a50f9e085424c8fb90622123a9f1d21d1e5e076c457864b018e00dc92393590a56123c24c94390f9d4d66c978fd2a5a70bbc17a8fbf1f7a491c8115241915e199c7e8521db27200dc0109934a1af038424745b9b2ea09ba0edc5b91e5e64e40ed8db79f96144c7e745b980323ecccc88db70192143401b85b89b6f01ec28687e7067a00647d987b925863f2c28a85131fa63f3c9698fbb068236dc7e18fc132ce044a6dbc8af0c961f9c00c8fb3005202241a08f511f8653ac7de48af806e125c00c8fb3018e045401b850d0a52148c7e78fc91f9607b404d874f115e4b442498fb321ae55fc79748af9f961d3c00c8fb300da14342948fcf03da031c2918fc9013622d43dc87e7006e059c2af84931f9a12bc25b8fc5243a3cba3f3c0191f66031c08a80370fce143429485231f9e3f247e581ed01361d3c977855f1f9a22bca128492915f1f9c2948fcf00323ecc28681ed1f961d3c08a80c70a463f2404d92ef0abe3f342468fc127c63f423f3c037091e006424c924124861efc6db8f2f0fce3eec4578fbf26b255fea799425896a3f429acd24701094b4e28a95a31fa522be01a88af05da4d623f3cdb71e5e490492187bf0fce4ab424c80c727b250947df80c9115d36de92087e9111a126425984b71f6e3f2c7e28fcd0bf24b4c6db8fbf115e23acc9b54258932031c9e1d3c301054f66bf393c3800e097a920c0191f66490497bc1df1f6d490600c8fb3022a05a497b90d7896e435c7db48af80323ecc03680c7006e490417682ef05d63eec7e18fbd03d6026445796f310e91f963f28f48a48300647d980c7022a00dc014802f01123a1c07a995301ee3cbc7db818503be05a49669243012e000c3df8fb5010204d409b849924823f429acd95f1fa619cc138526d85da00d4cc448af90224f647a446eb867a09ca26ac7f31022086c1a0825e803300643758fd305f63eec26a82f71f7a4a8419e957e89ab00643758fd3025e3ed417e8fc305ee3ef41c384d5022a1b5636a880e8dd70064c978fbf05d60bb47de8fbb0dd6203c457864b1ea122be375880f003264bc7df82ed1f760bac7de821b115e08447e348af803203cc01b84968dd704bc7da8019325e3efc1778fc305d63ef41c384d5022a1b563f8819e8b73021424c848e89ab04bc9e18fb480333edc26a8fd332be04bc7da81dd0b7213547e9802f0052022400c80f501ee49b47dd806f012e031c08a803501ae1f5c3fa88af284a408c36a8fbd0d1e4d622dcc6eb1f8e16e4b07d60f1f9150960978fb503ba1bac7e385b91f921daca12960f8c966062a12d26d1f7601bc0978fb5012e031c01780290112006407a80f701ae) (ReplayFast.packedGroup 6 0x7bc37287d70d1e4e02398cfcb0a2212643a7829b1fa208bc79780110112189c1238fb90c7a0ab47e28fbd08460264c9e8fc3230a4b740cf84808dab1a4c7dd830d1f960a6c3258fd1045e3cbc34586890c4e1b547e3865109460a047e982471f720ab4c9e933d24561b942939400848f0854021992d048e202c3e046d59fa2192c344868b011252d436a85290e6214ac7e947319f9e1af48548731327a3f0c3b686eb8d7e320236ac07901ea00cc24846939f96192c7e895271f7a022436a8fd30d263f1c1178f2f0f460a047e746d585da55ec0738f7900ee5064a1d83190762643c35986e48d270bb41ac8fca84c7098c32cc0432569175e43d87c3325908c611882708acf65947db456380b248ca117c22f1fa1121e175998a88170b7443a422f88163f4c1178fc708f312e467d8025011908be1178fbf30963f2c3a78fb7018e3ecc0ef806d0a220edc7e684c108f260e4bd08fc50936265c43a92dd256e0fd223ccfb7018e3ecc7e5874f045e3efcc2583b71f9a130454a8fcb0e9e031c7d98fb7045e3efcc2583b71f9a130424d97a11f890ede28881df030e12842b083b70026641a205c22f0dd50ede0c384a1076d0d8625c866729aa1252117cfb732ae0d841178fd286c33f2c7db808911d6102c7e399471f9108bec7894491f8a3f2c7db84b91f8e0d84ca38fcf045e3f22205c52705e2654a1dbc1df0ac20eda1fac51109364f3a1c3cfc71f760fd47dc838732650fd616c80710e9e1434070801101121bc47e985270a5a3f247e7809b08523cec3ea87d7116a21d495687b925ba3f4424099630aba0cf47e693c328823cba1c3c2d90a4e3f242968fcf1e76026c3a7850d32823cbc02187d50fa50d967e985271f9214b47e78f3b0852026c10980710e9e1434008808904b208941168fb91f7a0b5c14e83650fae21d44f9882125ba535c24084830d26658c2b385630ad2223c7d9838532d90d9689281ed03de65ba1accfd129c650321a6c34d0a523efc24b8039205e64ca1a6cf791f6e3f2c188cfc1067a0d5c1a88359069a3ecc8f08fc285e70b64923801101121ef4408808527b253cc19e817c84ef0b64923806b0c9650e445a85151fa219847e942659f6607ac9be41db8c2a191a0cfc56929f500660f0801882e30bec331957a819f10bc7cf40c780221962017c2ed08f10066201820e8023076c7e380cf1f6a004428e851704ee3f3a008cfcb1f6e00440178fd3070e5bcc13281db1f8e00647d980c7022a00840ef88e925a2175c797402f83b63f1c0178fbb0ca25bcc13280191f66031c97b819e802309940178fbb00223f3c0678fb500323ecc06381150b5a3f2404d96f302e23f4c17e8fc303d64de20b8d6f3019e3ed40088fcf0b5a3f24132802f1f76076c7e380191f66031c328817127123f0c34882f51f790996b7980191f664bdc1b2802f1f76099419e83111f86076c7e380111f9e0bcc0178fbb019e3ed400c8fb300da031c01a9023254a3ef410a839d299e53447dc9503053610044168fbe85e7192c328997084cb0c447e180111f9e09941798fd3070e14b43c0995507e90c460ed8fc700323ecc2b08fcd005e3eec03680c7068209941798fd3070e21d43de881107ea11f47e88f3527860c447dc43f5818e00bc9678fba8623493c79742f3805e3eec0ed8fc7018e19441b292ce84cb00447e780cf1f6a0c440178fbb00323ecc03680c710ea20441328fd305ee4a847de426583b63f1c063865104c900be0088fcf005e0bcc7de82fb1fa6026406382ed1f7e491c00c8fb300da0be47e181eb0fb2220c0678fb503b63f1c2d689011f9100be0678fb5026e00dc0108029005e00d4743826f04e2351432e8fd086cb00447e780cf1f6a0c4604d82778b5a3f22008c03500223eec18882f9331200447dd831105f200647d981ed03b63f1c2b480cf1f6a04dc09a80c7022a00d474393df0fd221ecb7992ef0132026c0098fbd1f92121c1ce864b278209dc35183650e2d0c467e181db1f8e045400c8fb306224f7c3f4887b0fc600447dd81ed0ad201b406396f325de6534aca431180223eec19e80350b71004600c8fb300220d041888fc28023076c7e383f51fa6194400c8fb303da15a406381152de60044977431186223efc0ed8fc707ea3f4c328840b0b92022419e8fc1081e0ff4398837e8817076c7e380191f66045417582ef1f7a3f0c1a087e527bd0fd61888fbf05e20e1c1fa8fb6870f033c7da80350132026c7de83871f910fd61888fbf2de600647d981ed03b63f1c2b480c7022a4b44977818530720d0479792371f850c4600c8fb303da076c7e38569018e0454010924706223cbc7db840b1fa60fd496885d7830e3f34cce808c87eb00d404c809b1f7a3f241fa84d78d426172205d24700323ecc0f681db1f8e15a40638651033d0fd60678fb503b63f1c00c8fb3022a0e0c1ce8fc306824f7c42b94608623491c00c8fb303da076c7e38569019e3ed40638035033e19447e983110132026c7de8fc905ee0e1e35081b105310c4600c8fb3018e07b40ed8fc70ad20454cc892d0833f51dcc0b8486819f076c7e380191f6601b4063809703ca0c447dd840b1f7e033c923864b033e3f3c2b4851d0fb221ecc0a8486833f076c7e3952f07ea3f4c1c38fc30f02102c7df819f0112491c00c8fb303ca025c03680c7022a)) (q (ReplayFast.packedGroup 6 0x8b40b8d50d1c5e533a065c0c71f6608bc7979991018e3ecc03380f7045e3cbc065840102e21efc4018fb703be2ac42df820e82e3019c07b822f1e5e01fc0cf800302e1032e04480c71f66032c97b8170833f031c97b8fb282e305c47df80c71f66019c07b80e1045e3cbc03588b510ea4b1c6c187b91022001c0428261093211f432584951f8d032e0638fb300ce03dc1178f2f0132025c0658fbd1f6a276440a41718112031c7d9806701ee08bc7978fb703be20547e0833d081e05c404c8097324505c60638fb300ce3edc0ef8fcb01ee03841178f2f00d622d496387b9008a02140b88fc509463f34a378fc68113031c7d9806701ee08bc7978fc303d63edc0c280892c063eea044c19f045e3cbc04480431f72084611285b88113067c0638fb31f8607ac1178f2f00d6019c07b8211002202242b392c68423067c0638fb31f8608447dd8341130d0846cc6819f833e3eec7e5822f00ce0844089425f844a537a108c22f04223cba0cfc0c71f663f0c0f5806701ee08bc7b08f2e82e312b4cb0406782e23f2c0cf8fc700f2019c0638fb303d607940f68fc31f6a3f3c04f9415326505c67e5825f033e3f1c03381711f760b641178f2f248e09dc7e2804509521f4ca1c809b2c1d09de12f819f1f8e019c0b88fbb05b208bc797924700d610bc13b887501363f24140864b28720b0624c92388503067c7e3809b1f92148c8af4277833e3f1c13b848f1f96067c7e380670a5664ca13bc22f1e5e019c0b88fbb1f961ef41328fc5033e3f1c24c84af05e5099602284a93259097e7e597bb1f9e019c0b88fbb05b2491c1178f2f018e097c1328fc3033e3f1c03c85150a1e3f4c7e480a32829097e6db819f1f8e40b47e28fcb045e3cbc02280d3033e3f1c03381711f76143c254992d1f921ee413b9818833f3f2c23a806702e23eec16c822f1e5e491c0449921070e128c2888fd31e96192c0cf8fbd01420bdc07a80751f660a04488806b116a21d43e993e10f722044003808502ce097a140c1eb05823f0a0cfc1711f7608bc797806705b2144492384a31e96192cc908fd308ea0e1c008819f1f860bf414082c11f6650ac04f8fb503d24d4c7e742c183da1352140c1711f76086c04c8511045e3cbc251806705b2491c0358011011222d443a93e10f722044042825f02ce53ea0cfc1711f76086c04c8511045e3cbc03382d9248e01ac0088089325621d4408863904bd05c6033817105f64d620b8cfcb1fa2019c0b88663326505c60cf8fc700ce0bfc044993f04e20d94abd40679f7e3f440b88fcb00ce3eec176819f8cce0d62033cfcb0e9e3efc0b8807900ce02247e08281270e067c28685290a4614ac7dc8fcf1f923f4c10a809b2b420b9c956831125490a067e08fcb0e9e3efc0b8807900ce3f441178f2f00d602247de809905be3d4440892ad05820a0407a850d0a521f5c7e78311aa4a56247d942819f7a028c4dd82811f910b067de80990e9e08bc797806b05e20bbc7e98fc310aa4b82140c65b0cc21ab47e986911381067e2438fbe82e3067c7e3806701123f2c1408fc902e23ef4050938727063eec29780751f6608bc79792f7221e0b9416041719f8e019c1178f2f1f960a047e4937110f24ab434981711f760b7c7a48311221e0cf48488fb282e33f1c033822f1e5e3f2c1408fc926e221cc43f819f1fa202240b889011fa51a4e1408fc91f8e3f2c349931b1f751a4e033822f1e5e4dc443992e504360b7c88793971fa621542ea82ef26ad0a067e38fcb0a2208bc797874f033e01ac008808901464e0c7dd82810a5e3ef418c939705de3f4c7e18855329a204447e8639867a0d04c9d452f8112571c9c34281833e022405193831f763f1c288874f00ce08bc797806b05023f4c17880f5005601d47d983111f7a1a849b582990ed60f7431c8fc2862314441178f2f0e9e01ac7e0840f1f8621541a0994d10223d22140c2e705010b06c9e8fc2850308bc797874f2f0908461888fb6833f019c7e3822f1e5e3a1c7e5819f28324e5c2938fc926e221ec3e1998100863ee41608280833f14347e3822f1e5e019c7e5874f09461e74a3380f31d0e3f4c1088fbb033e3f242928fcf0f463ef4ac98319050310547e0419f8a1a3f1c033822f1e5e3f2c251874f28ce1e747e982111f763f44267882f0a5d019e7e5806727da3f4403393971fa61a4c7dd86511f8e192c0cf94b51f9208bc7978fbd05024a5c7e242818d22146c02284a920fe22043138688833f12643498fbb1fa2019c9cb8fd305ce12d42588fcb1f8a067c0448079270e3ef47e6864b30323f2ca7285f91f6d067e29485231f9e3f2404d828080cf1a4c7dd864b1fa208bc797806728320c547e980f305aa0bbc17586511f8e50bc7e28045033e1a2c34494b5214e50047e5822f1e5e12a46ff419f9fa208bc7978499096a3f2c7e6874f0a2a29647ab8fb680cf1a4c7dd864b1fa202241868fcb0daa067c7e3807900ce3ef404c82df05023f3c29498e901e90a062588fc5096a3f3424c822f1e5e1f54a9140679fa212c403c822f00220224156938700ce1224a71923c833f1b5424c86931f763f2c3a7829b0c963f441178f2f00220224328851105023f4c7e78731288e1f3c7de8f4d055a3f247dc804301061ee4438819f2fe51f3e7e7874f045e3cbc035809905be086cc9e8fc3267a) (q (ReplayFast.packedGroup 6 0x7a40ce4d4d806a3532892c3b32a51448628b95eea1d313b4cbe48798e0a21e286dc7970c01429e288940ea1231e049b6507f81f2611a823c03f30c540c6293936aa047060cbfc501b8aba5fda019c1b72fe1009e01980269c071cfc7014ffb8d5e506a7fac0732f6d059624d81649cab0ebc72a4fd386565d8a7e8c7332a2135360108d4c804f007c0134e038e3e380a57ecaf915f93e8e91c85069f3b018491d4f9b81f663727acc1f329d5103620684110ed136c617b86a128fd1cc63868f58894b1cc46d884a5094212747ce47318e623e6c25584a71f453e6e8ed84ad1f351cc639891dc9f9f57ac8d648798e161c4c43c4fcd85f209d27e5c1cd0a0d3f261dd8fb69f8b3f14b6b4fc7908a0d127e2c6b92b151f5e0b387d69f87189c3434fc1844e61727dfc7332b0656fcb0682fb1f293ef605981129f771a0caaa4fb984d608da7dbc3252a713ed630386289f671e5c3024fa5a9ee1d0a7cfc13b2dd53df636383f89ec3126c7b04f798d7252227b0c6090ca91cc639891e69e9f19fcaa94e6b845618d4a354e678d821b1c7334e699cd21afc7354f4b901e1f1cc3393ac9e7f13843af86ab0d521c443bc85b087cf3cfc07a85e307cd3cfe2f086dd2b812c7e7168591163d3cee360959b2ad937a635586a505ee1bb257ccaf9161316045844af995f216142c88de895f32bdc2bc8af89e6b026497d4f2f80c611ba750c6c72846600c32b4e87851e08da727c7190f2a55da715c3af03565982118c36f06e20be41184e23a1e6428c0c28f769c031ac4ac541db8d5e076a6dbc32511c9360e02584531a4360cc0554cfb848222e49448b8fb15218aa590c6070df6551c3534b1786b22bfe388980c95bb4a2ca4a48dd87824c2246bc5ad0a0d0e2e1c5876316422b7417e81fb0f022bfc58b83b303b204a429685ad2826056498e80232a52533a1c5c2fd03f61e0457f8b1d16422b7417e81fb0f022bfc58b83b3032e0ee429686bd0b920f5c2d583690f2e4fd439d944f0e2e0c741a5841f05fe0e2a3bac8dd0ee90e2e37a88d911ae212c903877507163072590cb17076651340ec4b1d83560ffa58bc2fd03f61e0457f81ab07f523a628888e8960b077c1054aff83aa6144af84add8f0207ec17e852d282a53ac04f9851282d2b6e0c693e6959b06349ed4acb83165e42563c14502922e3a558c3211ef90d3630a83590d6a076cab3822700ba0adc1a64a598cc659aa4cbd06d20a6406c7a79031204a411a4c3c987132e31224ecc0632bd211ba4e0c0a5053e3fca21dc43b091d26ee01a803929b2525c2374997aa3e261c2248c3a930f3ce4a8f4901959a24040a3814b158d240658781451a3523fe3cb9576913f1b04b7340c98b32227c45088711002120406980c9041523f639b878691d712acbf792f31ead22be0c693e725664f6a447c1d500b6074a441c06100ba075a440c27b2d311fae34b90e907111bbe9cf86ef0741064e0a281930fd6404243cc43b0925215e33e86bd0f6d21562ee8d4a905f1ac4afb482d8e06485240ac03905220a5c17b89689017188c1ac47f980ae02323f3c6b305160eb416847e58c261a04b5847d9876a074a3ebc74703261fb447c47a9adb61bd22cac14702922da22c5c7a90b1616442ca8e22833f067c7fd8fed053a3fd22c5c7a91c9e1ea42c58e2a8fab42fc82e81811f191e8e3d18b21162615d458e47cf9c023cfa3d1c7a3162e2c2a3d1c58926511e7657f8b010b122c123a7c79707661062398cdb109523e9236ac3b3075606ca349c7350d2342dc1b7425f80ee097a32dc2df20450626aed81888c734ba419a45b98d7e1bca2b3c6b70c8d14be35e97e8870f0ebc1c344d58d5e0a3caae941a890f09ecc34440b8d66622c16586bd2ab10e1ea4c972d2f1234821b4c1fb0bc90d96359828b0d550d66270941e869b030406f926505250c4635c975485e71c4c385836c85cf1afc3079766855f144c0f788b4855b055c8144281820e102a13bcacb15b60f141e48adc845f0ecc20d422d80aa50c2108c51301fe13c40ce87f90fea220c3e584d1001202aa0cfc19f22ca0a84893419f85460a7c89040d5821250b2065c05f212d031e37286ed0a4e1aaa044c10f05625412033c4db005f1ac4a2e401180220cf40cf8fbb018e3ecc0448067005e4a6c7dc94e106d100be11780ca802308bc0338113033e3eec04480c71f66019c06a8fc300223ef4a708fb9044a00ba008c0d51f86067c7dd80c71f6608bc7978fb7030a019c07b8011045a05c47da92c5007a010c7dc82ad049903560338fcb033e3eec0638fb3045e3cbc7db81850112035406880f705d24d247e9807f0f724e34afe419f9f82031c7d9822f1e5e3edc0c2806701ee067c7dc804301120b947e182d91f7e103c16f8fbd00220c4c1578379067a4b147da81d92a19067e04482e51f860b647df840f05be6542044c22f0112032e08980668113067c04480d3018e3ecc03380f7045e3cbccaf8fcb1f6e3f4c28980cb030a3f3c7dd8fc132ce580c7e1419f8112034c0638fb300ce03dc1178f2f067a067c7dd8fb7030a20520cfcfcb019754bc7e3822f1e5e144c28a8fcf1fa619cc1a64089818e3ecc1178f2f3322031c7d992f70112032c7dd819f018e3ecc03380f7045e3cbc03592c7000a010c9668fb9067a08420cfc0670022026404b8fbd1f6a) (ReplayFast.packedGroup 6 0x40ce30c82250c85237e27888dea01b07643b3850aa017599c5f547ad9e664ecc3d6451b8a2a148428d91f09fd30a747f44fe388de11ac35a960c9fc310bc25990d69fb347948f5849b23ed378e2e08de29ed704e43fc486789f2012c24d842307ea219c22a4f55a6f20fd26b2c09501363f82630c51f09092b6e3918d64916f143c278853d263e02b23f4c30716551e8e62885c118bd19ae211866a8ce3162c3d1466d8d8e1baa335c0710a3e4b7a327c71704df152c2a4803a837b015c1298613306104e602b923301be546c09c8225037a198c3359830837b09bc1b081bc84df608c02b923301be546c112867104a506f602b923301be546c09c82250cda60c20c1c6b90a1504e625f813882df15e42c48c6082db2f641838c2e827304e40b690df279646ea0b6c057044a094c0b782fb1f2a089402b807308ba18fc0b680a1248e4e020b6c22502de40bc32593a10306126425991f5027205b4288826f013e02743f4901d21ba42e4856908d1fb265e40858047053e06f432788728fd30894817864b29ce4f2c8b488b721fa46248bf810905c21fa245bc10b05ae46dc3f4c09d0126027c288807132f221cc96e887f10ea4484278900903ce3f8a137c63f02de0bec7ca822500ae01cc923845d05f64e020b7c057044a09bc8b5816e84df4e840c18499096604e40b6826f22f21bc48e0426f9ed6192c112826f05aa4a7428880712796426486e90cd01366364cbc4183844a015c0c188b7304e09bc079825308621fa245bc431044a015c8b5952704e203cc12987e988c25fa427441838862015c0398225212e028cc8e82fb1f2a5d749be416da1b24f2c8d84139b04647d425e84b30932015cc8e822500e60cf40b6908523ee47a40c185613162094c3f4845d0c7e118443d97f323e6028c84b924702724df479e97e9212a09c20b6c22500ae05b40b7d81f04e105b60b784bd0932192c45b851102da1fa443d84850ac244520b6c33d02de47d425e9033222a045c0c1856102d922de0b784b3222505be8fa84bd0966126402b991d00e6077c80688b7067a3d54a93864b22d619ac0b788ed0fd21f8c43d880120fa47ac56d81b50382402c15b87aca0fb192c0508511230e477424284310ac235142d491fa82df421c83e851102de1584cca4f55a7423d5425984bd201a22dcc10951b0e760cf48fa8057274618fc8b69232a30f14448c7516d85360434167876107621d4c1c0900528c6418a8b5c73b0966015c79e93cf0cea4be435c861d08e122de1129827253609bc94e82d505f6461c45b86f123f922de08481df00da17e41db916b239e47bc04c84030a2a4af445b500d83be47d425e84b3044a42148fb91e902fe045c2b0900d304e4a6c137916d231a0b5417d8099020e4b4428f91f8a01b126425991e9097a47dc2b091f5210a61943f4887b2fe647cc02b833d274248cc40980df201a546ca31873b05364d64ad98a68a3eb608c8fa812d0656089402b923301be4f84a8d51f580ae4f7c919518f890a65e42b091f4a30f463c8c353df80ae089403980d927bd4f866f58252a31f46341db918ea7bf557412953cfa79e4e8e02b93a2a79f3cf42599550a7970d5cc11538b8c2a4ade95b8de8a6bb4d749c58646a7871d0c47888c91f4a0a7434b539f8e4253e29cdc3650a4e5212872c05d04a5423e10d82df04fd422e84581dd03ca423a845d0e521154e36359862305121a9a9c4d8e51f0d4e0e0419047008200429bdc3ad05164dea9c0c077007609c4137854b1bd54df6b23902e8ce31a0479e41b18a4e5f5a09cc0a3304e549c39d975d2b664f0433881b102714de6a349444a073028481c5373812e4dca7adc4b909290e6e0f9839b31f52b262518f5a95772b2455d8b8aa6db13b434a528ba5161d02904d2052412572a9b5d57328f65a626b1d35306e92e96039805531012b66b778bf495a758b42e185c117492b465688d6315b215e45694d638af616446b14ad195a235542c28d5ea6b345b4806829f23194d5e1fb968b296d4d46bae9798a693039c27285b50b6e505438886ac80ff0104080818b00fd39a604c82d710e9399e7338e68a6530a2cbf4531b8a0e22742815315876a2d12984c7390bb63d1a97dc4e1005d4bde21d867ca5eb0a243118236a5df3d8c230868a871b09e41c652e98e4a410a970c6fd2b994b6e36b945ca5a71a04b064b1187822c42963c46103b52c462038b11261d2aa61d683b126624b1a544ca8915522ecc0a28d1ea59f551442e52b78db651725b7ccfd1716052c6cf4b1380ca4f2a564d39b15774adc5cc83c916e929ee9a88a7b15752a1e5438b6f028e051468e4a8796262a1c0a58ac8a59b33c49818ce0a58f524c16452c58776611295bc3c107762dfa5b4c5bb16d14ad68198f7321314ace3898230a4ff465c8b786f123391dd63608774972763242e185bb172549b60ff96d8a48f1c4c19596baa48340bc1ba4a7ba4822e140a48a7aa483052c0a28adea47b191c2588642a477415c87f817f217548de17282e1227948ae0db976ca43b1c3c384871532b124ee098893aa3cf1c4c3878715046a4f04c2e8676a3c30f2493f4d658e4a1c7c6b24f9b83ba3e6a7e2ce011f892b2e0ee8aca91d7011447551dd8a3a663a1dbc109076d05be0c3816ea3b71374c6651ad813261ba8b2c0fb306902160818084a2bf)))) (q (q (ReplayFast.packedGroup 6 0x193a137c01d04dd3e7600e8f9ca57b00749a452a9803a4d4294ec01d26ad491e00e92469eb300747ac43e7803a0f9a26ac01d09a926ee00e89ba81970074065529b803a5ff292fc01d318d48c600e98a4a43b0074c624d45803a35128fdc01d291947e600e98fca3eb0074c214dfb803a37ea8f9c01d2f69395600e8e54a12f007484b43db803a0f6a8f8c01d2eb947ae00e968aa3cb0074b4851a5803a525a8cec01d2ab9465600e9386a31f0074a755189803a53f28c3c01d282903d600e80f48077007401d420384060af28b7c0bf03a9436e2ed949aa15b4b5c4604df78bb6602c6fb85b4a12748e433e483983fe051441c4d0b986a5e8c685508999f623627b2d089203937f6a2185b49bf330d42e08c329bdf1ae49254de7880a09e417f955e9a1b30d4685c5bb187127262d290da9387169407449bd8bb65ee214cc29930ba0bd43c249b78c365e7a4d9c3b3300d26a613c86a693471ae4b0b499d8d624b6a4cac6b9017e0b424c4c7b12f7e1bd24c2c6fd071125fe09892a892f70eb4856494f851659741b246a38d460e9a493c7152e59248e48e839d3019247635884e106b21aa430d93f4922b526cc3a87110fa524466fc85791be11f5e29685e48fab2364b5947d389c20d64c2685b48f131a2c32147839bde379c6fe469d803a09bcc00803a8d2f176c388870b0b621a741fe466f8a5e1c5a0a9c32f02a514be00e866e892f34342bc8d0a88270c1c5e443fd8bb653721e5c2bd05675b3cb59416384f214ba0a1c7892d09040e36b957481d71384358949b0b6a488c2a581b281d3176cbd640db8d661da203ec01d20a25264143826e80f31cdc47e878307721af41c486ff0d2d01d61a8982680e71cec24b402b84d65c82014d76102ed007648e89a3135200ac03a8073005200742bd81591ec900ae01580e9132901de307951280d3108c229402d8b0a1f5a015d44d123a575c015807d00ee01d4207806907fa00b4384934a80d303ac06d802b062a570c381871d0e1e01f4209840f0f2e270c20a953f05661acc4d983a1137a25fc48a8988805b01f407580db1bca5f4420a402b92fe270c4ca807900e600b400e802b02c6050c03484c71346249c12984710786040a034c163132a270c0a1807d00d21c6c35b92492b8501a60b18995138626140a189b3122201f41d8829b00ee01d4343873b212626243e998910e2601a44e48791083501a603b80790cfa1af403e840100d24c3c9069681284e23dc1e583cd0f625ffc37947d38e76424c4c4807d00f201dc1dc83e313921c7c90689151245050e00e802b130a09344bd81430ae6268c2e0899d0fa661f44d947d38d6a1184ad7864703b626dc38589bd21264dac13d8988828701e403984c530fa26cc23081431345058e4e1894f0e4a1d0c47881632512007401589a31366094cb1a897b0786050a0b1c99513861c943a188f125120cf424c807900ee01d40398029003a24444d18927123a05641be81490faa416c8099059209a3d0c81f95dd0a22058c028810b05b21f4a4a7c7250e8623c4944894ea2271e5c1d9841ea17b05242b2509380fa01dc03a832707ae0dd2824c1452085406613d96f89ebb059c18f9018943b1afcb59456b875e15aa4fec31d07725f6a4c7d2c30f725f9a4a3c11f0339250e2888480927322e4ab6407d80fa270c4ca97112b8524ce27794b280fb01f4494c73f0701243e390890e924f11840a149238c3626f248ac321208653fc2ac89a2921f1afc7d2456d863e4ba21e1c3b5017e1ae41694341876a1adcae941438b822672081c5c3128d03b63c796ca80fb03b4499807d01da248a03ec0ed132a01f44c789152582050c0a6814b0276126403b80750bce24a42b9894312721c8c824854111f6218c1e185c90ada040c1a097c921450d0604087bf1006243c03c8075124e034c28e820b217a0d0420341038202040c99f492781021efc3de8803230a101c476c1e3041515b603c807500e63d742b48f8a878715cc82488fb10c623bc44c8723121e179c03b80730ada15bc1e18407080a077c083820b10021ff43de87e3010223b47bb95ed2c9610b4a8c43c3921e179c03b807500e601a41dc81eb06820dac7bb8927078643cc8a481010a224afa494c5e70932250c4948938868301dc03a83b906820dac493492980ea01cc3918579209243047c788fb10c624a40ef81012f9a082a494c07700ea01cc99f840705fe0ee49d7491581da01f4014801d122a24a449c81590af2417a494c07d01da250a48ac573005200744a185c31272056448a97e520e224a2497c5c124f11d6e2d291a48e6316943e743fd928e170c4d1407d80ee01d403e87312f8e596450e923101d224bc076d44d2bad01f64ca807d246203a62cf95c280fb27244c2898f00fa1a0c07580e907fa03b437680db063212641e2807900ee01cc8b7919d232a3e1c8a083030612424a03ec75b01d603a492f83fd00fa444c4fe475b8eb6570a8b6c7251f4945ae30496a8a22b1504b0d511380ee01d4c4250fd905e1c44a4d50df8886156a86ec1492501436638a826f21af0a3c1d350b980c65af2856c6b3051652841d287090e260c9c0fd876926d252125b5d453025e534c0f88b6a9f5b1c5c1cf984e843b08747d697cb23d1426639087251805425617a921c843b0874c798fa8a11b1afc83ed36d0de5) (q (ReplayFast.packedGroup 6 0x340caea8aec8b7348144778725063e438223fc05128fa182c392831f202208f4b25980f084e04742a387a484fb61f464e425badee182cb2d81958472110c306402d82ce481447788411f9223e43f688f70f62230c392860f0da611fc50e939f0d7e243c2dc8657061201bc12d89f304fa07f440e802d032a1ef4020992c88ff183c368847f0ca91b4e30786d32fb904f6478928911de58cc09e9010aa4b05e4bb8817aaa47070c15e547788fa46c27b0c6bf1ec216e26dcd8eb1b7101f6aa5807ca8230ec4ba451e78e12479a4ddc03113752ae624c8ab8a34b0424a0842e182120b82474c10111d142567b891a48057187c015494f875a253a6a6c0371a990fce3c783f29ee3185ca3b4d65812e359249dc39921290d7e1af893a8247048c7b8469386ee1a4a92fc09d24bd22ae0f488aa82cb03fc0b24fbf8cfe3efa26ac0a109a9270617f89c09377008c4dd53d985b24f62a8fc107329d03560f180d4842307a41084b278d6662f2587cb0f164d5046288941085c3078cc38422185c208823edc18f0fb5546e357975e8e7b1acc39e521db1aa48726fdd68f1bf501de3968076827b0134420831f301e04f2306c9952e525142222c4450c1a18a2a8ac53524052b8635a864295bf2b7c2bc859115c12b7e56f85851b25544e38692c0a9bf2b6c39f8b1515a24c34a6f8ae8aa234c3c9a888f6a1c3182ca7f854f0f55398e0c090e0922324442c0858d1c593976b768e628a8b38fc2dd8e5c8a8715142a1550d91f6218c47b87b1060e553cb594d679ab216ec6b355038ae618143385189860e4cba7dbc3c129e12df62e18b7c87e30f247db43ef87e20fbc8c44b899712170c6cd520f993a170c5a54db79bca04a4c28479f8e2e56ac90746118a8236dc478413d827a150e42081672a720d2410a82e504c2203c3cf86110a861eaaa7ec3c929712a0658685c3150153ee3609208a9f334a42dd8d1aa9ef170454b948d17c953ce3af8761059553ae0d594b686370afc18d4e51ad8e2f32718c287046d2b565e682bd184515f656a85890afa35525dbce310b76170c5db4e319c6216fc5d64e459c8a2d942e08b629c8b170c2e28d0e9c6f38dc5d785c1174538de2e185c51c15381e9c898489adf1c943908d6e9bab38dc2c48e509b8f06bc6e385b50e2a5e226e3c1af0b6d355e6ea85bb1b8d2e865d08e0695ab2b542c88d56965339142c88b289c0f381c5d554e79b820eec6c84d699ad216ec6ae54e59bba16ec6e74db9875e47acb844b8d9b72170c2e08b8c96f72dec6ab85bf16f12e862e185c11741538e030803a96ef2ddc6a785c516f12dde2e185c116ed5346a6898ff18a9538638f8770a9bf0f14a5c54dd8e36535635a9460a9a3170c2dd8b3ca99f4d843b84b7b8b862deaa63c26f035a16daa5ac5c11891525e13d9276a91b1c9418f81490b22550aa42d011294e05fcb0945978b2e1634586547b876a54faa3bc45f319d505ea939416a8eb47cc1d8841aa8d704cc1b74e359c6a2faaa34c05d00c20762a33c6132b7e10bcb3e4b6996d22d942df8d168d3309ecc47957d0d31518e1938e2aa8c31e5c910545d84de16c2a2dca990b8629d2a27ca990b822a5aa26c5c3167550b622f91f10c9e184c39d942ca88f04b4ba254438b823112867d0cf1886171459c50cf8b86170459b42318e161c4c388871b0462049c0bb80ef03ee433aa0bc27105da0b2a635cc6b0b7631620b7c16f282d5106135864e827304e4322543ba48e193aa1ccc510b8a2d1aa18cc5f285f170c5a3542da06659f2623d6bf188d433e30c827105e540be138902f219d36566c9857d1b2950ae2598f6b2b7d38de71b857d1c594f8659a85c318690dc638983708bbf1c4c2ef51a78ff25e8432443718e160dc22efd6d10c850dc61b885df06dd389617698528bbf40ccbb943f38e720fcc2ef87869637525447d886311e2212c1e08add234e4cba58cd3e116323892587cb1b1c4e16145874b1b8b2215e458d5425ac1236b2703c5c51c0d32c66588a9ea837624c62a541981ba5aba09cc139098d505e629857d18a90fa61f483eb01e950561b6837107d250aaa09c42f2cf5503e2f281f50b6d503685f81851f194fb61938f850d22033258fc2cb21ca0b3a58acb1f0af2161458a4b698b862da29f1d5310a5a3dea9f0c5850af22c329efd307298e4cba9e7d0bd2dfe30529e5c5d92f714ebe9c08c68a75342dc1ba53a387da15aa9c3c26b0b2548c62969230a70316ec62b47b787c203d22e5c5cb0afa1eda9becc570b862cfa9bcc3ad2f794db618895f500ca6422522c6c129fe25b4379972500a229129b5c17f2d0d4da627386a4a6b30ed48b750bd8b2242f29abc27b113d49a63cb822e8cb7052c821434587920c9438f9209240a51d447888ef11f649a40f1884b1082218c2909869068a4cbc083865aa6a31b044c4534b860e5c72849c6d90db603d2215c04308550a5e849945c846b08d414b5349b0be1e1299fc2ff127d46d60d191f2a343512c20c5001a36a400427884ed1ff940068d084f9200146d680191b509ea468a98fc37d22254be680892f78276530a974c27b0d7e5a64ae796b29ebb1cbc7ae499d89c2267296fd3a52dea2fc24cac3b513294b5e9d482caa5a342dc0e952c18e221c5497b41438bb6050a86cc239297d007600e90d8a073007481c464f803a) (ReplayFast.packedGroup 6 0x40248e984f923912056310881509bd36ae6d58ddd077635b28f1c0df01c21bb27e3c72b0ee23f1c4844fd9aa2e392271ecfd91c7a478c25091de9c7b129c24e91e88883139c2204489886e12246f44e0db1760b2a224ce0d089238f2888c03722214c2ec7b8e17ae6a0f041e28d3685ef1ac4a0f82f70d491126224844d1c2d3836225844d1c194c26b97830715d14be60c390baa56b126c8e447578f261d5a881c49f220549ae33186a6917722ec37f862a818f0a44063511189ce632a26fc4df283d434eb5a85b2a10f3e44884818521853ebe3468faea03b4e2485d4faf8b4e49aa731d0871cc63eba7b9d2b50316061480e4f67a5f22a9257dd1111f42061486942318c2608c257acf731ecd14de57a853715f54be655194f1154d2c0685b836a8a7314e429a8b00a54b48e4a8390a8a4d737cc8de5263b04e2964bf44df7a4c63dda584cb091bed498e8a284a32291031e06386a6a45748e433090a885ef0bdc14850998d4e1aa4051852e8c2318445eb860f17a918465ec8bcf178a2f0c5e690990c221d02902c5c31799439e88c8fef054244f2824d17322e2127c7c046658cca10ea7e7c041007e0042708c101041d37de552858318c9364e7e78d932bfe3e326f1cbfd02ce314a6e4c67f2aa9334613d8cd09b27579c24d8f889b0b107c20c94c105de50f268ac5790b1a378a42cc8590e8533265a985c519810fce0d583af2e5a223c13743ed87e61ce41f685db07fa37f429384e91bee00dc0d94cc596e2170c68f43ed87da4c2264fc8b9119255b4b609724984f0c9c8ed91f097a30f0c4ca82eb32b11d163918744974f5e0c9159280961707840b04ad59ac2170c5bf4ad1b0fa2d2a561c6b926a12afe64e85bb193d2a7656d8742950733142e08cce94ff2d640a58cce8da31b442e08a7e9503028404e90e694ff16ec70842d1814202741684a7dab023dda4fec23925d5065630594ff032a25b232dc31f0cb51606a3e972528f20b8cb514497892e16342c08d1491f336142c08d92906f5b8c5e847dfab02512416947a5adc2349a3ceccf50b7633da2c8c3bb258a06dc9c7454d8d8255322a3c6b52c16498a162c3c929e100b6162930d00590b16016873f15a21c943a188f1251200b4162855520225d02162ca99058a00b42a685910b0a3324392874311f6218c47892890a8e5d022a6c02d0b22308a2a3d011031a0af2162c79d005a20dcba087250e8623c4944831f25d6404411c854713da1adcaa1873f14fa29fc969854d058a2a0a2a3c7250e8623c4944901125d601344778841063e603c464860b28fa53fc11e87df0b862394c5c85c5084e1e9400d854710de160422948378f3a00b42c285910e4a34545d3831f20911e760169741005a20dc392874311e24a2480881b5063e58cc4778841301e1f7c4fe871b0f3a0ed435b88f893fb155458647df809a1d0c47888c90c1651f4a7f823d11ca047421387df27b51e763ce8abf0b122b0a3cec7250e8623c4944873f20224be43ce85550b7a2c2a47cd3bd240e537a41bc02d0b221614629402d805a30140168aa3005a2fc4392874111e24a24aea802d18b504f635a845f2ed500b60168a8f027a00b45fc874711f6218c47b87b117860c1cb5982bd143a5c6c20286bd040e300c60383b901da2ffa09ec13d005a1b165fe86558b862cba09ec13d0d6e1c6c1da802d06924ef45ee874711e24a245fe8c0711f20524a788bf713fa0cda1a4cbff0b762ff209ec02d0e8e23c445c8c012ada110cafa9738805b04f401687250e8223c4aa28a8c847716fc5e8413d805a1c943a088f1251254e42a1402d805a04f411d83490ca91b0e26084b509763e048b9883722e11956b6b949686931adc1da94fb0e361c943a088f125122a9c9de8a9d0b7a2a5c97c8a8c84772a4c09eca810caa04f401687250e8223ec43188ef108223dc3d888f110964a2411d94fb17ce2fd4a97878f2cf253da11dc31f2c66575493589a515aa2f340fe930b2d6608ec50e83490d8a1b0c9524a818caa53ec09e802d0e361c943a088f125120ed435b93bd18be57545fa46558e4a1d0447892892a5104f609e85b997d616ec5f3425b984e16ec611413d8e4a1d04478884b251204f412d92f9188d04f6392874111e24a2432a8c22805b00b42dc813d150116e601687250e8223c494492050a872cb42e18be6805b00b454f802d027b1c943a088f1251204f223fcd4d2e1d04f662b95d517d900b62a187250e8223c442592891b9200b409e825a805b1c943a088f1119251f445c956d12da23bc42092892e7a261c2dc847f093200b2846c2d12c220b4a841d5812ae207626e4ca9f151a16e454c425badae420a09ec7250e8223c4464928925f2096c5f6402d805a04f22a1c7250e8223c445c8dc911ee1ec446488ef152626446148be10c1625b4ab6825b048630848468542aa8b4a24a9c8a752a875f5454c5539aa66575459c5083a92e54bcaea8bcd2106303aa97cbc121062f7aa4bca91292e2a2aa94cc23152657545f04f478e1a3d1a55ecabf0b822af2679ccf50b8233ca902c5b9153254cc59c4ac7958e2a4a7e4cb610b8634026e4cc292ca625b2576ccff0b8234022a1c60b10821c9418f964b301e150c61248f982924c823f6c6c12e3653c4b4186d3ae0a1bca368ce0b0b7a38ca35fccb31b9222046bf46558b76))) (q (ReplayFast.packedGroup 6 0x548488e86049a23433c82581130e7e076c7b185e71a22126425d84bf09620e0418991af225a45dc8dc8f8f0a22010c93c85c11ca110ce1da86150d5e076405c94b108d642a46f484330a5a16c2688d3892f5241c2661c68b070246f22d3c3810b4d33066618d8d1a222c6c6de4b29ae9a0f0413c954c8f3f1504be24537ad1a0c1699882ca84af3f642c68dfe822703a46608305219e0ecc08986132ab21a043f2873b30ee5b5c29b8257052a1b46492845d0e3647c43cf919c8a6f117439d861307661c6c49291f10f3e4674a9783e184d60dd211bcbf129e22fd2089c113219e1adc3688c468227433c66080e916520f5c1f1811305fe104429b41139652311c66080e907ae095c1f083df219e0c1438d896722265ee41a8834b06aa35342ec823701ea02c40438112965333040748b291bc22ca48678cc101d2311c17f87972dfe14de8fb8537261947de70183b30e8223c447b88c90f621bd4aae8fd90b824e1485e95469653433c9348c46921f220464045a78e224aca29bd6c5121e2ca2252cded2d8a2442182c73f15fa0c1438d95e301d2330486783050a6e3dec178873f23ee0c5408781110e7e169c7bd8d4d1bca57a4ba2967b094947de3c892128da31c6ca304305998214dc17f92630da25c6c1824fb9ab564d72731ce372e3650e26f0c79107c61ce47bd82f130bd2e762db98130b65272639d94d908d610cc21794db2782617433e4537a19e1cfc07485371392311a252c4a51bc127261d9911324d20d2c6f592112da616ac4e443ed87da2e7214ac3291f7108d639d8a69052a487c11a80f3258138f69e098772f1e5a341794537a4c649dc1d9873f0b4e1a2c8fb85371cc6551443c8e3d1bc1398e92d97452f424b447314a3194624d4c1b5437186e2190a93bcb9d24c71cfc3cb92138b4a1812660ccc1188d407e92d974503b13306357871b28c2433a42ac4bb0c09176e232845d1ca903a6b9c8c470e3603a435b85db249200b22edc0e9219e1adc38d83b5277a49246f8904b0c2a076cc5f87250e8623bc90383b519825d6ca678f450d7a172435297430d3a032c90940e98bb6433c42a802d2ae615cc01680e90f2e0ecc392874311e24a24425955d2aaa155480848558bb615cc07490cf0e361abca3098bf03b621542ed873f24c24b4c57e47df97c22f045ef918917e9176e2ed86b70e36433c1da93bd0e4a1d040da873f2a8600b4931873d1ec6076c825827924ee0c7c1fb85e70e7e0dec66087df2eb644a47c3901f085643fa93bcbe124ee2f7a2edd7a30e4a1d042ed90cf005a0ecc3cb957311e255744259289202204ec0e981972f024c0cabe9554aabb2fc4aae97772af3170468949c3897603a22edcf6303b655ec3c785db2af21cfc4e1557b8d5e433c38d87250e8223c4c5f81db10aa212cbc0957b0f4555f62e08c50aaf73fe40b1986899f333f467c907319e155e625d85fc90ab51841d781ab27124ef485c91e5003a215494e5573876611faaaed7771a3d196e392865a999333245a8c5c316a1556634096a0aa2b138441783651bd214b40788dfc964f2c9c02f87e6a4c70a6c7b181db0c4e126425d84bf06f6498c84cd12d229646e41238f8e9c37138441791e3263509a6a93826925ad37c6144873c9b9702cc05c90932131330647d886311e2212c6038c1d2c5630c265eccbd198215346674dc19b9e334c70795151be1312e5e58c4b1b963082666ccc71b82386c50e8e1e994f35f465393852d651afe3a388ef240e23dc3d888f11192333435f54bd98be308c62c8af3297955565fe8c5f179a303c2438c5aaa9f549cb5b554db00a5fa2aa3caa315162a844408a90aa8b1a2c32255438f2e1da2a9cc5c5170954be01490b726a603c427485b489933eac33484c8846f47ec11b864eaa5347ec32754f7a54653daa8bc0a1013a036407298d0a9f71b5cbf454f78ece204c28554df897e142a973c81327420b3a950d2a125ce423aa60c5a32c3d0a5e30d829696a32d4c2e08b50a6d3117c2a346dfa52a03d236ec6df0dba03d2977c32531190c6e02e831a8f4304fc3d046e38f220f943714fe78e4a0c947f352c58d0248aa8ebc7370dae0ff28c8c4e1301a16d43888779105d43c638886a4a1434bbc0ed4f75a1e242840c28f74a2c30c1c5e2511788ce191a3c1c0230181112622487828883110401d50e38d561a9436f95008a73178c6a545378a7214da812c04333013ec688b91611f62438c8c8902523ad2c0658083a2888309bc2205099a132028429793690075498639f8b1515be2ba4b978b0f14121b1c9304f69ad863da286dc52d1bd13d1e22192649b971b1cb5946bf8d7e372a666cfd92d6632a46668a0919a53686962944924012c5e13c8b169b2b36542bc85891b411f4e25d92648d2f176c34b90db0fa63d1aa4bc5bb1b4536ae6c085bb1afd2ade6d59901156d22ae08f88aaa89309e40cb8b16a4c34984b59543d8b921af487e51cb90aa03d28e2c61b29d2427c33b510b874207cc1d34f73a0de43340bf910a9ea7112c57d4af59ee62bd47a951c39f32442c0c5906e9a7f34fc1e483c51af934fe69a83c11a7d440eb109103238a12848e15103893a129c8e55101aa9609bc2d94f6d9eda440c880538983564d462a484e70b6d4ad6079961899a3391c6688d9c9fb33f643609578a3d3473c95a91d29bbb) (q (ReplayFast.packedGroup 6 0x4c3c47888b90c4e1b9c4b68bf130fa2d625a8c10b245900be35e802e929f13841b2894f0e2224525a6d4d1219e1ac45a692490e0a1e5c1d8921719152d368678b510c3632445a685c318962e7467a987d19512d368678b83173a2d32648c6b111fe1c1c645c82f29361af4bab4b4d969a59b45af4b9da61e23c44258ff930d21af413c94e896a34c3c47890cf10964a245ce8b510b86312c645901130fa06fc9818ca89917346c9648cf498973394c3e920e973b1ac43b588ff0e0a386a5a8cb830c4e2e74c3e8b50973b2db49648b5e97072d2cb368b5c96a32d2c5a486e725d5188e1968622965323c447d92891096218c5d34581899e160258cd483250e24fa587c61b1a89080e5b68c91040634a257bc2792e9907b6975831f1bea529cb8e83c5216a497436581ed2a124e3a573c10726d52b26c3e8cda955f09040538fec93872abc58c987d2e81188e3118e869247008449146218d5e270a14ac61f0529137e31084de824701b40914a8381b251d253dc4bf2855248e07194c68d3b552c34e4915924624524e4c5111591270e079938a933f038495e499b836a29ea194c329248d24be087925e91f338941ba48e78e7e0ecc3c8837d083d09a63c89722822709a408948c7863e0c845fb48ab8af24452089c1130f451b4e2e18c5e88ff301c5a3865b18bd044e623879702260ec414d840108fe22ac2e086d291575ddc62d447fae7a11fc867871f022622ac6218c0d217a2a5a455d53d0e0e1acc89285c111561acc98788f110960ec493482cb077209e49f88c0e91570c34368c9672796472a23fc113219e1b441d8847e8da3259ca9e87090e0a1b42369d30f11de481c47b87b10e3e31344cf899b29725b14b8386c10da51d16982986c8db71c946b046d18d66449449f87e72736497c2ed46bfaf1217922edc28b129e634c9bc85272369169e360907c8a6f1a3478244a5aaf2347a199c5211155044e0638333022510ce66385c119a50cce19983ed2cda5cf21f6cbcb0b822f32199cc490b82315a179d87d1a3d063e64685c11915044e5ed8c7730fa2fd2074c88f23d5031e17980c70c26063c2b386b725a6044c074871b06660fb41da90ce87db536439d908d00be27242358e0d059610bc0598319272e09b433e43eb91f215e46c34333818e184c0c785670d6e4b4c92d974529b2044ca8b90cf076a0ccc0d281d286670ed46e581d8860b362c2e18b8285e7031c309818f0ace1adc96980e90e761c6c19383ad286e5ecc02f87e705a60bfc17993a307d90bce39d8327286e129402f81d91cc5063e0c78269af46311a0c7c0c7031e4b4c3f286812ab2044c39f80e906260e048bc93090e7e0e043b386810e76184c8de84af0b2609ac36890ce831f044c063873f031e10cc3a388f70f6203a438d8613070209a418282f30a6d09a6219873b064e61fc134826b28c5063e06381130e7e1abc0ed92d32f620c4cbd08381066632fc6da8911060e1c7ca7a8f81209a12b40c7855515ed0cce08980c70d5e4b4c0ed873f0e8e23c40748f630e361cecbd88381219e23ec43183eb0a6e212c18994d90b4a48ac896905f136e1f7cbc083330db62ca4148916717b514de61185c12e3e17045738cff217a35f21f5c73b064e0ebca1b876900be44721b8c0e125fa4b02182d57d1b810bce179971b1f6e4582179cbf115062c6c9018d8f0a6a3622134c74711ee2e34a1c8e630f620c1c5a88cbc84af425ca2e40c7988e5e8c0634231864e4ea41d140c7818e044c39f823104ae4c3456f8ae9162a1b04b9f4257a19e095c1da8925018e03a4193874484af031c11881130e7e4c34574972f2d562c52118c0c7219e044c074871b0e7e08c41b886b7076a095c2b387130e16186413483810b4e0bcc6a481730a6d095e8678371076a08c4089873f04ae031c0748465124a0facc3b91fb30ee1c2c35b871b0702169c1348e3d05e605cc18243eb8d6e0a6c24c8627097612fc1c0912d1f1e46e4123914b04d309a4a0b43718226031c11886bf0b821d1c47b87b118963332118c0c7219e044c074873f004e231c1b88567070208c44974371a19e031c07483270226009c12b88c7075e270c01a85db034e49341f5873f03aa1f6405982b1266a119435b833d070248cca0b83710976239a4e1c6b7064e11948ce91fb04d238c2463c3271a9a38ac011815920e122de07f88b684af044c0638e030e8623bc9038257118e37b46da8911297234541e088f884af433c12b8113018e03a419380270e89231e089873f0b4a330a3a2c3b50356231c9268567050e2e7485c826e84af044c701874311de481c47b87b1018e095c4e186bf0b8233346538cc114121b1c6dd8dbf0e8a36ca4e1c0c70e7e433c4e180e884af36d412b96b3197d270e19381ab1c56231ca6c9544925f0ebc3ec81d9034e02e48fd44339bda36d448896ab197d031e39f8f63018e1a2c0ed89c31ec5031e39f90cf0226031c21992610e7a09e45748adf162a56d4ba04433818e1cfc86781132096380c5748b15161e2abc18386c71f49031e39f90cf03b63d8c0898627018e0a6c6f88433093212ec25f8381205e4262219d25b2e8a10ca063c113219e3d8c0ed873f0c2a3444701874711de481c35785e7018e126425d84bf09620e048d7912d23723e3ca5e8511008624ba063d4d924b61694063974501be) (ReplayFast.packedGroup 6 0xbd417e94e88cb7044c11c865b0f4e4e9456047a78e8e23c4944811304721e9c45c8b8e8f4f38d432dc02f0c4e0504089873f0cb51b7601c953a8d2f38a41ed465b87660df4bc682bf2225194e9408f9f2fa516460d59499111e007226fcac91a590f9e1f38e54884f0b1cbc643efa69e29740e9429983ea180a101c22705310506127811282474a64a1e8902805f433c0a0802d005e048c10183ef084e1c943a1987d25d608e40a188f111721ac434b84e124ca4b6c22196050b7e335a213c7250e8661f497588f1047222e40a186b109c2499496d84432c0a2d5a1f7c123005e050401683ef219d0ff6392874311de2104478884b0ada0eecbe092011fce4e3c3d7908f02fe041c40f880316090fbe392874311e2212c34b8b931b422e1a101c1230e4a05043a1802f219e00b410188f111721ac434b84e125b6499422196050b7e34a2101c3ef02461c940a0874311f6218c01790cf005a2d84358869709c2253c96d82031e8e0cfa1f7c141024600bc01690cf07de1c943a188f110961a5c2df8cf71b42340a1f7c1230e4a050401690cf16c22d7c0f6c74311e2212c6d041438d620eb414587e7017a02dc26f809d23d637ec88583ef0dba136c3544123805e0504867802d0d2e2dea017c141005a433c0178123028661f40f692eb047208ec32d41eda19e0504016802f0246050c39281410e8661f447d886311e24a2401690cf25d615b411c823b03da5f540e1955b196508ee1d6828b127e1f9c26f809d017a47ac6fd92b5125d07b6c3e87250e8623ec43188ef1082481c4c48b4e82871c943a188fb10c623bc903814303da342411d894f192908ee3a188f70f6223c445c86b12d661af4270882f1156140a0f6c7250e8623bc90385c307fa34020a1cb6116e25c74ae59073060e1af45b697e11691048e0178141005a433c11d987d0246253c6514123a19e0504017823b30fa048c0a1802d261e23c447d928910c6483c0f693a5038608e499f840883db0cdc19d831d04722c620a1c02d129e3262091c14130fa00b48678b7516962dfc4ab828b261e4e9426f88fb0472218c213402f828200b48678143053600bc32987250ada1d0c47888fb1096218c0f681230b222dbc0ccc1c32ab5048e392874311e24a24bea88ef108215b4975823d048635fc6e7884b208a4a24a99831f0e4a1a3c1e48b9d30d24c0cb4d83470c0e423c0cc88e5024620720f6c1410e4a1d0c47d886311de210490388f11096433c0168abb0f4e36845c5895903d91e9e392874311de481c5cc8b81105a2e5a329c02f02860a6c32988f11539194e54e92890ca623ec43187a712aa2ca4bd58d6092ab170c69b48ab88863ed23d3c84b2512194c0a0802d0d1e2aec5b98b7f12aa101c2028f4507f24fc498381070606078c365823d1e69194e0a08d471a662dd4991814b1a8100be0a0802d219e4a4c3a188f111de212c90386530f4e13846d08cfd1bea00bc67c47a7805a342467892cd173a065c57f465382824a4c3a188ef240e00b48678ce119de337c1e095f3287a0fe20a1c141005a433c0a1874311e223bc47d92891096481c42088630ca661f457287a70ada22ac20381c313132d6c4a681eda0e607b2455ccbb194a32dc416c61b17391e9e6518b4b19322e9c64b46538282050c3a188fb10c623c401690cf0ca6212c7e48da1190e4d2c67e465399c233bc66f91891909109e3f38b19017a47aa1fed5cb287a42d21f3c28f1bf5050e38f8725169a4a4a0a0d4d10282050c1f38ac318bd0f9e0a0814307fa0f9c561865315a90ff60a08ac307fa050c68f43fd958605042e1814316e108ee5688b5c82830f9c0a0823b07fa109c2df865318a9109e3298b3887fb05045bd423b96d20506867823b0d720f9c275882d11560ff453f8b550ca60c7caf0823d04861c943cb83b10c1615b43a194ff028223c447b88ef1192239446187b1108251f4213980f24ce1e9c95689891ec21af4ad08a130f092d565618c5f07ce22ac1fe865314ff170c5fe43fda19e08ec41683b10d720f9c5618b2f0e4a2d1c3a188f713121af41fe46538e4a194c2ac94fe915722ac56889bd0e4a0f9c3058ac314fe347a568c5c319c922ae1f3860b115508ee1f38b5916ce2b44c3e823a95a32b4418f96df16aa16ec5a94b6796d22d664de8b5891575a5c5af8b5d16ca2d9c19288aa96b30f9c5618b5930fa334c2e18b5a96b3182c68f929319de29fe67e8325115634921f3ca7f16b20f9c23fcc5b0b862d0a1f3ccbd08fe433c35c84e107ce4b6c221833f176d32f6867869708ff2b0c23f4b5997e22d645b443e78f220ec435c84e1278e559ca9687030e0a02dc355828507cd2d668678ac316b1329e0cb8279071d29fe53f987d0c4e4e9490286e694ff2da456190cf0c4e329cc3e865b13861a5c6028a7f043d196e6518cd30cb62d6a653cac3219e2fc45acc69719892d36c3e8ca295874c3c5a68b59076223dc56190ce969b2d3465385c318b5329e5a68b4296b32d645a6930f11ee1ec447888c9117210046538383197a182c4b686c12d8a5b94379810b307932f665e8b4d17ad32f65a68c4a994f4c3c47792070e3e170c6258ccf192253f49074c91a61e23c445c896d0c1623dc3d888c9190e1b04b6296e5047a5bec3794c4ba61e23c445c966d17e2182c4b68b838e3e1b049e14b59969a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ee53d955099671d448be818d21f532b633f987696e309a401643fd87fa1384a288b7096431ac4a8a8e1a95ef5284389836492ab1bfc57b8b2091bb243446e48e5875e138447298751b8e1c444aa4cab9ad616ec6af4621a8021884a8044db88c21854ad786b509b637a2654c6b52a1506963cb948e81d706940754ca58cc2541a567c50f09da241228ec7e110e215a428e8acf11a1328e0228081312a040487a4c9f82f205ec01080dd246511069b097648877110421d4c99979e0c1c6124c97a11a50a41654c9581e64dd258ccb191851324624a849301c2615a3abc7350ead32367ff8f31093e3ff2643d05b1e86127c82c4c6fa16e074262acf4b25c5312e8a2851d2299240654486c712012eee391961c94e302847a08a70976f19fc3aa4b9d860e2f4a220c5290c050bd617a844097332a2c1838a92972f0a1c14a4b938d6e076c8464b8faa4e5dcc1d046198d6e186412486468e4f1c9c7504b818e322e025c3d46b0e2d2e063c6922496ff1384a8d477599061dd463f4b7b8e6a1e4c3aa4503b0324a5c2814b738d5e51822f4d67f0bd2565a5b8c6b50c2a076c27090e28d33525447888c910965a4c36085c90d312db630a882e90f321e494b86408d230c9c34883a296d3186c84f926a96b72eec5ad8d2e8f4f1e9c5ed4b6788be119c8f84b5b829638fa5acc3ad2ce12d5e221956696ab391c2dd8e60969b31bc2dd8c5c96971b5c4db4b49888657d258ccc23089a307a57fc627201616ec41b824117cd2b9635e92fa95ab2fc41208bd6889f2a5c2278a989427284c5454ad1a66a4b42312c0290c4a05da349c32707ae1a4c5cf4ac98ebe1d9c20f48158bc654c2231ce650b76392a05dc4630176559a237c815076602ec2379566956b0f0455a4ac3889a343a55fcd2b0b76347255dcdcd0b76376a55bc5d90c052ad6aa496b2955b0c9ca414a9d8d62526c53fc4e1125d297673285bd1c41284e1208a8c93875e1c63849bdadd234b24c4c6c117e1255e35c90ce922b0a244734183817a118c0c1488b8d82327a3e9d79b318603d2264c3d71f0911be2378f2f2de110ae944884b0ca509de134802d005e245413b862713850b3605f83b5298613240ea427d81f6502213bc02f04d200b448a82770e7e09a41bf831304fa179c01686b1005e189c8de868d0c0a1d84166881329bd0b36127912d220e06d47c7965308565d3c16690c084ef1cfc2d2873f04d20dfc13e85e7005e00b40da8627049e1f4c3b094f70c0660fc13b9109225e3e4421590c284ef53dc1d7837f0bce1ac40da86870976475c28583f7039e09da3e9c627049e126439f826906fe0c4c13e802d0d6200bc27587d30bce06d48bc8f05221246ec89781070ed217ec44547d384d21f4c0164277a05209dc87f9129217610ac7c3488ba37e144c0f1853d110e222c3e388030a760b8410590050806204c8cd82cd210d255635885070d4a507c05a9038834f069c1d3492fa1b61a9213ec269005a00bc13e89158fae243e05f8903876a5e323ebc0bf076a1ac44ca83c329860754142828902520c6428395850a150bce1fe87d684fb05bc134802d0d62138413e92db05e509f6134873f0e8e23c44258627049e0dec016802f0d0e44bc80582f30b760ff413e890319190bce134802f005a1f5c17981231c2e16ec55b47d7875e239438887d6920723ec43188f70f623404b808d1687fb1ac41d789031c0a239213ed87d04d232d4016868f005e06d4313827d0b76640c1fe8caa84fb09a40168ca91b4209f2481c1ab2321239eba1869c8f4f31f44878c1c8f0f19f425a86768dc31784bd244db8d62136c281465ba5761062244c48f0a525ee217ac48b091109a6017865b07660bd43c882690d7237bca9695370e12137c1f286b907661e449379227017e61443c3882f0f02526a26fc79107ba5c34b4292310f09080eaaf820307850f961d986b9017e530cc28812909bd09a601782f504d2239a198c5e10dc255d2134c2f504d200bc32d83b306620f9405a9295252218460ec84c982525d121f2c3e506290cc6134840f05ea0f743c887a7005e196c1d9873f0c4e1d8c358944b016a4a5408881d902523ebc0ac97450046141419885ad0b5e1cfc31385a3138618442649574859b0b34a924611920600bcb6b873f0c21240ec3e85b884d300bc1d9873f04d20bd23c3d53711ae1e1a2edc5db26f522ae9b7831089bf5e340ac802321190bd6017865b09be0bd22bec4bb2be9137ea6180bf30a204a4ba295f485eb0bd43d3802f2dae100426f857d05e6312c64882c5157d15f639f8d95155a15f456083252dbd137e01796d717e235e4c3e8ab5199e42f465642f389be16ec1798cd285eb0bd432d802f11561c4447248ab85ea1e9c32d802f07661f5a17ac9190cb61ac401788ab05e920b627086b1016a141a17ac9190cb600bc1d9873f06fa0bd46c2841706b2022441648e589c25cb23ebc4e1105e61d46e387d685eb196c358802f05ea22ae455926e85eb0bd42708359260a16d2455c02f0cb61c44c0681a9105a02ec29741a589c206942da482da23a614409497452acd207e09396d28f4f26f4017865b0f4e2076bdc80bf30a21ae446b47a7805e1e5c1d9873f0f4e5b5c1ff47a7805e1e5c32d83b30e7e1ac49e392230f4e245438497da8f4f1e5c1d983ff86fa361217ac1fb07fe) (ReplayFast.packedGroup 6 0x633c233967d19963f8a23bc6f709de1a521f0cae1018d05962518164872b2e7461443938e2a1c341f0420790c620fc4288ba68403092c90e41bd8496092401d417d86f21cd41c041659f9e0202094c70b0e2623e4bc9408799d216ec6724069954a2a449458a8c8023204c0be820100d206f4094839308ee1304add808d01ba0084008817f010e05dc7ea4087837a204c0be820100d204a41c984770982023401095bb01ba05dc043413f85b24b8a043c17d00d206f409483931026080423b95bb01ba0384260808d00420094008817f02ca00f409f8087040e27fc86390c9072a0d8627c83b682cb13041b0817709221d344ff864b02c900460de881302fa08040348129072611dc260808d007a009401095bb01c2037409f82ff010e004481b906720d60a8c27c9445076e41a41b084910c9616540bb874c876f126c1db4477867a32dc36a835708ee0b64971880f10221f1c41884c3200e06340084393825206f4100817d00ae493c9198cb701ba0d6c1c987070e2200a21c9c129037a493c02b9233040205f465b835b069e03740bb803528be1c5c31a8f6e825306f409f806905fe08040be8087102655c402a93672626130425c80d9072633047b583811cd64d8c4898159006a00dc094947128be2e941d8873908361e5c8694393837a55c4260806904020cf4409839305b24b8c40788110f8e20c426193632451130e08382a3275a07fc1854393837a12e42608499027e01a4100817d010e204c26183930cf219ec27c86488cf7455c8e88357030e432233cd1c722a6061c1ab90c48c93012429d87cd076e22348d291c687270e4c91444c3a2aa47341ab8187218d0ede3e4886b25ba108c1fa84550c963f0a0ded1d30986204c09f808702fa01a46ee82ff0ae606f433d83b702262f9411c86f10e8e4a644788c5125121e44983841b075630321dbc81329ee19e420d41bd85fe204c62794f70cf24d3209fd2a32f4212fc65d97a1097e474c09f97a1097e01a4100833d102606f416c913918aa40220dec17d2f4212fc951864922b504fe02c923301b25e8425984bf254601a4100817d1ed6511c8ad82d9239e3c248ea83b7219a0d3c1ad8127086a3e72034c13f00d201649198111037901a609f868324a204449d0808f246601a48e8818d20d501a63a5817d040232dc1ab84770daa0854037803d102632ec25c8069002241a42bf906c80d30634803809509f201a43e4847a8e97471c0c690668d0704fc0dec1bd22fa06349b1904e827f1a0c260813f274245fa09fc683098204fc89c4683b1e255c4047808d209e0374010817f02ee42ca09fc4c123a612dc2608499254605f41008813021204fa33dc17d010e0e0209fd1c9239e45fc8048ddd00a2108c928809520de3dcc0e0847b06ae360c3e2915b027e546233cc75f0a150e4e1ab8ff0840305f4043837c837b45f40c390b282fb05f41c9923b0402023c04680dd2869021e04381bd02fb05f48cc818d26c6415a0dec087037a0e4eab882018982466a0dec087037a044406e80df0e3248ec64f8177006a0cacaef813304e20e4c93f41bd810e48cc02a9057031a4664add919a82fb4be48cc4087810e05f402b8f6b0ff248cc06f80e1040206f2261d1d5031a061c8379363219908063418733254612cc4d7867a837b015c91980dd01b21fe4b8a86831ed61ccc0de875309861d843ca848b04022b446378378837b1fe43418f6b0e6612dc33c861f0379081e862817f20cd05f6043864b1026081c341875102fa55c40478cb702220d5c23b8595031a32cc8038165226d1656008904f02ca40da23bd159031a4102103c0870c96204c8049139040e45fc151816522b619242ca91cf096e11da324d1d5196a061c1ab90cc8b2b204c80492a323a63d548e4420790264024043925102223dcc837808f24660704b8a802126a6474c8ec90b70be207442ca8ba882cb08547a5989a810f05943a880872ae2023c04680dd004205dc7b9408782ca4a8c3a58751010e204c2cf8a830ece0ed41d98379192248cc06c80df040e57a4c0d936323e200d4c7c42079026074485b82071ed66412103c649040d32461d983b50ece204c02b80550c92074485b8207840e27fa637d1f106e91d36820817f21490596043881302ca4d9c637416582ca1cd404388130e9a32443a9474d810e05940708813197a4a0c3a69949197e1a146618a8395060762661c3b50c0a093c6608207a016081cb294cc1a26a44cc7f591310afe44da65fc8132ae231be6378cb6997b1cd465e8f5b0ea532f64098c918ec24474541c1d50252606a0b2c0871026059492883790f431e541174165996e534c0e8408782ca1e4c40987a10ea21d2c951859f2ae2023c0468c9101be0374011802123d209c40bb808706ea0c9cc7d8fdf1669021e04780dd011a00840bb80e12ae20de454180868f4360ac0b246d5a26e063481b416584020ddc0ab87a104020ddc0ab8751193e3dca043c05700b20094011881301be03740708111010e106c248876707561b548d382911fbe1b9c0b249ffa06e05fc84d4165a26a447c8998feb213644c488d89ff02c91e8664f8cb680d321ac8e39103239a01a421187a0997747540c6906e82fb023c046957101ba00840be8cb7996e05fc0c3906c996f40540c690ca996b47540c8818d030e3e6483798252199)) (q (ReplayFast.packedGroup 6 0xa6c26f8c6b0e421d0c47888f711de23243d892070f4e22042f48c6c906f138431090a08fd709ec1c4469da9a2080c14d82f30bea0f2415294e10d3a241c3d0884b090d0a9615285b88f67080c14d94d11c260bcc5c042a5854a2d34a68871b07661e549dd8c46854b0a949d743898d820e243f588510df62aba3d0d70b1cb10a96a6883b3054a52ec5a6446f817611ba152cb4d188e080c120829b29a20bcc35884df06420f9413d82a507724fba152d4d1054a0bfc3d046e19cbe16ec72045399b3216ec6d244df982616ec60742a58642080c12086390549118e152900f104d0f9662d85bb18d90f0ea68820305365b5c6cd85bb1b4d08ae69b85bb1a71080e1e194d1040608acb7f8c4707ca20da1e1d4d1188e0e1c41b4203988e20dca688203070f13841884203988e20dc35c822b29a20e1c6f787912a5a1c1c38487030dc214e426f91f304050e1e11594d1188e20dc166838707861514134846287870e1c11583c304d232ac3958b55132e2e041e487b3032e4c0c4288aaf921a52e24cbd4d103561ecea688c47106e08ac1d9916e878708aca688c47106e0b341c383b31cb6359c38f8cb10e8223c442583c3176e17d6a4b8d9687870ecc5d49302870f20dc62389a3045708ac623434383ae09e4b03433f83560a2c557422b84562d3419f822b106e17d4a6880bf068608e49d28ac10e8e48645ab434384b653441e182ff0be50cfe11588370bea0cfc13b94d1157632ac6378996867f08ac5a6822b106e0e1c3d98d811b8a17d4a6880bf1a062e9419f8dd9068615642a9932086875274ab6855506850cfeab3899d08860cfc6eb4ba5a9a217d435c8d03274a08e41e182ff076a53943cc95112d0248946ec86bd0e0a20ba1c3d4d1064e2e943cc9227070d2e969d194d08f671ecc60948e1847231423d9c22b106e315439c94d10bea1ecc4708ba504725904694899d15824b7a5d2c6e10a721ae41da8995078609e48ca87d7174a4a445e88bf122de110c3ae96f90b5a5a9a470c8e1274a08e44ca83c317d60bacc8987d732b11ece115883729a21ecc33888e08f6714fca688ac11a2e57d43d994c296af18c45ab92de98ab53441c68dd511c234b21c6c3b5261e0f0447888fb1096218c8b7838d080917d6a6882cd1cb617d46378da318aa349a1c6c2ff032e0e34aaf4c6f9772534262ad4d1059a32c4470d2f7264117d6a6882cd270117ce2fa85f70be64cb22facf5f0bea2382628d2f717d74a0441a92ed06420ed44ca8279071e2ea60cb916e932f2e0455f83bb132d2e066ce85bb1b5122ae1379759007508ae11588368c4b06a42a5980c85e70bccb6b422ba9a2311c5dc94d1188e2e04bbe82cd076a314436e8f6f17d6534462382cd1702314436e8ba90e32089c11582250452557c4058c95264a4cc44558fd106921cd4312837498a302fc35c83b518a12ea6a688c47170202fc35c83b517722ea4628c7d729864fcc8464ba9a9a25df416683b50dba3dbc5d48beba8d200ea5d4d4d117722ea411c8c13044e557c17f825b27d22faa5dcc3b5176f06ac8b74ba98b76303c12d85bb067a4c2ca68899717cd2e4e6b085bb1ad9245635983b505a64f3405c891491572e4c17888aa97270f0c7e0955e8d3b1cac1e48771120e212cc34944926050d36b12834d0c2a0d6414784670d392e3e0c5943296e7093c1899126964f1ad439a8719072e56bc309846728592c0668085bb1a05243e39985a48ea71ccc3a9461996722f9c0a28a98855f0abc9e442cd921e0ed48b780bf059a18640d58b92955f25ec8284997a98604ec940883525124bb442e8de727e1244e39c958f0f161d7c3b086a90b5a0752480c71b16e5214e08092be884f109c1274693ab5e621a33dc72122d658da31acf3707151326296860287a71ac498d435b955e0eac562828f064e2c9c5c798a307a61c6c30a86af0ed21e44264870d153a044c126806100ae0d6c20ac92f0b610d6eb7f83ab158a0c9c1eb8f4d16020eac3b4879111fe0f5c349841506b619c42d18fb11202265a264c3ab064e2e3c1eb867b09910f4e55783ab164e628c1eb86930d0e093c08983d31da644bc9e387910c6a1c345d443d3955e628c12781130d262c9c34383ab158a0a3c1938b8f07ae0f4c9e3879110a60dd44898ba98e162a72429d0b7173d0f4e1d58ac5051e0c9c5938b8f07ae0cf47848ee505ca0f4c429881125c50f4e1eb8f090706100419e83d303c23b0a557cb2731461a4c557871b0d0e2e9e12796651da52abe1d58ac5051e0c9c5938b8f31460f5c3498ba70cf61c2c39c8aaf11fe5bfc70d8bb8955f0f5c59383ab158a628c349875f0d5e1ac4b7f8687083602241278b4518ea2f645f98aaf189d2e9e1eb83ab064e2c025d2c0890a0d2e76af481d8964f5bfc59384e1219d2c9e59396ff0e0e0eac5ce879729a12e769e390ce964f1cec193861b2dfe2b141eb83ab0e2e1d8c3ae841b0112141c8674ae186420c945ee4ad18712213c42888c5121a1facb7386fb0ee231da4ffc73f26d2031a4d7c3b30e361e449dd48f983f6463a3eac6bd07f11d3693e92808e971ccc5db46d58c2a412c14581db06b22c9a341c6130cfe1cccb3e8f9501e60bec24795828cf70eac31a46798472044a324c27b298a4a0231ac3272a9e08c22caccfb0fa913be35b871b2495130e39d86131ee2) (q (ReplayFast.packedGroup 6 0x453428983e501be11bc43280d500d600040068f77022244fc26f914709e222dc269829b05460a7c347911928fe44f226fc06b1eee48e4243c4b9229d11be1f2914901ee03843dc88850a7a13e42789143228e51bc91c914b09663ddc01f88a487cb4524070849907ca452c25384a122864f948a2446d80da428a20ec3c3228d0f968a783e5093232941f280e122a21074a379142883b45242548f7702220ff6378913e87cb12648a48df7228a126cbd0914284f709ec3e843e3886206c4274846d227a1a3c31e94d722310f5631e93ea878706e41ddc5ad21d50e3e99a90a287133ddc87980dd05f50d26711818b26aa40fa198cf7721e60c0683f82fb9c460a960c582a485e716b48a342e79c460a9699a903e84f707740ef825ba1d608ae85b90a282eb43cc7bb8e23031605d481f4203a0665a920b7cea90ed1021e05f956280f3080ca68829b02de5b5c26f807904b6080c0b78087060e616c13d83e482df080c14d8c4729a20bcc115808702de137a115c07904b5084611c8f6282df0c1c1dd88491b41021e0438348824b13843588a9d125e1c1c2da8fcb278d021e04389c304220494a688c4704060a6c179807909be096c0b782a507ca0c1c1e0867f04f61b041158ad084235344623820305360bcc03c89c309be096c183932f10c2216c3d892072d66282435e92fb18d50496a688c4704060a6c179812509bd03ae0758f62824b5344623820305360bcc03c81b51386096c1e08307080a2174430885b104a212c46487b1240e2824635873b05ce0f9413d86c12bb259dc1c482a729961bdc092821085cf0f048e2861b0d7a0d64ae88279130908ae37e95d082df5344623820305360bcc03c81b513862d3426f825b07824c3c5888f4507f223c447d85c90bd614840f186bd1096218c4d889ad21fa4cbc636830104f657643fa974d024a0672043c16f010e1c6c62394d1169a1e347e284df0e365344623878d1f8a1ce403c820305366384115861504b60c1c1fe8b6d0c4a0d645b386bd213e0acc20283b9267a0dd42f181768457311cc70822b054b01e4101825b18d64ba41f2422b8cfe2c9a043c203045616e40438e5b0f66090485694be810f1c64a688c470f1a3f1415285f5010e080c03c8d57060e534498382e710764a243d088290f6221748ff82ab2d66101413c80a50d7a0ee448942a58e325344623878d1f8a01e41018241297e230441f93072d9236aa115c2a529f22afc3d28c4704060a6ca6887190f1a3f141158aff0f3a26744158bf0854b311c10194d1275e09041528c7b0e321e3417d8321260e2ac441d844310520734b6f86e0839b4f1cab380a5039a2c5c7eb42fba9a2311c101829b05e614e2152c203188e0a6ca6882a505e6137a152c20306425b7c67d8c47133a236442e80790406096cb808c6c82df0a940b78746854b080c152876b00f20a6ca6883310d1e5b5c17d8dab04f60e3a17dd4d104060a6c34796d70e72311c17d827b09bd0cc610182a50e721dac623829b29a20bcc19882fb071f23dc3d888f110964a2403c94d1036a36ac940948127e2079c08c819d0fee10741ea82e905b61bd2198c07904b609e404c88fb10c623dc3d888f12512311c10194d1036a0c1c2f9950d2d66480c15e84051e7e0ba4084851503c20f0c5318e3321ba4afa152c739188e080ca68822b054a2fc456087472a1a0bec13c8f3e854b5344623820305360bcc3ce822b0e7209ec15282fb860e23c447b88fb2a1a20943d888630ebe1d8415396b3080a029435e83b903aa235c3c542a595821d1a115cb0100f301e4623408784060a6c57f9381201501e603c82a5040616e4c3e93ae80f301e44e182a5010e4c3c478884b25120beca6883b30c261ad438d873b00f25df4101829b05e616e426f9281268a04ec11c864708ce2d9c327829504f25baca4040eb89c21882043c07905f60a9439f80eb0ebe021c270861b0d5609e456d822b2b5e37cc3a088f110960d24a68820305360bcc26f9869138508ae17d808725f61af4152826900f208aa043c2a504d201e41c780870457359c34e8544810f0a9403c82fb29a2080c14d82f30e7e56bc1f183310456021c2c3869917250cc6a68820305360bcc15287250e8623c442584df090e0cc21f1c38f054a01e41e18e5d1ff235a21c7c3e500f25344101829b05e61b045c984df06630a9403c89bd0e4a2a9c85e8c5e81d70a94134807905f653441d9948f1ace151434e86bd25f61b043d0407985f65344101829b05e60a944d7879101d61b8c19883e3123209a42fa8d670f421c94192827b2b4a1e4419886e31096232403c838f0bc6065c36f43e387662054a98892501ea4a5405a81a90b5a3794ba2850485f75344101829b05e60a9423789af0f2203ac297870d0e2a152c2f4826907c63deca988d6305f64d222f4c2030bea1e8413d939f0bd114be15282030a5e09a42fa8d671ade1e84192874304f623c442588c9071e065c2db84cf0d36183c2f4ce570b7638e2297c2a51ef6137c63586bd0a5d03ae3c886b109c220b4075926f24461a943559717207114be10187210e8623c4464893704061e84b218bf088df0a943d3977d29a2080c14d82f309be31ac2f487210d621384312846f0a5e0d643a1892f04f223c42da884b032e52042dc47a7a9a2080c14d82f3054a1cfc41b85e98406) (ReplayFast.packedGroup 6 0x4d4a00ec00301be036414d82a3053e446489e822900ca47ac148401380061c4c387871501be3b6c14d829f00250066759914680273eb489e40099eee00161f2935a8007004c7f79149021e44fc0688005229600247bb90f303220f949ad914900263fbc057914300be00148a580091eee43cc0c885f9021e44fc00180f71db61efc401914f003a00648a0401d81c2037406c878106d24f7484886051f561d843cb877b0b560072057c005229600247bb80131fde43cc0c891490bf2043c89f800307ca110c0578ca30f8622343788acf22a2451c21b9239280a198426640858a1e451a009d0f300123ddc01f80052296000c1f291490bf23d5c0c887bb0f7e1f0c3e38803111a3e6c875801309e20bca009c3e5229203dc055853d0a1e1072004d14900124514088913f0de2454423c914e801304347f7809521e6044489f80052296000c8a480f7001213c48a385ad21d606e40ee8013033a045408f93532145004e28880710bf21fd43f780d70ffa0c0c1064009a2921444879810d1fde00148a5800307ca03748d28889110e4b7443f87c708f640fc0098009090215841c74013821a3fbc15290f2800b000c0099145010a3fbc15c830122860014260914e800b452427c83e51a1600120aac05502a90c0695182b8800b43cc8a4851107ca03dca0c85e70a7a221c3f8887f0f8e0a94890847b000a451c81f85ad07864d54875908b03390ae60428013228a000c87982519fde3ddc8a4851107ca03dc128807f1002222415c853d1f3613c4173c2f321d50ae62fb9148854b03dc05591210839021600183e5021a043c7bb913f00fe02143dc88710006004c086807f015e450c879810f227e3ddc8a491450a2201c41f286f122a2453c25d81b122824fd432593712962451a0d8c3b90806547c20b8a1e815f43cc087913f021a3ddc8a491450a2201c41f280f701c2037c02294590102192c3dc87bd10ca1bc48a893f50dd2450434781e1329a43a489e86a1228d01fe87983491eed004e00180e11db6453c25a86652805000e8a4914d000617c48794003a29a01fc8a280031fde43cc009809500e2452428983e501ee03840f180af01aa21d43e8888504a24b9429e8f7709d613c427c8111228e450c89f8059229e12fc1f140af8026452428982a51eee044489f82db05ae450489e82b9110e21fc3e380af228e10a427884d0815f452407b80df0d4206c429d9119044e51fc26b829b073a161c05741b189d613e40d8843122850ae61f2914901ee3b6c29e84eb09e2453c15c9146854b452428983e501ee094444484fb0a79094603d83e501ba0b9a009d151002644fc0888071054a0942173c7bd06010a96009913f21e6078c0888f772292144c36486cd054a22b42e942a587ca037496e87bd23ba41fc15290a284a343cc04a914907ca037406a87b90661004e3789148800701fc8a2914d2292043c89f80030026034637891508027451c0868f77229245341f280d10026450a068c513008a13b493c4013a28e10a487981e3021e44fc0868f7700e2452428983e501ee004c89e82d71cd2443c96e864b0902478c8a7855d229612ec685401380be451c879810f227e04347bb914901be004c06882b728fe094431e951a81a33ddc8129118802710a404d80712292144c1f280e101ba037c76d87b910e2547c9b884812282192c2b491e30dd2428c3bf869f0051000e87981e3021e44fc03891490a260f9407b80030f721f0c3de8871111a39a4068853d0de244f421084eb03624542001d0f303c6043c89f80712292144c1f280f71db6000c29e86f109d6453c8a882b9227a0b5c734801325ba034215cc1b11e9a197cac34013a1e6043c89f810d1eee01c41f280f701c2004c00484230fa23d5c8a192e52296017c25d83e281a34524087913f0de2454428990f303c604347bb88e30c963d348f1913d0ed646b445385d2800743cc0868f7700e2452428983e501ee222444292dd0006043c89f810d1eee45240708edb05b60b7416b914122a244f435080d109d240ec01c84212b0e0ae426b88e30efe192c37740d1821a3ddc173914880ff4534269807f228e03447f7810f0a7244fa173c4ff0a8903468a684d300fe451c1f280d10f921ef429c913f022243cc7bb907f05ce062c81f40d1a29a134c03f9147086e03640688f77022244fc87982dd05ae454489e81b109d614ec23d9119207e394c11394e281a303441f280f721e616e481f818b03824fec83f45b980fe451c06891490a260f9407b80e11db643cc17387b90f7e1f0c4548803111a14f427c91430ba61b34c0c946f22a219a48a585af2fde161e0dc90ea85cf01ec1f280dd0b0e41fa03fd1490a260f9406e846f1112221c3de887f0f8e01fc89f810f02223fbc8798f7709e211ec173907e8b0f4cd4711407f87ca452416d914100fe3fbc7599143208e3f847bb407f87ca04347bb90f3010a01fc71193fd207d1516132914288df0f948a480f70a7a13c42768fef2286043c89f82dd08dd134e8a4914d001a3fbc086810f1eee44fc26986f10a7245448a79147019e2b3c8a144d39eee01ac87991490a260f9407b88850007000c9b984d31c45000e0358889110a1ef406a8003010114e68a486f122a24b648a7452fa8de452a006c00d21e5137e9b984d3a16e43aa237d151019e453a006c0952292)))) (q (q (ReplayFast.packedGroup 6 0x34c8a284a10a22047e00b88cd2145005e0ef8b050ac2005c3fe40d389664fe2004c009009703ec8794009836a01e42f380010096452c069822d2f5e45248a284990a220022069c1b5000a3ddc86891488097000408f90a3009604ac87580790bce0014255907f0f7e200c7cd90f28097047c85181b5000243cc0699145093a012c27a9147119a3ddc475812d8b5a4532025c04b000a0004086812b919a3dda069d0f3013e012c0da80790bce0014000812b01561f143e588651006082c06981e303c245348a085290b5a3d648c391472aae65ea095c4f92291047e0da811f0f9643548a4411f836a01e42f3800510062c14879410da0fe03e4a1040f785aa03d200bc8710fc2120400b816a81af0424002907f0f761efc3e3880329de3e6c17340af8962453a054c109000a01fe9d5888880ab3ddc00293aa800f04b4095842f1db6001a01fc7bf0f960404035809709d6001400091191376459492280cf1fde44fc8a894b1062a146c16a80d680530014c4a87c3111a2b3c91c9146800b0014879401d8d92454200cd2dd18c1001e91f8492800b00040028f77000e428c0bf9367207d00360009232800f42dc0028f770002001c81f818d001a452a009c001001b5074951914321d640fc0db9353229a003424c84b72292312c08485f10012204c7f7400d8002023a003c0051eee0004466400580f601fc0c5903f1c4600140ab81f7024e05e4ba98d4a800b01ec17d4003a6665112000c00100061c542d98005036a4524000914d0a26000c06e8135073606cc8a0839f064e07bc89e80071fde04340878f77227e43cc8d685f10806200c0ba8e10800f000c00281b5026a03740d9839f227a02641cd9141246e00048a681ef000e3ddc87981c1207e01540a94007a29200048a6851307ca00fccc34005a1e600147f7914900024534289800307ca03dc2f881e3000e45041af90a30012450c00685d1115a22c43f1880528ae082c81f8e23030e01248a5400d8002453407085690abe14bc8a2400989f25bf486a4007800245340f191490be200147f7800301ee0374003820b05c2100c89f81111c4604c40bb4007800245340f191490be2025428983e501ee1ff440288a9111a174c29e876b0eda13c48a892fd228e1a8491b800d116a01c48a24005a29200048a68513000603dc086810f1eee44fc879806b000a0d7c8a0840305b60b8426f87fc800b4524000914d21e617c408680f72146388c58288010f7a0022000c00307ca4524879815d0002450c0098f770712328c02287b90f761fbc3e3801921d6001486a97cf000e3fba002c01d1fde43cc00c90eb036e40fc001812b000a4ec200cc00122860f9400983891eee328c3dc8865229216b400c401d8002450c1f2801307123ddc65187b910ca43cc8a483c30031004e00290f3000604347f7801303720704875903f026a0552009c001228645240868fef000a000c879815d21aa1f143f7801306be0e6c851894721d5004e8a4810d1fde00048a190d50f96200c088913f000a000c879815d0e261c3c07b80dd1db6450420b8403172208240148a312146059c5ba40058002450c00190f302ba0f948a480f7036a001487580130222043489f8fef30da012c27c90d525221f2c40186f122a218d48a0841708060b6c510820d1b664b2c2fc8511229612dc8a24013800a43ac0da80012286000c879815d07ca45247bb83891946011486887b92f9e3fbc3f78007821e44fc201914106be067408f90a2800b06d40009143000643cc0ae87130e1e1c541f2914901ee037c76d80051eee0e240358ca321a21ef47f7810f016644fc7d685ad227a451c2878e68800b06d40009143000643cc0ae87130e1e452407b80dd1db60444086913f1fde012c27c90d500261f2c40186f122a218d48a0840305b60834299802908da2032000c00321e605741f2914901ee00147bb8111021a016489f8fef012a00048a5902d097a45140388511000e0074024903f03a2011c00980a90f8a06c445a914105ba0e2c8a84049897a55c200ed0f3000a3ddc02c810d1fde00048a58007097a0f9459a4007836a06e40e090eb02b640fa000c0051eee04347f78111227e000c879815d07ca452407b80dd0bf200740da81b9078643ac8a3801331f6143c45b8383073e000400389f32279007605780051eee04347f7800321e605748a493e7100a223400e8049085e10c48a2914709e2469200ed149015e43cc001815d27ce1ffc3e385f9000a3ddc0868fef022244fc07b9255015600742788431228d05760f081df22820d7c8514049821a3fbc001870f0e2a036476d8049008e446481f812b1fe902be87980030e261c3c06e8edb030e00a48514005a1e6452403d806b071202bc85181df000a452c2fc815d228a00243dc87bf0f86200c4469181036a05c48a383c31fde13fc8674171a29203dc04d850f08de22d20aec56111d1034656590ea800b43cc05790a303be01ec1c4806b0006452407b902d228a1444128810f227e00143de8e69227a08cc068809b012e451c875813501950346001807b21e640b48a28251021e44fc03580af2146077c8a4851101ee0e2400287bd1cd244f4119871501ba03448a0828122a224ec1cc995d026a05740b840d180f643cc816914504a2043c89f91490a220e24035951f0f720022057c0030262) (q (ReplayFast.packedGroup 6 0x3dc2438b9a81ef001c81f80d5836e43ca068c00701ae3fbc03984ff2286000481f800f21d60464275914901aa034406040d5800e40fc8a58557009e129c002805300ba3ddc88c98950f7621a495884592e320542039c007207e01cc8a1800f21d6035c7f7914b01aa014c7bb84ab159643ca06ac0732286035c7f78001018603460da90f3000e40fc8a5800f21d6046400293db0fba04c2064c0070fb101ce00780d71fde001c00095210fb251b2007c00f025900a643588892349003e8a480d71fde452c2678007207e00142f6802900e643cc0f180c90212082c40087e31142408c85181f1025e003c8a184ff02b60344051800101ea0434274400f821217b400281e30416200445087dd0ffa028c2678007207e00042538acd0016003c06880f701a901ce06b8fef099e45240148053229617b428980a3000e40fc0028001036a3ccc27584ff2286013c2ab84a7029e14f444492dd0fc621ac450901b2046114c22c859d228a428c210802f0a46514c03991f12829053e8a4810921e500a67bb81050051043634782d500a65e5401d829b050a084c9c6913d04fe5ccc0a940c98bde001c81f8005084210c421b9143228a155c24e855d0191035e87980af800e40fc055c1c1006500a68a591470146001c81f8f77008201ac0028001229212b42f6851301021ee43df87c310e21f8443e88a3111a408c29e90a309d6034405791430aae406c2cc91452c4600a4c0c868f099a192c33080ab22a203d416a98110b9a012452388b481a317b48a38007207e001429191450aba15542cc40afa29645242f68f77095a144c0028007207e010404087c3111a14f427587b90fc2408c85187bf1146028c0358001015603d416a937321d604bc057846929b248e494d9145018e15742cd40af9eee452c8a484ad000e40fc002804101021ee445488710bda144c05791450aba250c24285d10b9e10b40f787268157001c81f81f101a243ca02cc1c121e5011eb6685b2806700140b080ab00ca053c7bb8033227e297c14d81708067053c0b08059053600cc24c8df7085e4dfc2474033829e3ddc003903f006604648759149008e001408684f1228e16b48a680d721e5053e0b080ab00024efc8a740aba29e02ac0b08001245d02ae0aa80ab00b33ddc003903f0066045c851811921d60584052800511ea12646fb842f0926123ca69873b26fe32545b583b503b100ce0b09149000e40fc02380050066452c0a7843102b601647bb810d11ea13ac14d816b0156019412a846b0c7a132a0b5c007207e011c002914902c200cc8a5814f02b601647bb88f50536043427596230156019412a863702d644fc0b8c29f268244f20b5c6af00025e72055c29b014a00040aa950521cd01660b08001324a053c0b08431015613ac02c846b097e453a055d149228a00cc8a580ff000e40fc02380ab0f9a22340b2d1a521e5056e25082c12289053e019914b02c2452407f8007207e011c0028001228e13c405587c90fba053c0ad8f7702ca1264048416582c20014003903f008e45248a5914709e2056c7bb80ff01561f34446850f000214f42ba95e5324a45120adc4ad021900ce8a480ff000e40fc023800502d63ddc0199147273a53ba019c16b1eee05848a480ff000e0294002815b228a37dc0b287b90fde43cc8a48007207e035c8a685ad006643aa0b5d2a302c34524003903f008e00148a190d50f921f740b08559029d0586003903f022e046412d415b895e48e20aacf7722320014b95913e81af001c81f81c10be2035a098c007207e04640ee813082a7001417882fd227e047c8a041318fe6067208fc107272901fe2b4822a809301248a4842f015e59ec8a8848f0a5203cc00086f1227e5ee418c404b800e40fc00281f903ea428c87990eb036e2c12024c5e7229200148a180490096047c0788001332d012e8a18007207e15648a490f30092001c81f91430bce0014025914d0a26078c03f8f77096e48e48a384ed02c204aeac08fee80ff04242f38005312a1efc3e18803111a082c48281b509d6433a025c0492286179c8a480050a52012c851807f023f3ddc03691472472021625a914e80ff12dca05406db12a4d94567404b8a5245248798109000e40fc8a1804f000201b40ef936b036a07040db8fef21d63f7407a82d50b5a451c02584a90f5a3dda025c09b0a1e13b49164049800e40fc8a1914b0aae001454c400d808a3d5a004c005093212cc7bb810500fe00fa003c15700f2179c00281b500123fbc02d81cb21e643ac0ee800722864524084820b10021ef4c4a800d1eed001e0048fef21e6072c87581dd036a01e42f380052292042410588010f7a001c0248f771bee4d6a024d149000e451428890f300f2179c00281b502120004024914b0942047a003c001000e64947bb400780123fbc87981cb21d6077403c85e7000a06d48a48109041620043de800726b500fe27584ff010a14f2003c07b085e00247f790f3039643ac0ee80790bce00140da91490212082c40181cf00b6027424c812b095a453c8a585fb2f522c4c003916f007e00ea004c079036a179c05280092286012c7bb90f32292035c24c812b1bee1d7c2178fa32f51035e07c800520fe035c3df914d100623b2095c6050c0640b46fb404ba1e6452403c80092286012c0008049229606d42f380050bfe) (ReplayFast.packedGroup 6 0x40fc0028499001a45140049143009e1094276806d0a7a3ddc44484b710d65fac8a54009801a451424c80af1fde002c8a485f103c6001c81f8001095e12cc8a58f77002a002400b400d893202bc7f7800b229217c408481e3001e451c0028001085200a48a1801d229615744a1887725ba200c444800d27cd00a600791470852002c8a485f10212146400284ed00da14f47bb888900264b744a1401d893202bc7f7800b229217c408481e3000a000425e805510022224006820a802f06d4a3640138016001c2ae807f0ad2004c8a5401580823d5c97991808017003c8a3800b0a1e4522005c01d229a00cc0059151005245040f0801d2296453400791470136001c81f8001002e3ddc02081011eae00543df9237100640e4029804a802f001c81f914d0016454400080292282012402c803f246e40e40fa90eb036e04640fc90a303c200748a58005229217e445780172286034c8a24059803a452c8a6800f228e001c81f8071228a452406991430aae13b4039403fa29a002c8a8852d005245040f0801d2296003c8a3809b000e40fc0028001116a1ff40578fef013a00fc0db90eb03ea03d4178913f0806083c029c5f9229100fe0f0800f228e026c45a87fd000a4f9c8a4400b801602bc7f7401580d60052005c01d229a002c019c0332291002e014914105d2078400e914b001e451c04d8007207e002c7bb806b0082040400ad29f1ead002e005914300524504174801d22964534069914500e245240f0800f228e026c0028001021217e4c3092bf111a00360da803f28d9002e014914105d2078400e914b001e451c04d8007207e00142ab800d1eee005400580591fde014c03984ed229101ce0079147084a001c81f804f2b31016627a8120802b003c8a3809b003a452c014914103c20ba40068f77000e40fc00a80531fde03ec27a98990fa1014e24c9580802b00748a5802922820054024c10922910056007914701360784174800d1eee1094003903f0aae013c00288750fa251cc3ee886b25ca1ff422984eb09ea3fbc0298f332f2a06d414d811f27b644fc00a950f0baa44f2006c06b0956040494f800c805300748a5914d001e451c003903f000a00048a480af021217e47f7809d230e45440148f77008201b42568f5722861ee43e186f100be2064446913f007e0314a87831b053644f488c82170ba900a60578fef003a452c8a4914d001e451c003903f0092451402c914309da00a40394059a29e12fc02c407389da5fb202cc0af02550126000809d230e45440fd852901ea0bbc1fe4033a296126425384a122864fe48a2401da29a00cc024801d015e04ac6fb401d800a001c81f914d00e63ddc020810101021ee43f787e1001e451c01991450a2e01c404d80af1fde0164851811703be05a445a801d03ea07ec8759141078e066a02cd14d00b202bc7f7805f013a012461b8033228a003c8a3851708520014003903f00e63ddc020810101021ee443884830e5a01c42b9809b00023b6c0fc801d03ba05740f090eb228204bca69918706ce454421a864d0076084c3cd811b023a1c04bef401d813a003c8a38517085221c424180710136000445a82d501ea14b400e407380b20124000809080b3003c8a38033228a145c214804922860164039848300e2026c8a4810904f6192c16a86c922a214b468586ec80e721cc02cc00f228e099c8a44049809212ec8a74049a286003c8a380052292453c2608f77312a1ee44328eb2806702140248529091e10e40128001229240b48a1800f281e342c04584a91eed003e003903f21e6003c0558fee801f030c8a490f300e645342f885130066451408484eb001e016491c853d096e02a47bb407380664514879800f000e40fc91c85ad0932032a019d0f32292001c81f800501a243ac04b81dd036e035401980730192028c00082d501ea07ec8a082e9246e0b6c8a8913f0d420ac43c182928067001c81f90f301a243ac0db81dd012e01cc06480c3229200cc0518005000257d40e983af01aa0b5407a81fb22820ba491b91510d42487a06ac51100e204242fb92be81a316b4039c0c3229200cc8a1849b0a2243cc08484eb000e40fc002914d00e6078c2f8820b0a7a06dc44490eb25ba01fc85340c989b2030e8798033228600148a481090186143429185250a4e45148a6807322a2078c2f8820b036a3ccc7bb989528b21ee445486c70ba5030e061914921e6003c003903f00b203248a292390b5a032e25b90eb15963dda064c0c91eee5e5479980c3000e16b43ec40c9a29243cc2fb8005229200cc8a198950f7e200c2888071018643cc08480a3000e40fc000804b01ea0b541dd809703ba06dc42940c3a1e645240848007207e00148a681e30be228dc039c0332286003c00288010f7a62547bb807304ba4512039c7fd00b20014019914310021ef4c4a8f7725ba4534879800f000e429c03f851d0027004c85140598066450c24c849b24724512019c007207e01cc7f78059006501ce21884ff00be11c400794b10976000427f95212f1e032c02f80c303520322007c007207e003c875811901ae3fbc8a5807309fe45248a180d11eee041406a87da81a301cc06b8fef09fe450c8a484eb2296001c81f80d1228a5fb4435888902c9034603980d71fde034405f8007207e452c27f91430aae4524253800f21d6))) (q (ReplayFast.packedGroup 6 0x189c54880690aca2c6cada973f15320534bb7407795262a6c5dd88fb10c61a441938aad075e0dbc5458b99062629d485b82bd037643b202aca93154e2a6c5528bbb11ee230c5848aa31ece00b403b8fb707722a8402a8a9082a701e40a997a3154d054e1148a970d6a01e4b8881c515361ca43c9871b153215dc0a9867f1542140c23e86c7045a2a2c2e18a752cf24884115422d80f20d040ab991520f21d4482d422b95262ad4548415380f25c443c9822b0d6a01e4b888f7102a6130c2e1834114e908ae54d81c50d6a1dac550887908fa1b1c8f786e50c2a0492114c5c11531085e5a085c318b105d6c5f817480bf239402f420394b2080a107ca7b25a503fe07f94ee841b04d4afd420b8a924442104c35b2c7907de30f938683cf184c65641df806a248a033c6d900cd072e38d9528838b01e40e297a3188107160e28be3152a4f840e5879303be302c38c8c3502924a042e0883b186623149e3948f244a30f461d9357179107165f18a9527c2077c605832107660ed460f8c352cd221740e241df83961c649f08d0d0f263f146fc41cf82925b620e5c0c31bf105861e08954818701e406181ce80a704ec02940c381860b349f040c3979201e40618be3187e61f461d871b0d6a1e5c61a85c324422cd2061d3e10186342c62040c3806630e406182cd039d030e0198c39187e05840618c3b183e266498796812d8a072c47d86bd187a302c431940712d20ebcb1383e683bb1c941e287ae839f30ec061cd0b188230fc98788f101861e5c5f1966d17921ae41d8888b242e30f406d87051915030e61f8d0b18824c3c47888c9186a170c59a81cb18160ebc47280c31879072e60f930f11f6218c1c681c582c24cba023c67f0d063dc4023920a8387010c4c7813e836f4c3c47b87b10d8e0fe4ad881512cfe16fc0db41c18216144c15741b9aba601e20dbc1ef0a260b6c5a841b38d7a4ca20d8c7330cfe519c322419f8e8623c447b88250f62058e8ff81632d6501661e487ea80271b5c39b801300b1067622e95508337066c1208307055606740e3833a833b4a2442e81c50579066e1208827105249cc430952306750646b5c823082f30bfc4b1417580da1b520b8c61506b2089c5bf98092686559a0b5c3071861059657a8353238505862098c1e82bb001c375415bab025e842854155a0ba1d4484041538d0658320a8c6c72d01053eb6e8c2e81f303e4a76938282634f142ad412f950e00bc4f6412d958e2d82092c125164104ae33f875282431b0480c411f8b3e01e208ed77717e1046e1ed83e90059045e99d837c821b279c4ad4103aeea190a07dc6170c8d03de6578cdd078232e206bc3e92ca903565ee8bc304823002069cad918ed03465098a9e81971da438483a081930eb416994f3017a0a1c01d40c383561b0444f972504f2133c49383a6810f1ae404340af8c3626a2055d3112a4902a684997e08123051c0a28ce4810b07ec58e4081af2a2a0a02cc7910e361b5c37181030e6e016203fc73f2142031a039d2c7018d01b630a83650492092cc6084e7007501ae1d5828307b20e9202fc2cd2dad016630986af29f626dcc39909f309e540491e951280ab1cec9f6405395ba525411c88f11096013e1da80bf06862652024c72110b2195a023c6b7072e60a47df806526bd00a61e086c10e52574200ed4d3307e011a00bc4b1252d0056189824f003a005c014804930fa0054025c30717c101260148017003a4e945e04029aca600a41838bcf2ca600a418383ed002e0074391965300520c1c5e08bcd0b861b9c50990bd178a00fe47296d68067179c03c40298052005c00e8be930fa2f3a014c017003a0c4c01980290932007439194f51f4a1454189838122f21a1c26084bb096a192c7c0917122e6010c21185d7090500a6189868d005100ce1c08a130b0a45da00bc313072a005c1c090f8802f005c1ca831307022a7c0c68191030e41347c093632161005e1ca8313002e1a1c014c38122f1005e1ca801d0e8e23ec43180172ca61024189864b070245e48bb868d097612d4260917122e645d47c088670a223fdc361818b030a41341b990b0802f0e541278016803b05b41279665002f0c4c00ac3812245004e3c88f82801f079cca6400d9a8a5632005c09d014240840cf89e080131d9c3af91a11591001e36386c118f1001606f82f13165000687980af1fde0024000806b14f9000600591490be2042400791470a32078c04d8007207e001400081c3257d000600691430012005485180010026504c8a882dd003a44fa009c009015e3fbc8a280132b0237da009c00f228e10a43de92dd22920424003903f000a250c00997691eed00060578fef001a450c02f809d001645242f8810903c617240078007207e001400088010416083c0da81b706060304875913f05620afc09782572b5a16c200ac2d5001645242f8810903c600140008015227e00748a880170fc6200495c4017800e40fc08b800d228600240058005002d007616a80af1fde00348a1805f00023b6c17482e3228244f4a8782b10a02103418b4015a2921bc400a9150802f2344a099144802b001c81f8117001a450c00591490be204240f180050606453c10780cf100245143f188d0801b00240578fef001645242f8800f228e00140368a7c8013002c8a485f10212003c8a38519000e) (q (ReplayFast.packedGroup 6 0x3ac1a1894f06610d0e07581c912b20d0c4b5885111b90c6e075836f06350726075836f03920c6e4ae85c3144907260dc86b3063603ac0e483ad129e574c51c85c512dd072607581c906d325642e18a10839307240758949078220e42e189348393025c04c94ab10a2243450489b9037203ac4fa89510e521714ba88ae513d506e60dc81c906d10d0e075836f012e02644ac94ab12b9072604d8099293e233c42880eb012e0d0ca5581c912b10d0e1b783428393026c04c949f119e21443fd8097012a52ac4f2805503fe07221b4c0eb12e6170c52841b981d606e41b4837312e6171451e437381d6026c04c949f119e1fec1b985c512910dce0758097012a257c49881ff130207260a281c886d306e41b78a2306de03ac2e2895c86a716fc4ae41b986360eb435c81b886370c6c075c353104622cc976836f01d628a403c809701360264bd18a7329562864a4f8a6f11ca0da451f435381d60d4c4ef836f295228a21a9c07901d60dbc04b809501320d4cbd181ab067e29cc53783731fb6359481886c11fc90dce075835306de0cfc5378373118a242c03c97a314e606d498a8a29012602e4059807d0b9217642ee90b501ea2814141962e86e703ac0da931500f2026c04c947d14d61c6c35b949f277a29ca1a9c0eb14320d4c42788c506e628fc1668a6b28fa0e1c537437381d60da62e08a5281d703ac03c4361813220941534343940e41144f440eb81d660ac3c9859f071903ae1b78361075e269407589e9139e279404b809501320a9c41192ed29565e8c4fd40eb8f26026c04a809906e605241a189d3140e5e8c1b48a1b054e17044118a0d116603aca4f8a1686e7025404c892d124224ac822884f10520a9a1b0c7930e3226041b089a50b820e0c4908931291e4f1c1b9438382920d0c4e98a0d291e0da21b9c37306d3025404c81492aca0d0c50a4361aba61e4c38c898106d2275c1b081ab07125b4c52586af1a990da61c18981012a02642e0838b13aa24c41b481490d5e559451d438ba78e5a521b7c0790f2e271438c82550b3e0dbc1c5838d13ae273c49081490686274c2e08fc513a90e36c168719068248941c68a2d14a2292c51a947d089658521c6c09b013217045158a3b08e628f21c5c079138a0e2c1b7838f134617041c6438f8b8625321c6c5c312bd0e2e03c89c506de275c4b285c5134628d21b7c36f13490e2604b809501320904ab2951d027641c450843618d62523c528836114950dbe4c085c30f2e0dbc48b83b32ba6170449886b1291e0dce4a0836112790dbe2e1829b012a02640a4956502920d0c2e0836f12b225c44af83ab03490dbe1d995d306de285451d86b12d290dbe1d987971202523c1b4d69514190d9e9cd83658d660a2c34b4361812a0264a3e94a31fad0d7ea9e870929050d4e82289f88693168412a4343909a4112198c5bf0b7a257a18dc9750b86294a18bc6270e7e0052180d20111aa5f0217ec6bd0b920bfc9c682fb876a2454a3488e685e73a9474e86f11d5509fea69827e85d30f7c3db42e78142028c07280e731cd0b8601d91eb30f50b56814805485934ce420f42c19d3e1da215fc36128890ae611290e4855f0f6c1d142ab8502055a152d2390a090a4e1d9828190262a0a048ca7901222de40a48b5c84ff0eac1d3897f074909ee16987450591099e7b7931c84bb170c596425b8292015212bc147151909567d9807884671cec14b418980f25e8c2b981890e7e4c3458a871f261e23bc90386c129723ecc1dc802d15d215acb9f8ade83132be4119857900f25e8c62f823304aa433c2bc82570932096c12e8a4b175629240c4425d893256bc5268bad1372062212dc6cf0c1e1c8c987942711ee1574b224257893238ec71b8a4f14a22ebc27595af036e390212ac2330af2316c98788f70f6223c446488b90e4615e424c8a4484a32ed42e18e2c84672cec2e18c5284630cdc5f8422d8b862caa115caf500a908a65e583071841079e4b68bf0839b3dc436e41258e665c4a075c61501d619fc09240db876a036a0e0c6fd0e8506ce3928f96808f011c0f341b18c2606c20c4d30f0d825b1447b85bf07f2509c16d85c50f620704379415387925a720a6c619028e052459640778312015603b805500a601e43c9945b1532170454b8719244a03445458a8d153e3f145488321066a20ec41a88bd1052481c976814d15461ac44d981cd1526110c1e089550c5d05365468a990b822a5c02a8a9f28b6014c38c80790f263f145488321244a0344af04053954a2a3402a8a9f00a62a8c30593a5047203440348aa70e3e4c3ca7f88f108862324a2d860d089d014e0298077954e01a6bd1807880a72a645528a8d00aa2a7c2e0945b152e2394548966d15364c8c545857900a5015654d8153154a01542bc8a9880ab513c0a98aa500aa1ad4ad7846115423da49328aa280ab01e4bd18a8d153601e40a98aa5038a2eec477920711ee1ec4584871b123e246c553805508021e5c0348aa30a9a1fb454b86990d6a55dc548406980f22404a2d4055954e054c0e28a9b070201540348aa10d164a94a3b40699536054c55281c5177623ec4318b0900ee2a3c39d806880ef192c5499209068a5c7435e8a912fc22e62034c68f02a60e045498aa5038a2c2403480770772289c1fc81b3173101a65468153154a07145848a9b0e46) (ReplayFast.packedGroup 6 0x6e0098a5a801f004c8c2400d8026006a005c6810c261c6c038802b03ee00341a695590fca61dc22e800b233a152c6a2400d8c261a0401585931ed601bc8d881f7001a003c263406f84be00ae009800d0d02184c38d873b0c960cf4245867300023f4c037802b0d5e62fc7b18103041e06f46a2934123763e44a8d9169020a16a42d782df1e9246fc9bb90ee80571a0403895af2c4646dc8dd8613005612bc32091a90ebe13b43a58c4e80571a0403891bd0eb2319462e857b00a9003603886810c261cec33b8f3d005609b404f848b0c261a0433b871b0d5e62fc081826f0019027e34091bb0916184c33b95af2c46029c25784b3013d029e34091b72b5e184cc178641235229a43af84ed1e821d2c70e409f8c261a0433b871b0eb213342328a71001a467409995ab0f9e0152038c16b049a184c075868103ee164c8d8825f0272003e3408f6b1f2218fc8dd800f236e149c349400f820a144434080710932192cc24842910e621dc96e887f0f8e490c05383270652479c1ae809f22d2466c00790ee814f1a04309871b0e7637ac08a919d013a401426888df014e03fa08ac33d022a04cc09b95ab218643bc83181e5030205a212fc6810c2607dc38d873b0d5e62fc081943a849b1a040b586bd0c2656bc38d873b091a122c3398001237609340c486af317e0ca4c3f424d8932189c19e91bd095e12dc7fd91a91f2213a402291b7084a13b43a3845511ee21b443787b1255a1f0c9ec86f482d7184c07586812b5e1264313873b238219dc79e802b1ed612342458f91237614540a791bd095e60bc7fd91a914d213a40228f41323e46da0a7c71b0ae6062426686af317e1194a1d40a98e76184c05440cd82d62f6a054c3270e3661fa04dc73b04120c9cc5386670d1a0c4c0e2809b019a02a204dc68d0136031c35a932b0d1a026c063854708ce1974193873b314e5102066c6270cce09acc53873b04120c9ca389535266e3dac12f824d190e00f402e8c8d029e03345cc414f81fa3e247c584230ab213f40e38d2108ad03360c58f6c815354d41b4409b838a1cec104816d06262f6404d83b90cce45cc39d8209029e128c24d8f81329245c204dc68d064e37ac331873b01363bb43098b8722f6199c135836f064e1a3477680cd2cc6027c3b383af06d202a4b0581cb0b8a119c627436f8e763bb43098327170e09acc5f90a906d2561c0ed803b08ce5f6c569409b864e56f404d958f14d21d8485485ad07450da6a388f6b04be41221b3d88918f50d8617c82ed082d0d7e2258ac2869b1d2c3af982886871d446c943318c7247fa08fc11f04a90c6ebfd807885430ebcae9429f853e0a841518ee8853f3b1c14f8ec885533fcc4e082a122450726b698156838310dc21f867c83731a1c654868a81d732a406340cb8e564c9a054cbbd0d822efa04cc0bf1bc9025e145861b01520d9cb98404f8276013a04ac61b06b1024e3b385010c2261b2009c0eb002623c43a187231355019e0e083348027212c06581b9012a004c51a8093129e2842009c1b9012a212c06580130802019c867833f141a41144f54067819613844a780970622019a04bc84b0026025c04c89e52956072204ac9a5012a27544e7884b019641142e189d311ca253204ac09506c2004a0dcc5c11349032e4df80690636272a04dc3272cde0ea43b085ab11f9004e075809b00261c943918a00802703ac00987428137026c0758013132206e4c3c87430e4226e204dc0eb00264c3c4e54093a08a27ba033c84b208a0d0a009c8f110962644075833104d2004c033809309de1e4414d8fa70762299c4fb9045142a0f7414580ca812723c4009806701d609a447792071096024c04d8a0314ce29b43928369142a0a2c1a682a90772176c1af80bf14c216f451d42a98ee2508c1544369812e02641c8434d92e2170c52542a98d7a622c4dc409b8026638c03c4067876203ac13488c901360264a4f806914da54fc3cb8a650b7a290c16685bf12ed004e075826911e22324425809701360264009949f2d32522c4dc86bd00ce280c4ed8a6d25de1e4439b8f831429019e464948b0d7a0264b4c89b901361a6c37f949f00ce0aa44e5884b0f2226bc39b878507720f74bbc83688687170c4ac42a993c6275c4d7838e80cf03ac06382391192522c35e80992d3226e404d949f1096019c4f189cf0f221cdc822878507ba274a033c825012a0264154401381d609a44788825012a02640098a6713ba0aa411c80c714a2212c1a185c300be25ca009c0eb04d223c4425801313b6274403380c7139e275c82285c313a6017c4a6406791e24a2411c9633139d004e4c080eb04d223c44258825012a026482282a904720dbc35884e1136a262c03f871b0756017c6e38067002623fc2f2834c86df209404c8095055208e4425904501d609a494490cf018e0ecc5018a15202206acb394353834a01e2198c33113210d0e5f89045142d0cc64788331130223c4425904513160d6c4df43319192212c18d948b0d7a3dec4fd904514360f5c52b85c30ad625da18dc0eb013602649ea930e837306243a340eb86360cc407581b90b86275a198c0eb012a026418382a71052218420481ff123d03ae0758948839301a44fd41b9837203ac0e4806912ed072603481b90b86295a0dcc1b906de07240758352837307242df81c90372))))) (q (q (q (ReplayFast.packedGroup 6 0x29a46d8867c81871cec06b965506a20dc2054c0c301da02a2060c73b004609ac1b880c10a1503fe38d86130e760c9c38b854b2f461ad43238467039609ac14a828d0c460dc444e8fa32cbe4dbc28340ed8016130c39d808101da1cfc1c0809a8153030c0368081026e23c494480c704720cec09d90711991026e39f809b015103b609c820881871cec30981150102637c38d83270c9e09245cb408180162be404081b5001601b4309871b0e7604dc47d886311ee1ec4478884b25121cfc08686b5059a130c07f9307250208e4323846700f2537408180c301da264cbd18b671862193c34c826b052a30b413c812281db179c58d82bd060e480cb598405021214c435e83b9077e0ef40768c5f138e027e0a4809e8207020408682cd00da04dc47880ff25124c1c11c807929ba0c4c4be8081021a01e4a6e810d0d6a184c036813711e24a2407f93070472191c5b3884b0102002c166846709861c6c39d81030c9e09ac14a8279046a048ea4092c509c2065cb8188568207043435a861300da04dc478928901fe4c1c11c864716ce020400582cd08ce130c38d873b11ee1ec408192c516d20a5c5a586bd019a1bd2081c73b046a040a07fc10d01020b3403c8bc50bce043435a861301fe08e432384670886002c0368081059a13ac38d873b026e23ec43188f111222094607898d18222d9c2a097a30c9e156ca308c1d052a05246048279046a0af41538b0b024503fe0368c0f026e23c494480fe821b01b409b88f12512031c053c239260e5e02040c06d026e23c49448081018e08e498383050b8254e2040c06d0102029c4d386b50c2608e43238b6708ce1c6c6078b390e7604dc478884b25124a040df948104f2040e14a864e814f029c03c97a3285d029e35a932b010208e405381030d6a184c04082390c8e2d9c03c806d08ce002c4ff871b026e23c44258d4531c61cec327854b04d60a5413c823527e2520427083b9032e358c2da41038d6a184c32384670e362d9c036813711e24a24940873b0c9e0a5413c95b5158d029e2e18b30810301b409b88f125124c1c39d86130102045419a831d0e36029c124833b021a193a053c0810c260454036871b026e23c494493070e76232419a833b0dfe0c74086864f04d64bd414a8a8504f25b9403c97a316dd0206036813711e24a24983833506760c74040810d0d6a184c32384670016130c1f5871b0e76193c38b826b052a08d496284e1133a2dbc42b920d0b920ee42da945307250206036813711e24a24983800b06760cd437f84c30d6a232431e9265150a01a45b786c12d861a52005c103014e184c075800b0d0256bc036873b01020c9c09c9471029e05a492b81ab171905a638d951b09aa58fa0a7c06d0206184c075800b0e7656bc34080a7010204e41d78b8c82730c9c1ad83d707560642040c13711e24a2411c930702722b7c0404139a60e35fc2e08d7c810304dc4789289047251c419a931d00aa1bf4b278239260e015419d899b170a0ecc04081d3216e2bd2081c06d026e23c4944861301d608e498395af0206637c50741038d6e184c0ce80eb0492045438d826f1a89029e00584011251022e38f8307033e5b145f8406d80f2184c39d873f2f4604e41dc81030d02125c04580c70c7605a4962806d014e0d4404d8b6880db5e8c09c83b902061a0424b808b018e05a4c5f806d02d5022ebd181390772040c34084970116184c39d8237258a029e9068bf4811704e41a886b52f46040c34084970e7e0ee4309873b0116026c5b4823681170d441b186b50e361cfc08a82cd2492029c0a78f6b2b02022cc0e82d301ba2aa20a7c7311519040e09c86130e761cfc1f0814f092e040c0e6967d06a216948de4103af4604e40a784970772040c0b4cbf129e21292081c6130e361cec3578ffb0206519c1ae9436829f5e8c09c83b90c261cecad7800b06a219dc35e83f9094904e6bd1814f094a053c0b480c72f461cfc3098e450ad606243578621120204e47fd98ef0702002a09cc14f026e05a4722818912021abc2b581b50c261cec47b87b10d022da49628cf3046648341e086bd027232220c4c14f026e05a472281b511ee1ec45f886c10272063a0b4c613022a053c38d873b02d2260c0b5d8e3018e092430981150d6e5e8c38d873b026e23c4425864f04de0c748f8819d092e33cc722816b17e212947db8aec82d7139c39e8ca70b6d053e0a782cd0c26045438d873b0312309c0b5864e831327c42e1895282d7638c39d873f04d60e041b64169864e637c90e80390c9d053e5e097a3026e23dc3d88be70b8604e435e92fb17e21b045fa41398dea0bfc0259269165904de09997a30e861d1c3908723026e39342c48e26826f04dc3a38cb10e8e0624099861b0e861c7439f86af29f637cc0398681041e089c0a74137826e1d1c09997a3158104de3a387430e461bf437d8137315a0cda09bc83b117a18a42a98c5282674c3cba38742822b092ca2a80c681ff096c19d406780d208e4033882711b6058c11c86af0e36019c4848079022a5fa435e813328c230c407f94e1064e0ebcb1c41338c2a0d648674115853608e403c86af0e364d049a1806100ca0454ab390ce822b518497880ff98624d146044067a4e623cc03340a78e363ee2009c013036d027e00992be80e3004c335406f8026661a015c0132ffd) (q (ReplayFast.packedGroup 6 0x3c9478a8ed105ba010cbf387b90f8221c4419984901fa3c6cc4b8e8e80631c6438d809d008a093c00c864b0142198c3468031093201c478a40a1b142131c0e240318062192c38d87050e061c6433a868d09321bc478c80ad1e25027600c86670ce63c8c3788f2c808b006402280519d0639fc33186f11d09011600c80451e2a3c5c33186f11e31011600c864b000a1d943b180450cc63c8cc5081c5098e02741698ed3312e010cbf380511e39011600c864b0e361c1438187190cea1a3424c80a100e202947898045015b0fd443d87c32fcd0296378801880e30014c5a87191e4a3c3c16e80711e020df41a883571e0e07ac75a40a1800a1d943b1809d05a6625c0508ed11e36010c70397e681431bc476a8f1f00865f9c028d39126e10066002864b1cea3be43338ef10cc63bec77a80191d12028476480051cea010c77a8ef109460714082864b00a212ec777946507e901460028ef51cea3bc425181c5098a3bdcc4b8ef30852014200cc0051df23bd408280a11d92010c25181c50e361d943ae87190ec6029416980152cca044c275850b09763bdc00c829f0592609a00cc0ad2a561f242c280188143001438d8719013a647415c824f1dde00f4744829b057d0276032991c80f73b4c0028ef90e361d9438c876305a63a4400a9665028213ac29d405180861264325800500f61ee443892c30906014428f8ed90cc63bea03dc499000a3d5c75e4051842a5672018c0311cf20144738401f963e093a002c01f000900d63468f22800b001438c8afd0b4a3c9a018c04500863b3200fd8a7000b001400f80a10062027491a9020800b1d9401a8281006a030403d80051ce2015475d80f30469001602a8117000a00d438c871b0202599402a80d10e325cea080c0c10e3201ec1c08055081e0df438d80690226045c06881010222034a08bc75d0e3215cc302858a82231c7c38d8bed279e315a080c71b00d2034c38f81012cae59b485e96ff1789040609b88ef11321c0c384875d0ec61c1c5f48be70a8201e442a97b9252217242b7815f06ea0bb436840d18afa530c7608e810202061475b407b80f60152060c76531565e3203dc0d1018100d601a81570ec601540a68e6f0222204c2b1850b219d00d601a805502ae1d943ae87190ec601ec74b82c1030a0df41ab8e9480f71c6c38c812f0302062c09f8ebe806b015403d81570e32045c01a85a30ce23b040c58ea6822f1c0c38487192052045c1c04035800a1d740ab8605096a180c42a871b0e321d8c0fc9353018200d4010945f070205cc178852d273247cc087850b02262a1c0b841738e361c143818719277104063b290b7103d034673b8ebf0eca1d743b18189031607c416081270391030675f87650eba1d8c73b818903164cd416040059e0a001476180d10e320e042078f0906fa0cf438d87650eba1d8c1ab8177266a3b940108f6f02de0b949298ed31d0604045c74005800a01a438c82ff0eca1d743b1932503e60df420781371e123b0c47b87b10182055c0b78a8901a207e4795876d0de90306761876501825b4c0f880d19d72073402a40c18e320df476193250e3603047b781a102e64d647698eb9039a0342079cebb0e320df43b2818b03c63a640f8817303910016002871900aa1d943ae87631d863c140e6837d1d7207c40b996d302ae2a1c0b740058e32079438d80f32cca001407a83191e0a0df49f181b7031e08240fb41b783ca1d7438c848d2c921324a6040f3833a072c002c7050e061c6407982ed061a00141c081b683971c6402a81e50e361d9476993171ede4f4498e978d02ee3ae454381ca83cb1c6438d80dd01c20444087820f061e079411980552cca3aec738823583c6062c99a8e9884671c6c3b181130a163b4c06887650eba1d8c7418ec3031606140b793471d71083e08880dd00aa1c641c08ebf321a062c0c49335322d07ce3b2875d0e0e10640fd81f30b6508263828763315d07de38384e50b61079638d902b23e6093a0f1c71b0316061474a82671d5d06260c48eb0839b1d943ae8763030a05fc741925102dd072e73781851d2d06de38287030e121d943ae87190ec60bbc175977b05e20db41d087851a7a399c785419d8e361c645d3418f8e321b947338f2c831339dc0c28ebe82e3599474c414f9e463a0c0a781c482d71c6438d824f06fa3b2cb3280d501a209a462b948d17d905a638d8bec829f62849e984a91e2104fe1ab8eac82731ae405f84dd08b61422099c729079249ea091c5c318450436360810c822b0f04329407f801601fa024d0730091043646589092c76227a07ec0fd05460c2a081c32d21ad03fe11c891481db0d0c10e40d79b260712061cff305523fa47fb40c19ede044a054d02b12ae0b4204dcabd16c6051c68740818e5a1e7a036cbef260e305a024d5cb216a14841e2831f10c620fc3da8405080e58cc92e810703c6006a007c6c70ed6182419e8133009256c40a8964107f223dc09f88c30f62204483d967f0a22042c007405da22e031a005c13711e24a2403680810016031c11c833b027641c4867400b80d21cec04086b50e36184c193805d0c8e119c00582952656193a005c0a100ba0204054829b0016017c07f807880bb002c04080a90536130c04d86b50e36184c39d83270e2e54d431e817100be0304327805d1f46142426c85af0186) (ReplayFast.packedGroup 6 0x1e5c1d881d9058e044a082c6792bb90266080879701f209a403481c51ae61c943a188f12512041470c8041284a0262082c00300d209a46b987252a7a1d0c47889670f2e0ec429a94f505fe49a41dc842b1b5a06aca088ab70235040686780fd8006485207cc26917d903ce68c90111ab103462ee81ad220103063cb8078815f1d849a181d502ad001635782030009004600890fe815b1abc30a94a5295e1052052c535234502861dc87d4813b4c3c47d886311de481c478884b2f0656d458895f3265e5cfc0f482e3020e148479a401987820064ada403d802a04dc47b87b111e220940b182390079020e134813711e222e44b680870cf101ee001953d00f100d698788f110963fe401a986880e34c3c477920711ee1ec438f94b92d8a5a7c3b783d1079e00aa037d30f11e2212c9918f9f311d019639583c923c204cc981877106660d1a030c3af2b91015e35e86c706cd014629a81c4809b11340e240458d0a1cd4bfd4043927e0eb40a1828b0fce08ecb1793a68083000c7bc403d8016428201ac6bd015d00c619e802f003e37445ca8d05251a308a00fc03100d20cf42b6802f003e2d6a018c33d005e2fb200fc3c5067a00bc01683f91e8a2cfc2e486bd0b8a43f4624401b805a08ec19f90ce80331c7c1fc9323268a1ebc366804d053a2022002d8273111000e3ae80030e32540a001c0190036000c00c80051e5a3be43788f228007000c26098a6803700147948ef70de23c8200cc0030e361d943b1801900ae093ca2f822725cd006600f813b0036006438c8a8700061c644098de50701007e001876505561d8c0028765003e0b4c00d871b0e3205c200fc8130005006e03486bd003617240189427003e2a22018c03100061d943b1908302b6433a018c031003e055c753801b0b9201a435e875d284e18146ea403180061304018801f02ad00c63ae87630eca05ba00fc0030eca0a0200dc0790eba180a00cc0191e02000c78284b9098212fc77f8f031dfa01542bf88131d15006638d87190a6d000e00c80050e361c6400f864b0006006c73a8ee91db262d47a892c30f7200c424c868d1df100c6002871b276e020c764803d00823dbc0ac8e9c80371c64001801f0c960064002871b0eca1d8c018824f1ede0a6c58f80230426006cc5a80451dc60b64c4d8811258620c43dc830b0802010c24c8034808b0014c5a87630eca1c6c1278b1f0426008c14d8f6f0c961d74022805108020184041804102b23a6c0b782f31392198475140618f721f04961883331360c2c16b8ed680a3011438c8763000a1d9438d824f163e084c0118f6f0c96010c3dc92c331360e0400040458e361c6424c868d1571010e041804102b2645a00dc0030ec600143b2871b0062093c58f8213059e1c6400f864b003239fc73986f131363a0c74288170d1a198443d849900a1000e00d9343044e517c0328061007a1c6c127829b003e006438c8003008639fc7368e790de2511427c8e831d0a0edc3308e7a80871d8c285871b00863a3c7878ea5130e12640e380f88087192c37880431e223b7478989c90cc23c32021c64b04ca1ee43dd88710f8e0fd4a228e911d2619847464003800a3bd473a8e891dde000c132401b800a00c477c800500623b2400c8ed9042a39d402198b51dea1c6400f864b0e361a3400d849905364edc13182470f721eec43892c3100e0984ad08245313e45b418f866118ba3bc48ae83f511c61cbc2a0842d255d00c638c8019003e192c002871b0eca1d8c01880451cfe39cc378989d1d063a1440b868d0036198443d849905a6014673d984907ea39f2022c01f0e320064018864b000a1c6c3b28763316a011477186f11dca3b9c346801b0cc212641698edf276e1ee4438937107ea3b84c4b8edc808b007c38c80310086192c38d989d101e4b0c3e387b92fce1264050868d1e4601ec1328bb11e2100c632580191ce23b1476889c90de23b3c76986611da9006e00f864b0e361c64346849900620064002801b1cea3b2476c98b504c64edcb3287250f723e9496195a08037192c378801b1ce23b1476a89c90cc23b3a00dc10b0e361c64b32806901a60fe4a1382db0a2607bc00d8e73008601ba018c019000a39fc7718ef51da262d432c989c803f0064002871b0e321a1c7418ef91e463b94c5a82d90de23cb40a78499003e3d3478e80311da6070c9db833d0f82642c419840106160a6c0b540318e36093c9a1829b1d22411c99988de803f1c6438d86871e46001477c86f11e5a62d43b2875d0ec63bac018821b003e08e40228c7b18ea52fc460883f00a20cf49eb804104ce05ba028c71917e6001477c990b08024c1c40d40458e321c6c3438eeb006201a4372868f11aa4a84b2092eb02d1007e01880051df21c6c3b287190ec63b4c16582472cca070c00a833d04d10066002871b0eca1c643b1825900321a1ca938ef91e4600c400f8ed3059659945ea8bd30de219ea00fc0050e361d943b18225003d00c638d829b049e001477c8ed3053a3baa00cc01900a202740508045003201c401840a18e361c6424c868d314101c638c871b002a093c32580710d7a198c7918f17033a3b4c28880690226010c06984eb22ba172c93c4071838a1c6438d80150802093c32587050e0619d425d80710de23b5479480432cca028478c857922b90286b2b8be680e3))) (q (ReplayFast.packedGroup 6 0x78c305896d15b21c7c3609707113e52e4b9285c903de088426787ab0a7e16c20f1c1cd17ae0c5c134813711e222e40f186310886189c932814083c72b540e6831704d201a456c871f14260d6c5e28bc1217a2f320e6c1cd0d7a0c5c134813711e233ec45c86270282078c0f3862b0c0e20ba0f1c627062e09a40a086bd026e23c467d806915b2003c3608bef25f62fc20e6c1cd062e09a409b88f119f601a45fa41cd862e09a409b88ef240e57e42e483172f7201e20e4c3032fc5071e38f96c52e0e5a7ca5c889f061207bc28989f2832f06d41e093232b6a5f4c08a95f3265e04648af87610b921fdc30088210ae63edca6b4185867a34fca7340e9867a00b43478185078a3df407481c7032e072c94785c90b661c4434781c90d7a07641e28f7d03964a3c2e48079068a15cc0e641d98e4a4c0490041cd84f21a9c3af860083971c944838909121a212c42288632d120c020e4c325078a3df43928771156a3f1c48388d527fd03a619e802d00d201e40c280e9078a0fe41e286bd1e8a172487e9780838f1c94980930281d30cf41d7802703564e240e385dd01d253aa0e3c3af0b210616034833d005a1c940e388e5067e4e2421981851f2e217a0e3c33d005a071c0e480690f45072639281ec838f01a46cf85c11b2209dc2708dad059a136c310801a83871c7c82141b7a61e23bc903804911f506be9989493279a325a0d0c23d013900de12a81c50ece024c8418036833f01e4083d8e305265ee42ec8106833b259c0cf4107833a3ef4934896705d206740838171263d067e174837c833b0c3c18683b302220b0c0ea86d10b565ee20b8c59f04a9041e08382550766420c0e2881d0339041e1d9908302e2067c0e2881d0f2e068493483ef020e1a34089822b00aa31d462789d91ea506860b882c302bd067e88982c3022105c640e83b302e2095484181c5033b11a401b4171903a0ecc3cb8171022611a40ea82991b6e420c02a868d089205dc57d418f83560a2c19f98d32822267c1ed41898d821014ae8885d10c21bec46487b108ed061618381ab075e10141dc888f1b7105ce1d6962f25ad03b607e8078806f1e4c3018499006e03b410e93f72bd208aa01bc49926a600dc0b940ed8ea2126407693f72bd20b520c0cf2f2e8a1854097414d829a64520adc6b902b505ce9fb80ec809f4c1c9408239009d036e46488b90c16169cab640038006036a0b8c003084d04a6001812882df000c21d416b80062c3a0b4c0030cdd058e00193c682bf000ca30415980064aa20a7c0031c01050e0018fc4827f000c47f413580064ef2099c003244904be00195aa822f000ca44411180064922083c003058d0416001876881f3000c38b40f393362e140a48b5e819f06bcad340a586fa196a04ccf7f21ee0614857406f86425b7a02ed32917bd006e037801b00ba01e4001802d29aa031a04ac069261e1b6c3a1406f80d22b6c3a1801b0c2a01a4063805d059a239456d882f0d7a01e4480806911de481c47b87b10dea533c066405d803601bc30a8069018e076c22f86b500ba3d8cc5f809923d6000c5908095105e0a3c1378faa8133006c037809915f2185403481db1ec6031c590882f000a033c32f84e100d20f4c06e8dfd0b92215ca184099803601bc30a8069018e076c22f86b500ba3d8cc5f80031642025441782890cbe00ec137864f026a6032037c06f0caa006c0e2806f08fe01e400180c700d2163401686b511fe170c5a382c5166101be001801b00d2031c35a847f005a2ff462f87251f2e1b0403c890902a623fc607406597f2067c5e14031833e2f6a00dc031038a019439f827708d2006c2c6844d00dd006e0e2803101f24c3c477920711e2212c45c827700ca01a404c802d014a03cc6728d4f0d6661649d281610472006c69b40a58e7e071401880f9261e23bc42088f1251209dc234806506fe026403c85e7005e06d4082835f014a343a082c3c50e3e58cc8088243294e1ebc573948681f300c413b806500d20264017802d12221d1c47888fb1096218c07c8d611a3e61f49d28cd304721acc1da833f2c56367a07cd2890b82354c58395d51a2503ce0348ce51ac259b464e4099838a00c40328c23089a163439f827708d201be1bf875a806301a403281c50b2e01bc6978065038a165c0378ceb00ca07142cb806f00d2041c47d886300620264b8e8307191d026603281c50b2e01bc682403180ca07142cb806f1a0a019401881c50b2e01a408388fb10c623bc903802d2e3a572c17e90b480df01a408388ef108223c4944802d01e601bc38f80f901323564a428c2281f3041c47d88ef240e2b5c0248aee813301a408388f1251242f4aea8d3b0b8223946a8406f80d201ba032c1c501f20264134806900ca01be6b98b25291a38fa032c00304d2165c034810711e24a2407983b300ca2b5c5868ab3043e170409d8b0300f21e5c9e39071164601bc571406584d2165c1348069020e23c494480f3036a23bc4209207109601e42f381051ab20c7c10f8065027641c46cb41058e3e01a4134810711e24a2485e81492baa170469d8d5111ca0412079c9ed01e640445be4107a92a350a049c00301265182082c269043e410caa08ca11ae21bfc5c1409980f2040440e8797076203e404c930f11e24a240839777000604eca9e8269020a35c2083c003103a) (q (ReplayFast.packedGroup 6 0x6a017c02d00e608e457595ec8057007c01680e917860c1c0348bfd180e1c7c0a88c030056006c11c8064805756bcb9b401f805a003439f8bed18d2300400a800d1852007c001878f036e31da007c13711de481c47b87b1001e282436396b31789003e390813711ee1ec45ed8031143a3202006c02b001a003c1348c210056003c01781cd16e201a435982e7076a1a3c006829b0086354c392874311e223bc47d88b910962104431818f1b220c0486c962a8087003c5b8802f039a01a435982e7031e4c3c47d886311de210490388f1109600ac007802f039a2dc4134800d1a7e53847a286bd0b924e340218d35265e0bfc17d4043801e09a4015800d1a7e3df438f81cd16e21a3c14d8301181900ae007802f039a2dc403486b305ce063c2e0977f001e09a4034930b001e09a4611802f00d2025447888ef11f6212c9038863080a0bfc01580e91ac100ae01781cd16e21acc38f81612be6486c2e480fe801f00ac2e0804300d2003c0e686b305ce013c0068c0c809f0734006818f219d010e015813711e222e40068069001e010c02786290a9e15640e6862b219e0ed422384510b8223bc90388f70f622324944829b124a01ec38f87ab043201f46c78a0b038e35f203ec1cd076a06ac2b583b900f901ee1da829b1b22387c5208d13064e06ac19b83a706460a1c2c083f2809f1704006813711e24a2437f860b1b1e170c5d19071027608c2021c02b0b820034089800d026e23c445c802b0086003c11c896d1b1e5bfc2e18ba2808701ec0e6400f839a010c359800f022201e2007c02b00d20034abe802b0b82010c0e6813711ee1ec4478884b251200340278b8d076a003c6de8083081609e467f92811f3e5202041c239260e33fa027c1cd026e23ec43188ef240e0034af9932f2e7e172417f86bd271a0bec86740438056003402185c1189a04dc478871f11de481c46490e129720e1444f4043801a01a401580430b82387a021c00d00d204dc47888b900564a24ab698b70ab24a04689402b80d200340e680431c1e013c6c5802b1c161b04b9f90cf0106308a015c09d0d7a00aa04ec043001a01a4707800f1c1207340278d8b026e23c4425988b04f202749f88d0e813b0734021800d009e362c0348e0f0782308c0cf90ce80570734021800d009e362c0348e0f146604dc477920711ee1ec414d973f07f257e4379968105b607bc015404f80d2383c0078e090e3e04dc47981cd075a0c9c0868e0b155a0284bf040438086013c04e81cd076a01a40d5856b077202a4724807d9e8a1724447807c81530c9c0e683b503560e9c13c813711e2232445c956d09e651e204ec1cd31be063a027c00d2f0204dc47892891096010c0e6806900f2041c611804f076a045462f404f839a010c09b88f100d201e40838c2311f6218c477920711ee1ec468f8cf501b64cbcb9f95f305fa2fc2021d0cf001b02a413b813711e24a2445c81cd001a110c31486ff066e04eca61804301a100360e6800d00f202a413b93a504720c9c1d698df00861ae402782870506027416980bd016e09bcc6187d30236033a04ec1cd0d720ac4285404f8d7201e409f8172801b00340278277026e23c40e688b901760714ab786b900d2222c6cf400d809e09dc09b88f11192182c0e680a9274a08e445c956d0886183405d81c52ade08f4121844510964a2447d84eb00d201e407e8c23013a003494098b902325e0c5d9409d82d62952006c0790bce00342e38b2918bd013e0548277026e23c4021884b2512073423f804f1831010e0548277026e23c40e68627008608e431684430252559c05e8252808707c40e687d7039a07c402181f10d1e02a403480bb038a09dc09b88f1039a0a6c04e844d0b8618b45a38b33128a0684598409d9846303c03480a904ee04dc4789289039a0a6c983823d18be268404e416b840e258209cd281166103460348277026e23c40e686b908fe222ca1840bb839a03445dc81cd01a202a413b813711e202ec97b9600817709dc09b88f11192073406880a910964a2402788b902d61c7c0ca83b5124a08e44ca8c19017604e41448625007505ae0548277026e23c44259289039a0344027805500d20ed449288c91172367c0a492e1032a36bc05d813909c204a445540d1829a07340c18277026e23c494480a9066e1bfc94081cd0d724cac45c86290886142c9d980b7035e0344270816a835f01a4270816b1716170c6cf416b8d725dac90e84d90235034613b813711e2073435c84e111162e22054c07903e6079c13b81cd0c4e02a41d6816b20560ad440580d082d707c40e680a9075a07cc0f382772a2e04a4068d1db039a1ae40f580210656152c06884e1301a526c0b5828528a624740f692410d5102a60f981f103ce09dc0e6862703d202f40948253015104a6144880a8153073431380a903ca07a405e84e104161ae409a81eb04de077c068980d318605ac0d78285256e514c0948b1e83d3073435c81e883e707c40f38277026e23c445c81cd0fae08e45a4863083e303b40e641e784ee04dc47888b917e255b422181e7047223240e6860b0c1a1ae4034888b198907b63858739164107ae8ed86b9007602f40f4c4e10a0d034601086b909c209bc0688507016e1f4a0f2c94f0399078e1d98162839b0c5c134813711de481c47888c911720cf40348401039a) (ReplayFast.packedGroup 6 0x370a021c0f300a900260a697b902760ecc0e98de50f2e002406f810f045e107c02197a306ee0212021c3b30f2e04ec6f28009021e107c1be810702760ecc0e987971bca0024087822f083e057c05a80b112ce0d541a585ab01f206a40b491fb0d7500262ec813b0766074c6f28043001242dc4098055033a40a2004c3b31bca1e5c004817107663ecc84181d3216e01f2021c13b1f660ecc0e98de50e9e42dc409804300fb1d441154043820e1e5c1d9841b062a04ec0e981f526fe01a417882ed1bca02247d9874f216e01548fa85a50b5a01f438586ad01321cec02140998766074c0fa80a480fb04ec1d981d303ea106c2d68089014a01541ba87130f0e1ab4021c073006202640a4807c805b010c2e0802c8013107c082810f0586002207bd0bf02fe4412075c5a5121e1d52007c04f0d7a003c36392fb010503a624c848281b7126c0e240d1893e0712067c4a30389032625481c4818f163c0e240bd8b06071205dc47d038902be1d582ae815b2b1413f4095875e0252054c07102be01e2053cab507821bf43f540a1adca5334a5c409f8482165435e988904f247fc19888bb104d01c603885c3005902760ab814d20b1025619781a6800b001463a4057800a015a045c00501ed020e0028c7a810300143ba407f800a297203ec00519a101ee002816c80e700147334071800a2d12036c0051a0d019e0028c8280cb001465c405f800a337202ec0051bbd01660028e2080a70014725404f800a34c2024c0051835010e0028c4e807b001466a4035800a324a019c00517b100c60028bf2805f0014617402d800a317200fc00518fd0066bd380f4802700146bb86c11af5003e00289891a61003635a845f01f5002ec1382731f9a61aa002c033001e150c0068005026e23c4944800f0032002c477873f00262cc459c801f16762d0498380810472181c0dc83e0802700b400c8069001a001409b88f12512002c47b87b1109617140a581bf181e317c4d08c592cfe004c0a897832fa65204983810b0a620f34c1b402d800a04dc4789289001e006401592810b86303a015c13916590066015800d001e001409b88ef240e01a400c8b33168e252c38f801f0d6a00bc5a194b92d8a5a0c1dc82ff005a1fa2017c00d0032003c596801f000a253c03f80671655006600790cf0032170c00686b500d200ac002813711de481c4d38c5f18b61c7ca5c96c52d060ee417f8e51005b172409e80412c4a08040644019801a01a40158005129e01fc11c8019001a001409b88f1251208e4033833b02962f32015c00d07560d4c00fc00f219d0036006937d001f001409b88ef240e23c44259289001a1cfc03c800f17da007c6148015076a5e8c63b871f022a305419f856b1ba631ca00fc00d001e01e403483b30f2e041c63b814103c65ddc639400f80f2001409b88f12512003c1d98797020e2404b6b802b034a029c089400f800a003c1da82cd018e007c19381ab074e4d0c0ea401f801e0ed403c86b7026a0b34063824b049208e45408005026e23c4944800b00da007c01681bd23f6467417a815d2f024c1c5f0973f17e900b6a3d83b50d6e04d41668d4d03521cf405781d2803f0b340638249049609bca3d83b50d6e04d439f868b003e06f40568d4c803f1cfc345956115f202b42d886e502ba17ec8fe400f800a002c007401997c22fd40458bc0801f01e400c80c7003e031c11c8005026e23c4944806d2f46003cae2401f8356006e1d7888324b10066034805f000a04dc47d88630fbe01e4002813711e24a2400d80190472019c9838c19181230748b096c48033001403c8137003606d447d886311ee1ec44789289003230c44e38c1d24060af4b5996892502072428a810903c2027c57940198d6a001409b88ef0e7e1c7c00c8c092646308c2a897c50c0e002c0758788803301e4002813711f6218c477920711e2212c944873f00320c1cb62803d1831006e09b88fb10c623bc90388f110964a245e38bdb178a00660cb9306800b001400c801f003601e41d980690e7e1e5c1ff402b80d204745fa401b803e01a400c802b00362f745fa8bc117be2b84964805917de2fc43578034803700ac03488c7003600b4867401b803608e419a92eb107e4c64603402d80d256bc6ba814d208500ae006873f0059007e002801f00f2638c07e802a803f067c0024019800a003400f829b005e06d4083801918d100be00f8005020201e2015c00d1741007e002800d0e7e007c03c802b005b00b45f6402b87560694867401f800a01e4006873f003e00ac016cc0118ae5234029402b8f2e0eac03496791202044c11c92eb180e5ddc602401f801a2fb448096d68033001403484010032041c82589ad17fe31c40388c6c80330014c718b3c800b007c017802b005a007c3578005076a0b3482580c7047201e409a873d088209e43d1801917ba28bc5fb40199efa1a3c9758bdf0086072c0a94005800a2cb459781b3121201a45a3804926310016015801f005a1cfc1bd80690da61a3c006800517ba05d400c8bf6800b0a6c34783c51efa00c45f780050002235402197412411010e35e81d900b900c618f81b30386217c0cc402b806200ac362854300d2010c72881dd18bd010e18f804317b62cac0a581c280870c1c0ee942e806300ac0918b328057007c015802f97c22fe4611802f13fa)))) (q (q (ReplayFast.packedGroup 6 0x16ec0348377007a15cc01786b500aa31145fd85411eba1724bdc402f800a574c727815f31ea015400fc00500020ddc01e8b31165e2d1c01783c900fd003e36080768003005400f815720c6001401a805d02e200dc0008055009e007c0ab804900d2095426084b5097641747a1905b013a1444007842304ca1ee443880e90ca2419437680f102f60ab202ec04f003e055c024802520c63d0c00b905b0176085a01ac005003e055c0249553006a009402bcf4320ba005c018400f81de003c0bd90610ad2404a01bc049006d005e00b8053a0b2032482e404f809e314a012d7a1011e023482c905d01c2009406d849120b5013e00f944c8093007cc7f8005003e00f47dd8049009e055c82e805100a601342e19017165603b459b4053800a3eec024801f02ae4174028804f188603b4002801f02ae372401e824f2e3240d2027c0051b92007c9be40498012007ca0d803c806f0d8413a401f833e00143ca83b30832107c1778847000a00d401b801f08d20ecc3ca841f26fe106495380d7173a123a00fc0050f2a0ecc20c841f006e00d4953901f000a372400283b30f2a107c9bf8035003d00de002811f006e0d2201ec03d2e79011e05d905a807b09542a180350b4200de00283b3006e574a01ac11f000900ce01980050d6a3d3cc14800d0d0500ce0028f4f008d00c67a180cf20b500be00282550ea215cc1bb8b39165e2cf4596831f2f462d1c59d872b02ce1504b34884311360fc42b8856f166211d42e480ad1ec900b60168fa101b63ea2016c0c9019e477a00fc49501ad006600287330cfe1d2ca338cd88027001c3368c7c801f03bc9424005806201c4002819f001d00160358013003e003c0198049005a02a403786b50009005600480788027003c01680c103c5003e038802d00d20064041801300da013c01a800f1a462ad2009c08300ce0064034801306420054029802f00ca022c2709401215200f413c86bd0e524bfcba6402f80a6019c3588019005e0f0418391890f52217402b884b22c5014e03c85e700ce005400c8321010601a427581b500ba014c02f830709c2500485482790d7a0acc19882bd080a08fc37a81e111b22094b34827d054d005600a8083803200c405f890318a1019e00c801f00ce00c41668321000a2384af04067803e0064034802f00ce00cc36080a680330124009c013003100ee30a945509c242a4355828901060224c208549007502262a581ad0b62141c05b903881074d442db854b0075020630580810de6567c46c84f31271020627b893280ff09e43a6407b80f63e24067919e80f7036c0648f8a80ef1dc437b83b902f101ce0c3910480d70064009802c80c303740d195688027004c35896d6801b482c0064059875e06241dc970880730c1c1d383a304f20ee4b3a40198356006401c80d901c60394073802702be47e201cc3af020a006401c815f00b2040c9a880610a96223c01d4061875e01849a88103002616cc2db85fb09c207540e9888f2f2a031472a803b2e4e049c0ac807680c31c4438986a30b6d016601c83af00b241dc2db871507460ee42e4815f0032004c03d808080b300e402c815f075e006400980610b6649d40ea888f00d60e9c04c91eb01be1374062406b875e427493884dd231e4792030c0131c2901661d780130bb216cc83b871509ca13641d3909d03a900e600c80132dae00e427290770b6e14b4878403980265b5c9a883af0206223c72a91eb00760e9cba1941911f100661d780b0802701a40d583af03aa004c0838027075e02e405980590bb200e42ee80188073004c0838027017201642ec80b3075e07ec01c83e901124a7202cd7430b6615241704039899e004c083802700c22ee400283af12f61764b56909103f6007cb1183e911f210fc07a860b296e029417c870f00b219f4039959f09ee52ca009cbb900c2001404b801f0c1606ac03f80af173e4ed405a83b9007241dc2db85c90a7e1c543b9924d04f25244018831f002500e605a83b9035602bc0359411173e025c00f807f099e028cb11936f25560f6c04184e30a4a00e4ba1870d0e220b84adb867c816b02bc04b801f035601fc1d798d507461c542db85b30072133c2e4964d010502be0d583af0f32045c05a80af074902d604b81ab00fe0ebc05280af85760752052c3b9003e06ac1d783a70e2a1c3c38983270b6e16cc2679623013242ac95582f90cfa020a04bc1ab075e0a2c57b8003074a028c27283650f3100e60359411075e025c5cf85b70b66588c9b796ad0a4a00e430e96510d7d01fe03f814301da1e6204cc3af074e0e940fd94c880c3029403080272096007c1d781ab013254fc2e487990bba176444781d5016603d41418095074e0e9417087150e1e424417c85b7099e0704041964d00cd018605283af020e06ac04c8b9f2a7e635c03085250b6e1c542a4854b074606f41708411017209ea030c099020e06ac035941131ae0ebc07a80af07b6018438a8713065e0cb41d2888f056e16dc84b8566816304d403c40a58062412c00f82cd075e06ac5ac953f013217842f1877d0ef21ddcc6a83a5074609e41418715063a1c4c07a85b70166133cb11981303ae620c2b3813b010608e419c860f2c5102660d583af20ee5d0c2d980a30e2210f435b82e1037a42e432340898a9216da042cf93235603448d9407d8c12) (q (ReplayFast.packedGroup 6 0x11404f8541009a008c01a85c117ca04cc0a1807317822f7c183812122e22fc4c76861b09c20bda011c045013e013402a85730292156c4498897117a20fca564021808a015404f809d18a6318c5f48149009a170480b8c4502662f3a008c049289a0114005814d02ae027c05f8011206a012404e85730a824df402685c10b86156c59b86e7112e010441f802a803b002c04c808f011a037c06e8023004209c40bb8d4901060daa005c01d0015009e6ad814919d90096a6183112bea10c47974019a6da093a005c07900160152008c7f907aa014c7a1400f8192003a005c0450016055c00880252026027c04e80bd2f460064013803d005e41640268c00805f011404f97a3013a11a49f5903501aa0104060402782ce00ec1e28250803300940228011013e0274075800b02ae5e8c82b8019015656ea012c00b0299006600582ac8023002c0a680450016055c04f8025008a002c0ab801120ae5e8c04f80bb092a0062008c0450016055c04f97a30022418c0128f43002e5e8c022800b0022055c04f8025003300c40074011951202441e280b70002095c049400b808a027cbd1809d00165604c78808f25461fe404690832ae2180c0e8900d01be02ac7178023075e16b41489001018602e40088aaa8017011404f97a300aa00bc0078027001e0064c138045013e027400582d5012a03ac333974501ad0066017804500aa027cbd18019004f03047c3901d0192466c00a9192803300bcbd1800d008a027c01382d527e657a472a802100c6016c071807b092614a429582a50032261c578402faf4600ba071c045013e57a4ba2848f00f501c65ea830700e1020e19380828173038c05c8d52808b00cc03c4001800204b2002c0450009038e000818481c30a8400240db8002326206cc0011ca1034e000822881a306c4002404b8002012a067c00102f903360008394819700045b940c580022c62060c001088102fe5bd8004817b1d2c00240bb80024ad205cc0011a7d02de0008ac6816b00049c940b38002594a058c001261502bec168004815b5fec00240278002009a055c0012e4d02a6b8a8004814f0004a5b40a5872e0012051d5d30009027e2cf8004813b1e4c00240998e6a001204bc7330009024e0008c2281170004610408980022cca043c001169d020e00083fa80ff0004616407780023382039c001062501c60008c2a80df1d44002406d80022f1a035c0011811019e0028735063501961a0800480bf00143c980038092017c46c8cfb179a000c62d86c1010e0204621405f8002012437c969f1ca2000c62d405d800200143c98c2300ba3274844920280bb00f40018d5d0d8200f404380811a9d013e00083788093002459c403d80122de201dc001184900de0008005001e01e4546803500762f9c063804917da00dc0268b2d1e762fc4c16803c809300ec01a8001000a2a345f380c7001e00dc5968341007b0c4c5e0830723161d448c6403b800a1e4c2cf81250bfa17247218bee806f00140da814702ae0554842403580022f82019d82b000900be00287930c0600041fb83af256a5c9c0fd88f9005e0254196820d2da500be00083f7075e53aa00fc00916c9003e0078054802b5d144ec80050e9218cc097400f8002003c7c691050316503482e812727fa4c74a1f8015266a465c8959003036a4c9496a9174802b003c7c68157220a062c82e400f80f20014007859f2ae20234047905d004203740bb80f6801f00148dc8757001e41749888073217d003e0c69104801b317c00685bb18e100363d18001000a1e4c5fa802f002a015462f8149001a32042e18b47028604cc60e8bdb019a118c9408239107660a4462888118f90036000800517ea01540078c5f0292005400f879302c600cc0668313001a170c5a384e10286546c88687510e92076c0c0904c801f00143c9802f002a04ac007861514fe1802019c005002a1e4c01789cd0682010401d400f800a1e4c00a812b18fa007c01780550dca19b463e8c670a0602f4007401597ea005463b402f80022fd461886b90d621ad45ed80d3190231dc0cd882b168e050c60e401fae22001200acc5f285e01e40028793028604cc0008c1d064230c456c8335107622f45ed96df297e320463e86b1013d003e05d91ec80132f9c0ab805500f2433c0008005028a308c0ff97a30f26317c9368c0f00820c4c7289026800301e4002800104aa1d440048171005e003c2348015020e055c4c39074802b007c007c055000a00bc00a817100120004bd18377007a1e5462f8bfd18a6310c395901100a220ec41a90cf0f62481c420890107e2316c0079780805f00140b8800904aa0004bd185e7002a0ddc01e85730f2a00d4a4780330d6a0eac01780551bc6317c5fe8c59181e064c36381bb019500d607e801f849e002400a803d00aa2f3462b82410091005600a800500f201a42dd85c300aa00d4ae98e4f02be63d400f4035800a01e401a89a3020e433a01ac03500f201a4127803701a6012201bc0050b8201e40b88035006e1d9c2e180050f2a058c000824f02e209543a88377007a012437380d5210602ac04995d515ea2bec41d95e9009a1ec42448c73005a5a7a024c00502e20954000875106ee40f498895711ee900de0028001049e09543a8803d189211a44c38bcb048244ea01ac00500f2095400085c30b82) (ReplayFast.packedGroup 5 0x170464d402d96ee170469a81ab01c20ebc03096d5014d004e0098015804a000c002822c8027009404e8003005e00540078099015a031c018804700d226346088729005a0cdc19d96310dfe08e460a90950d6a3d8c2a597430352583460c85c90b6e004c267956a805b30442a080ad060e0274034883b107a1ec444a855b0886013460a86b51ff6177c8d380a502de00b400986f6802b009404e8003005e01a45e789790a821ca40188bc5016a005419092810e9a07f41029669106a217448397c5039252e43b882230d963cd2018c14f2dad009604e8025026600940018031004602b42bd8541015e17040328c491e7231342ad88bf2ad900c6a218002804b0274001802f001e026405690cf0b86055c020815b16620f040124003805e000c0188bcd181e011e9679188806301e4015802f0062026405680470d6e1ae4022404780f201241da80a2800701e4015802f00620264001804701c20122023c09d008202b435b80459886315c028805e8013310c02c8c5a80070c9c04c80d9007a002407083af0d5e000c1dc840510ba216c94488c9240e0cdc37f86fd0142316a004c005001100f606c8c572e32032a018c0691aaa00f4394803101c2011464e80471aba1abc3588d591a9e017427b9016808f011464e8307007a0ebc070809d0d1e011c35a8d4f00b206acb6a4047807a050c35d4045807a02740208065015e353c6ac8d5d0d820202018c0b11a6e1d349408279106a4a24903885d0ee252e4a1191890d7a35746ad988b193900be034800c80570cf400740038322000a012c1650005008e0678002804301d4001401d869e000a00cc06f000500260048b52802b01b40068055002a2f0200bc14f238900565e281cf179900060348a890086051c1e08000802301a462f400f809e000a005c307178100160018157009e0534005805500f201242e18b2d001e02a40028b4100fa2cfa007c003053601cc1838049018e414c03790548017024c2e18088800f000c1d383a50696013a001c069001601e405f8045013e01540068003003a1a24003814d00ca01cc008814918b2024c5e680d90d8e003a008cbef006a2f043638307001f5d2c1e54007801601e4022809f001a000c00e80bf0d12003c008801527e657a446981db09261b940038084802301cc00580bf008a027c7a1904d002e01c402380da801f002c03c80bf008a027c04e947b02ae015a001c055013a02f4008800318ae2fb40a4800f026652d2007c00b017e011404f8073019a4134ab880151f02003c8b84003813a02f40088045013e00845f3800300a2310c00c802500e60364b8c91228043027405e80110042))) (q (ReplayFast.packedGroup 4 0xbc04e8007000604ec005803700a2003400f800501360104000400daf42204c8068be4801700d4017800707820ee4001813b15ea42dc00e800b000a56a4021400bafb22f7a003c02b00f201a4001800717d2002c6428cef00ee02446728ce7060e57442e086bd0d8e1b04671802717e200fc04b91c48017000c0028069001a1ca40054005800a29da005c099013a2f9c01a800b0b8257445f286bd0d8e1b045f7801717e1001e5f380032f160274099814c8007001c0018be70b822f9403c8be7013a04cc12e4007800e004c03c4007800e000c0398bc117ce2fb4025804d2306276482a4007801e000c01a806700f202740018069001600345e08be717d200142e08be5000e59e45f8802917bd004e01180ac800701e404e80030026024c2e085c3011604cc044401380f2003c04c80ad0006024c01d857b0a82005400980050b86021a00ac0930166031409840138006024c2e08079001e0264056803b0af6150404e802f000e022cb3c86b500fe01b403586c12502192441e8607112a437c3204007aa361abc5bf8615295d000e03c8003005e0094009802d0132005405685c101a631145e58729008e5e0407083af064e06ac00397db0072006c01083b90482574462486c70d821abc0688c78805b004c0128003005e00ac034802d008e) (q (ReplayFast.packedGroup 2 0x64019400180aa000c03480010292003c00380790016001406c803d013a024c5e6800d064e0384b3c86af001100360498c0f15e60c843f593df0422316a005c00f013201e4056809d000e000c000814900160124a3d80448017000c00081490276530c0244007800600040a48010800301e40078099015a) (ReplayFast.packedGroup 0 0x100f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38228 : (runProg 6 (evenMask 217) (s38228,get4 s38228 0) p38228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h80 h84 h90 h104 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,(R Z6995 u28 28),(R u1 Z3 1)⟩,⟨Z771,(R Z4335 u107 107),Z771,Z771⟩,⟨Z1606,(R (R Z5096 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R Z2503 u80 80) u110 110),Z5701,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩⟩,⟨⟨Z163,Z3665,(R Z7163 u104 104),Z163⟩,⟨Z1049,(R Z4745 u76 76),Z1049,Z1049⟩,⟨Z1787,(R (R Z5189 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2695,Z6014,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z339 7),Z3875,(R (R Z7445 u28 28) u80 80),(R u7 Z339 7)⟩,⟨Z1184,(R Z4852 u76 76),Z1184,Z1184⟩,⟨Z1969,(R (R Z5342 u90 90) u106 106),Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6550 u28 28) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7707 u104 104),Z548⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4966,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2250,Z5514,Z2250,Z2250⟩,⟨Z3257,(R Z6829 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3524,Z7059,(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z4425,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1659,(R (R Z5116 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z5752,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3727,(R Z7213 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R (R Z4763 u20 20) u76 76) u84 84),Z1082,Z1082⟩,⟨Z1823,Z5216,Z1823,Z1823⟩,⟨Z2761,Z6138,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z401 1),(R Z3983 u76 76),(R Z7510 u52 52),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R Z4887 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z6674 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z626,(R (R (R Z4149 u20 20) u84 84) u106 106),(R Z7742 u28 28),Z626⟩,⟨(R Z1495 u125 125),Z5006,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5552 u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3321,(R Z6861 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7098,(R u1 Z37 1)⟩,⟨Z882,Z4549,Z882,Z882⟩,⟨Z1706,(R (R Z5137 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2607,(R Z5779 u106 106),Z2607,Z2607⟩⟩,⟨⟨Z294,Z3783,(R Z7253 u28 28),Z294⟩,⟨Z1115,(R (R (R Z4790 u76 76) u90 90) u107 107),Z1115,Z1115⟩,⟨Z1864,(R Z5258 u106 106),Z1864,Z1864⟩,⟨(R u56 Z2827 56),(R Z6334 u80 80),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z446,(R Z4035 u76 76),(R Z7588 u28 28),Z446⟩,⟨Z1358,(R (R Z4916 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u57 Z2086 57),(R Z5433 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6737,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4176 u20 20) u84 84),(R (R Z7768 u28 28) u52 52),Z663⟩,⟨Z1557,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1557,Z1557⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5607,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3357,(R Z6891 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R Z7134 u28 28),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z4651,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1750,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1750,Z1750⟩,⟨Z2645,Z5848,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),Z3832,(R Z7288 u52 52),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z4817 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u109 Z1905 109),(R Z5314 u90 90),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2868,Z6426,Z2868,Z2868⟩⟩,⟨⟨Z496,(R Z4081 u106 106),Z7629,Z496⟩,⟨Z1381,(R Z4939 u90 90),Z1381,Z1381⟩,⟨Z2198,(R Z5472 u106 106),Z2198,Z2198⟩,⟨(R u126 Z3203 126),Z6757,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4248,(R Z7808 u104 104),(R u7 Z713 7)⟩,⟨Z1585,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1585,Z1585⟩,⟨(R u109 Z2441 109),(R Z5653 u106 106),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3422,Z6926,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7007 u52 52),(R u1 Z7 1)⟩,⟨Z779,Z4374,Z779,Z779⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5102 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5712 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3691,(R Z7170 u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨Z1056,(R Z4750 u76 76),Z1056,Z1056⟩,⟨Z1792,(R Z5195 u90 90),Z1792,Z1792⟩,⟨(R (R Z2715 u84 84) u120 120),Z6058,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z3883,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 Z343 7)⟩,⟨(R u56 Z1202 56),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1975 u110 110),(R Z5351 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),(R Z6594 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z555,(R (R Z4134 u20 20) u84 84),(R Z7721 u52 52),Z555⟩,⟨(R (R Z1469 u30 30) u61 61),Z4975,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2254,Z5528,Z2254,Z2254⟩,⟨(R Z3261 u125 125),(R Z6840 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R (R Z7072 u28 28) u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4463,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R (R Z5121 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5757 u106 106) u107 107),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3750,(R Z7222 u104 104),Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4768 u76 76) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1831,(R Z5225 u106 106),Z1831,Z1831⟩,⟨(R Z2769 u125 125),(R Z6162 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3994 u76 76),(R Z7522 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z4897 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),(R Z5398 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),Z6698,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7746 u28 28) u52 52),(R u109 Z632 109)⟩,⟨(R Z1499 u125 125),(R Z5014 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2332 109),Z5570,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3326,(R Z6867 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7111,(R u1 Z41 1)⟩,⟨Z897,(R Z4565 u106 106),Z897,Z897⟩,⟨Z1723,(R (R Z5142 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2612,(R Z5785 u106 106),Z2612,Z2612⟩⟩,⟨⟨(R u7 Z306 7),Z3803,(R Z7260 u104 104),(R u7 Z306 7)⟩,⟨Z1123,(R (R Z4797 u76 76) u90 90),Z1123,Z1123⟩,⟨Z1868,(R (R Z5268 u106 106) u107 107),Z1868,Z1868⟩,⟨(R u56 Z2832 56),Z6358,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z456,(R (R Z4051 u20 20) u84 84),(R (R Z7592 u28 28) u104 104),Z456⟩,⟨(R Z1365 u28 28),(R Z4921 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5444 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3105,Z6741,Z3105,Z3105⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4186 u20 20) u84 84),(R Z7774 u52 52),(R Z673 u30 30)⟩,⟨Z1566,(R (R Z5061 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2401,(R Z5612 u106 106),Z2401,Z2401⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7138,Z88⟩,⟨Z954,Z4686,Z954,Z954⟩,⟨(R Z1759 u106 106),(R (R Z5172 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2651,Z5868,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z327 71),Z3839,(R Z7298 u80 80),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z4828 u76 76) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1920,(R Z5320 u90 90),Z1920,Z1920⟩,⟨(R Z2874 u120 120),Z6450,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z514,(R Z4086 u107 107),(R (R Z7650 u28 28) u52 52),Z514⟩,⟨Z1387,(R Z4945 u90 90),Z1387,Z1387⟩,⟨Z2207,Z5490,Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6768,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4263 u90 90),(R (R Z7825 u52 52) u104 104),(R u7 Z720 7)⟩,⟨Z1590,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1590,Z1590⟩,⟨(R u46 Z2456 46),(R (R Z5663 u106 106) u107 107),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3430,(R Z6949 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,Z7041,(R u1 Z13 1)⟩,⟨Z784,(R Z4383 u106 106),Z784,Z784⟩,⟨Z1641,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1641,Z1641⟩,⟨(R u57 Z2524 57),Z5734,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3708,(R (R Z7192 u28 28) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1070,(R (R (R Z4754 u20 20) u76 76) u84 84),Z1070,Z1070⟩,⟨Z1814,(R Z5203 u90 90),Z1814,Z1814⟩,⟨Z2735,(R Z6094 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3903 u20 20) u84 84),(R (R Z7466 u52 52) u80 80),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R (R Z4864 u76 76) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5368 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6622 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z564,(R (R Z4139 u20 20) u84 84),Z7729,Z564⟩,⟨(R Z1473 u61 61),(R Z4982 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2258,Z5541,Z2258,Z2258⟩,⟨(R u126 Z3294 126),(R (R Z6846 u28 28) u52 52),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7078 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4510,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R (R Z5126 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5769 u106 106),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z284,Z3756,(R Z7238 u28 28),Z284⟩,⟨Z1105,(R Z4777 u76 76),Z1105,Z1105⟩,⟨Z1847,Z5234,Z1847,Z1847⟩,⟨(R u126 Z2806 126),(R Z6194 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4007 u76 76),Z7531,(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R (R Z4907 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2036 56),(R Z5417 u90 90),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3045 121),(R Z6721 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4163 u20 20) u84 84),(R (R Z7752 u28 28) u52 52),(R u109 Z644 109)⟩,⟨(R u126 Z1541 126),(R Z5019 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z5586,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3335,Z6880,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z7123 u104 104),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R Z4575 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1732,(R (R Z5147 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2632,(R Z5801 u107 107),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R Z7267 u104 104),(R u7 Z314 7)⟩,⟨Z1127,(R (R Z4803 u76 76) u106 106),Z1127,Z1127⟩,⟨(R Z1893 u45 45),(R Z5275 u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2837,(R Z6382 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z464,(R Z4059 u90 90),(R Z7596 u28 28),Z464⟩,⟨Z1372,Z4926,Z1372,Z1372⟩,⟨(R u46 Z2143 46),Z5458,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3117,Z6745,Z3117,Z3117⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4195,(R Z7787 u104 104),(R (R Z700 u80 80) u110 110)⟩,⟨Z1572,(R (R Z5066 u20 20) u84 84),Z1572,Z1572⟩,⟨(R Z2423 u45 45),(R Z5619 u107 107),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3384,(R Z6899 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7145,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z4716,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1763 u106 106),(R (R Z5177 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2657,Z5974,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z331 71),Z3859,(R (R Z7409 u52 52) u80 80),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z4836 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,(R Z5327 u90 90),Z1928,Z1928⟩,⟨(R u56 Z2888 56),Z6506,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z519,Z4099,(R Z7689 u28 28),Z519⟩,⟨Z1391,(R Z4951 u90 90),Z1391,Z1391⟩,⟨Z2213,Z5495,Z2213,Z2213⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6789 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4276 u90 90) u106 106),(R Z7834 u104 104),(R u71 Z742 71)⟩,⟨Z1595,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1595,Z1595⟩,⟨Z2463,(R Z5671 u106 106),Z2463,Z2463⟩,⟨Z3443,Z6962,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R Z7048 u104 104),(R u1 Z17 1)⟩,⟨(R u1 Z819 1),Z4415,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1655 u80 80),(R (R Z5111 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2542 121),Z5742,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,(R (R Z7200 u52 52) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z1075,Z1075⟩,⟨Z1818,Z5209,Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z6114,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3976 u76 76),(R Z7491 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4870 u76 76) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1992 7),(R (R Z5376 u90 90) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6650,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z602,(R (R Z4144 u20 20) u84 84),(R Z7737 u28 28),Z602⟩,⟨Z1484,Z4990,Z1484,Z1484⟩,⟨Z2264,(R Z5546 u106 106),Z2264,Z2264⟩,⟨(R Z3315 u120 120),(R Z6854 u52 52),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7088,(R u65 Z33 65)⟩,⟨Z864,Z4527,Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R Z5131 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,(R Z5774 u106 106),Z2598,Z2598⟩⟩,⟨⟨Z290,Z3776,(R Z7246 u52 52),Z290⟩,⟨Z1110,(R (R Z4784 u76 76) u90 90),Z1110,Z1110⟩,⟨Z1854,Z5245,Z1854,Z1854⟩,⟨(R u126 Z2818 126),(R Z6226 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,(R (R Z4014 u76 76) u107 107),(R Z7537 u52 52),Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u56 Z2047 56),Z5424,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3057 121),Z6732,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z654,(R (R Z4171 u20 20) u84 84),(R (R Z7759 u28 28) u104 104),Z654⟩,⟨Z1553,Z5040,Z1553,Z1553⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5598 u106 106),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7129 u28 28),(R u65 Z65 65)⟩,⟨Z917,(R Z4595 u107 107),Z917,Z917⟩,⟨Z1738,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1738,Z1738⟩,⟨Z2640,Z5839,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z318 71),Z3827,(R Z7276 u52 52),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z4811 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u109 Z1899 109),Z5296,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2863,Z6406,Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4067,Z7601,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1376,Z4933,Z1376,Z1376⟩,⟨(R u46 Z2154 46),(R Z5467 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3121,Z6751,Z3121,Z3121⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4218 u107 107),(R Z7794 u52 52),(R (R Z704 u80 80) u110 110)⟩,⟨Z1581,(R (R Z5071 u20 20) u84 84),Z1581,Z1581⟩,⟨(R u109 Z2429 109),Z5634,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3390,(R Z6915 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,Z7154,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4736 u76 76),Z1023,Z1023⟩,⟨Z1770,(R (R Z5183 u20 20) u84 84),Z1770,Z1770⟩,⟨Z2663,Z5998,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z3863,(R (R Z7434 u28 28) u80 80),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z4840 u76 76) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1937,(R Z5335 u90 90),Z1937,Z1937⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6526 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4121 u20 20) u84 84),(R (R Z7695 u28 28) u52 52),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4956 u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2245,Z5505,Z2245,Z2245⟩,⟨Z3245,Z6811,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z749 71),(R Z4307 u90 90),(R (R Z7848 u52 52) u104 104),(R u71 Z749 71)⟩,⟨Z1602,(R (R Z5089 u20 20) u84 84),Z1602,Z1602⟩,⟨Z2472,(R Z5679 u107 107),Z2472,Z2472⟩,⟨Z3449,Z6983,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R (R Z6996 u28 28) u104 104),(R u1 Z4 1)⟩,⟨Z774,Z4347,Z774,Z774⟩,⟨Z1614,(R (R Z5097 u20 20) u84 84),Z1614,Z1614⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z5704,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R Z164 u20 20),Z3670,(R Z7164 u104 104),(R Z164 u20 20)⟩,⟨Z1051,(R Z4746 u76 76),Z1051,Z1051⟩,⟨Z1788,(R (R Z5192 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2700,(R Z6022 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z340 7),Z3880,(R (R Z7446 u28 28) u80 80),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),(R Z4853 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5345 u90 90),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2949 121),(R Z6554 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z550,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7710 u52 52),Z550⟩,⟨Z1447,Z4968,Z1447,Z1447⟩,⟨Z2251,Z5519,Z2251,Z2251⟩,⟨(R Z3258 u125 125),Z6835,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3527,Z7061,(R u65 Z22 65)⟩,⟨(R u1 Z830 1),Z4427,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R (R Z5754 u106 106) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3729,(R Z7217 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z4764 u20 20) u76 76) u84 84),Z1088,Z1088⟩,⟨Z1825,Z5221,Z1825,Z1825⟩,⟨Z2764,Z6142,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3986 u76 76) u90 90),(R Z7512 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),(R Z4890 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2016 71),(R (R Z5388 u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R (R Z6682 u52 52) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z628,(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z7743 u28 28) u104 104),Z628⟩,⟨(R Z1496 u125 125),Z5008,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5566,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3322,(R Z6864 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7100,(R u1 Z38 1)⟩,⟨Z884,Z4551,Z884,Z884⟩,⟨Z1712,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1712,Z1712⟩,⟨Z2608,(R Z5781 u106 106),Z2608,Z2608⟩⟩,⟨⟨Z295,Z3784,(R (R Z7255 u28 28) u52 52),Z295⟩,⟨Z1118,(R (R Z4792 u76 76) u90 90),Z1118,Z1118⟩,⟨(R Z1865 u104 104),Z5263,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 Z2828 56),(R (R Z6342 u52 52) u80 80),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z450,(R Z4042 u76 76),(R Z7589 u28 28),Z450⟩,⟨Z1361,(R (R Z4917 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u57 Z2097 57),Z5436,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6738 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4182 u20 20) u84 84),Z7769,(R u46 Z665 46)⟩,⟨Z1558,(R (R Z5058 u20 20) u84 84),Z1558,Z1558⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5608 u106 106) u107 107),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3359,Z6892,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R Z7135 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z4657,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1751,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1751,Z1751⟩,⟨Z2646,Z5849,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),Z3833,Z7289,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z4820 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 Z1908 109),(R Z5316 u90 90),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2869,(R Z6430 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z499,(R Z4082 u106 106),(R Z7633 u28 28),Z499⟩,⟨Z1384,(R Z4941 u90 90),Z1384,Z1384⟩,⟨Z2200,(R Z5479 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3204 126),(R Z6759 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4251,(R (R Z7810 u52 52) u104 104),(R u7 Z714 7)⟩,⟨Z1586,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1586,Z1586⟩,⟨(R u109 Z2443 109),(R Z5654 u107 107),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3425,(R Z6930 u52 52),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7020 u52 52),(R u1 Z9 1)⟩,⟨Z780,Z4377,Z780,Z780⟩,⟨Z1633,(R (R Z5103 u20 20) u84 84),Z1633,Z1633⟩,⟨(R u57 Z2512 57),(R Z5713 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3692,Z7175,(R Z190 u84 84)⟩,⟨Z1058,(R (R (R Z4751 u20 20) u76 76) u84 84),Z1058,Z1058⟩,⟨Z1794,(R Z5197 u90 90),Z1794,Z1794⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6062 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z3884,(R (R Z7459 u52 52) u80 80),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R (R Z4861 u76 76) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5353 u90 90) u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2955 121),Z6598,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,(R (R Z4135 u20 20) u84 84),(R Z7723 u104 104),Z557⟩,⟨(R (R Z1470 u30 30) u61 61),Z4978,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2255,(R Z5532 u106 106),Z2255,Z2255⟩,⟨(R Z3263 u125 125),(R Z6841 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7073 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4471,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),(R (R Z5122 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5759 u106 106) u107 107),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3752,(R Z7233 u104 104),Z269⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4773 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1833,Z5228,Z1833,Z1833⟩,⟨(R Z2770 u125 125),Z6166,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3995 u76 76),(R (R Z7526 u28 28) u104 104),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R Z4904 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2022 71),(R Z5401 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R Z6702 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7747 u28 28),(R u109 Z635 109)⟩,⟨(R u126 Z1530 126),(R Z5015 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2334 109),Z5571,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3327,(R Z6874 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7113 u104 104),(R u1 Z42 1)⟩,⟨Z909,(R Z4567 u106 106),Z909,Z909⟩,⟨Z1724,(R (R Z5143 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2613,(R Z5788 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3805,Z7261,(R u7 Z308 7)⟩,⟨Z1124,(R (R Z4798 u76 76) u90 90),Z1124,Z1124⟩,⟨(R Z1869 u104 104),(R Z5270 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2833 56),(R Z6362 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z459,(R (R Z4052 u20 20) u84 84),(R Z7593 u28 28),Z459⟩,⟨Z1368,Z4922,Z1368,Z1368⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5447,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3107,Z6742,Z3107,Z3107⟩⟩,⟨⟨Z683,(R (R Z4187 u20 20) u84 84),(R Z7777 u104 104),Z683⟩,⟨Z1568,(R (R Z5062 u20 20) u84 84),Z1568,Z1568⟩,⟨Z2407,(R Z5613 u106 106),Z2407,Z2407⟩,⟨Z3376,(R Z6896 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R Z7140 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4687,Z958,Z958⟩,⟨(R Z1760 u106 106),(R (R Z5173 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2652,Z5871,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z328 71),Z3840,(R Z7322 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z4829 u76 76) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1924,(R Z5321 u90 90),Z1924,Z1924⟩,⟨(R Z2875 u120 120),(R Z6486 u52 52),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z515,(R Z4087 u107 107),(R Z7671 u52 52),Z515⟩,⟨Z1388,(R Z4946 u90 90),Z1388,Z1388⟩,⟨Z2209,Z5492,Z2209,Z2209⟩,⟨Z3211,Z6772,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),(R Z4271 u90 90),(R Z7828 u52 52),(R u7 Z722 7)⟩,⟨Z1591,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1591,Z1591⟩,⟨(R u46 Z2458 46),(R Z5665 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3433,Z6950,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7043 u28 28),(R u1 Z14 1)⟩,⟨Z811,(R Z4384 u106 106),Z811,Z811⟩,⟨Z1643,(R (R Z5108 u20 20) u84 84),Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z5736,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3712,(R Z7195 u80 80),Z194⟩,⟨Z1072,(R (R (R Z4755 u20 20) u76 76) u84 84),Z1072,Z1072⟩,⟨(R Z1815 u107 107),(R Z5206 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2738,Z6098,Z2738,Z2738⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z3939 u107 107),(R (R Z7472 u52 52) u80 80),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4866 u76 76) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1986 7),(R Z5372 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6626,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4140 u20 20) u84 84),(R Z7733 u28 28),(R Z569 u28 28)⟩,⟨Z1475,Z4984,Z1475,Z1475⟩,⟨Z2259,(R (R Z5542 u106 106) u107 107),Z2259,Z2259⟩,⟨(R u126 Z3302 126),(R Z6847 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7080 u52 52) u80 80),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4513 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R (R Z5127 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2589,(R Z5770 u106 106),Z2589,Z2589⟩⟩,⟨⟨Z287,Z3757,Z7239,Z287⟩,⟨Z1106,(R Z4778 u76 76),Z1106,Z1106⟩,⟨Z1848,(R Z5237 u106 106),Z1848,Z1848⟩,⟨(R u126 Z2807 126),Z6206,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4010 u76 76) u106 106),Z7532,(R u65 Z428 65)⟩,⟨Z1296,(R (R Z4908 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u56 Z2038 56),Z5418,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3046 121),Z6724,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,(R (R Z4166 u20 20) u84 84),(R Z7753 u28 28),Z646⟩,⟨(R u126 Z1542 126),(R Z5020 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5587,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,Z7124,(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4583 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1734,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1734,Z1734⟩,⟨Z2633,(R Z5809 u107 107),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z315 7),Z3823,(R Z7270 u52 52),(R u7 Z315 7)⟩,⟨Z1128,(R (R Z4804 u76 76) u107 107),Z1128,Z1128⟩,⟨Z1894,(R Z5276 u106 106),Z1894,Z1894⟩,⟨Z2838,(R Z6394 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4060 u90 90),Z7597,(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,(R Z4927 u106 106),Z1373,Z1373⟩,⟨(R u46 Z2147 46),Z5463,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3118,(R Z6746 u52 52),Z3118,Z3118⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4199,(R (R Z7789 u52 52) u104 104),(R (R Z701 u80 80) u110 110)⟩,⟨Z1574,(R (R Z5067 u20 20) u84 84),Z1574,Z1574⟩,⟨(R Z2425 u45 45),(R Z5623 u107 107),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3385,Z6900,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R Z7147 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z4731,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1764 u106 106),(R (R Z5179 u20 20) u84 84),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,Z5978,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),Z3860,(R (R Z7413 u28 28) u80 80),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z4837 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z1929 46),(R Z5329 u90 90),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6510,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z531,Z4107,(R Z7690 u28 28),Z531⟩,⟨Z1392,Z4952,Z1392,Z1392⟩,⟨Z2242,Z5498,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6791 u52 52) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4278 u90 90) u107 107),(R (R Z7835 u52 52) u104 104),(R u71 Z745 71)⟩,⟨Z1598,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1598,Z1598⟩,⟨(R u46 Z2465 46),(R Z5673 u107 107),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z7049,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4419,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u80 80),(R (R Z5113 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2544 121),Z5746,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3718,Z7206,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z1076,Z1076⟩,⟨Z1819,Z5211,Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),Z6118,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z3977 u20 20) u76 76) u84 84),Z7501,(R u1 Z395 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4871 u76 76) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),(R (R Z5377 u90 90) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6654 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4145 u20 20) u84 84),(R (R Z7739 u28 28) u52 52),Z620⟩,⟨Z1485,(R Z4992 u106 106),Z1485,Z1485⟩,⟨Z2267,(R Z5547 u106 106),Z2267,Z2267⟩,⟨Z3317,Z6856,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z7090 u104 104),(R u65 Z34 65)⟩,⟨Z869,Z4531,Z869,Z869⟩,⟨(R u65 Z1701 65),(R (R Z5132 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2599,(R Z5775 u106 106),Z2599,Z2599⟩⟩,⟨⟨Z291,Z3778,(R Z7248 u28 28),Z291⟩,⟨Z1112,(R (R Z4785 u76 76) u90 90),Z1112,Z1112⟩,⟨Z1858,Z5246,Z1858,Z1858⟩,⟨(R Z2821 u120 120),(R Z6294 u80 80),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z440,(R Z4022 u76 76),(R Z7544 u52 52),Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2049 56),Z5425,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z3059 121),(R Z6733 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4172 u20 20) u84 84),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u46 Z656 46)⟩,⟨Z1554,Z5046,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5599 u107 107),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z7130 u28 28),(R u65 Z66 65)⟩,⟨Z932,(R Z4598 u107 107),Z932,Z932⟩,⟨Z1739,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1739,Z1739⟩,⟨Z2642,Z5841,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z319 71),Z3828,(R Z7278 u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z4812 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1900,Z5297,Z1900,Z1900⟩,⟨Z2864,(R Z6410 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4068,(R Z7603 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨Z1377,Z4936,Z1377,Z1377⟩,⟨(R Z2160 u58 58),(R Z5468 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3123,Z6753,Z3123,Z3123⟩⟩,⟨⟨Z705,Z4231,(R Z7798 u104 104),Z705⟩,⟨Z1582,(R (R Z5072 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u109 Z2430 109),Z5636,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z7155,Z141⟩,⟨Z1032,(R Z4737 u76 76),Z1032,Z1032⟩,⟨Z1771,(R (R Z5185 u20 20) u84 84),Z1771,Z1771⟩,⟨Z2664,Z6002,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z3864,(R Z7435 u80 80),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z4842 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z1939 46),(R Z5336 u90 90),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2939 57),Z6530,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4122 u20 20) u84 84),(R Z7696 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z4959,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2246,Z5508,Z2246,Z2246⟩,⟨Z3246,Z6814,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z751 71),(R Z4311 u90 90),(R Z7849 u52 52),(R u71 Z751 71)⟩,⟨Z1603,(R (R Z5091 u20 20) u84 84),Z1603,Z1603⟩,⟨Z2486,Z5691,Z2486,Z2486⟩,⟨Z3458,(R Z6990 u52 52),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R (R Z6999 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z775,Z4363,Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5098 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z5710 u106 106),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R Z166 u20 20),Z3689,(R (R Z7165 u52 52) u104 104),(R Z166 u20 20)⟩,⟨Z1053,(R Z4747 u76 76),Z1053,Z1053⟩,⟨Z1790,(R Z5193 u90 90),Z1790,Z1790⟩,⟨Z2706,Z6026,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z341 7),Z3881,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u7 Z341 7)⟩,⟨Z1196,(R Z4857 u76 76),Z1196,Z1196⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5346 u90 90),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2951 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z551,(R (R Z4130 u20 20) u84 84),(R Z7713 u104 104),Z551⟩,⟨Z1458,(R Z4969 u106 106),Z1458,Z1458⟩,⟨Z2252,(R Z5522 u106 106),Z2252,Z2252⟩,⟨(R Z3259 u125 125),(R Z6837 u52 52),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7063 u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4431 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R (R Z5755 u106 106) u107 107),Z2556,Z2556⟩⟩,⟨⟨Z247,Z3732,Z7218,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1827,Z5222,Z1827,Z1827⟩,⟨(R Z2766 u125 125),(R Z6150 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z3988 u76 76) u90 90),Z7513,(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),(R Z4893 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),(R (R Z5389 u90 90) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z6686 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7744 u28 28),(R u109 Z629 109)⟩,⟨(R Z1497 u125 125),Z5010,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5567,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7102 u104 104),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R Z4556 u106 106) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1715,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1715,Z1715⟩,⟨Z2610,(R Z5782 u106 106),Z2610,Z2610⟩⟩,⟨⟨Z296,Z3789,Z7257,Z296⟩,⟨Z1119,(R (R Z4793 u76 76) u90 90),Z1119,Z1119⟩,⟨(R Z1866 u104 104),Z5264,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 Z2829 56),Z6350,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z452,(R (R Z4049 u20 20) u84 84),(R Z7590 u28 28),Z452⟩,⟨(R Z1363 u28 28),(R (R Z4919 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2099 57),Z5441,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6739,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4183 u20 20) u84 84),(R Z7771 u104 104),(R u46 Z667 46)⟩,⟨Z1560,(R (R Z5059 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5610 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z7136 u28 28),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),Z4671,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1754,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1754,Z1754⟩,⟨Z2647,Z5852,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R Z7294 u80 80),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z4825 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u109 Z1911 109),(R (R Z5317 u90 90) u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2872 u120 120),(R Z6442 u52 52),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z500,(R Z4083 u106 106),(R Z7641 u52 52),Z500⟩,⟨Z1385,(R (R Z4942 u90 90) u106 106),Z1385,Z1385⟩,⟨Z2204,(R Z5480 u107 107),Z2204,Z2204⟩,⟨(R u126 Z3206 126),Z6760,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4259 u90 90),(R Z7813 u52 52),(R u7 Z716 7)⟩,⟨Z1588,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1588,Z1588⟩,⟨(R Z2452 u107 107),Z5656,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3427,Z6931,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R (R Z7029 u52 52) u104 104),(R u1 Z11 1)⟩,⟨Z782,Z4379,Z782,Z782⟩,⟨Z1634,(R (R Z5104 u20 20) u84 84),Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R Z5715 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3696,(R Z7186 u52 52),(R (R Z191 u76 76) u84 84)⟩,⟨Z1060,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z1060,Z1060⟩,⟨Z1797,(R (R Z5198 u90 90) u106 106),Z1797,Z1797⟩,⟨(R (R Z2718 u84 84) u120 120),Z6074,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),Z3886,(R Z7461 u80 80),(R u71 Z361 71)⟩,⟨Z1210,(R (R Z4862 u76 76) u106 106),Z1210,Z1210⟩,⟨Z1977,(R (R Z5354 u90 90) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6602,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z559,(R (R Z4136 u20 20) u84 84),(R (R Z7725 u52 52) u104 104),Z559⟩,⟨(R (R Z1471 u30 30) u61 61),Z4980,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2256,Z5537,Z2256,Z2256⟩,⟨(R u126 Z3291 126),(R (R Z6843 u28 28) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R Z7075 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4475 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),(R (R Z5123 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5760 u106 106) u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z270,Z3753,(R Z7236 u52 52),Z270⟩,⟨Z1103,(R (R Z4774 u76 76) u106 106),Z1103,Z1103⟩,⟨Z1836,Z5231,Z1836,Z1836⟩,⟨(R Z2771 u125 125),(R Z6174 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3999 u76 76),(R Z7527 u28 28),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),(R Z5402 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z6710 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4161 u20 20) u84 84),(R (R Z7749 u28 28) u104 104),(R u109 Z638 109)⟩,⟨(R u126 Z1535 126),(R Z5016 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2336 109),Z5576,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3328,(R (R Z6876 u52 52) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7118 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4569 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1726,(R (R Z5144 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2625,(R Z5797 u107 107),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z309 7),Z3806,(R Z7263 u52 52),(R u7 Z309 7)⟩,⟨Z1125,(R Z4799 u76 76),Z1125,Z1125⟩,⟨(R Z1870 u104 104),(R Z5272 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2834 56),Z6370,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z460,Z4055,(R Z7594 u28 28),Z460⟩,⟨Z1369,Z4923,Z1369,Z1369⟩,⟨Z2140,Z5452,Z2140,Z2140⟩,⟨Z3115,(R Z6743 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z686,(R (R Z4188 u20 20) u84 84),Z7778,Z686⟩,⟨Z1569,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1569,Z1569⟩,⟨Z2420,(R Z5615 u106 106),Z2420,Z2420⟩,⟨Z3380,Z6897,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3639,Z7141,(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,Z4691,Z961,Z961⟩,⟨Z1761,(R (R Z5174 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2655,Z5954,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R Z7343 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z4831 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1925,(R Z5322 u90 90),Z1925,Z1925⟩,⟨(R Z2876 u120 120),(R Z6494 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z517,(R Z4088 u107 107),(R (R Z7680 u52 52) u104 104),Z517⟩,⟨Z1389,(R Z4947 u90 90),Z1389,Z1389⟩,⟨Z2210,Z5493,Z2210,Z2210⟩,⟨Z3231,(R (R Z6783 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4274 u90 90) u106 106),Z7829,(R u7 Z723 7)⟩,⟨Z1592,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1592,Z1592⟩,⟨Z2459,(R Z5668 u106 106),Z2459,Z2459⟩,⟨Z3437,(R Z6957 u52 52),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z7044,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4399,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,(R (R Z5109 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u121 Z2538 121),Z5737,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R (R Z7197 u80 80) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R (R (R Z4756 u20 20) u76 76) u84 84),Z1073,Z1073⟩,⟨(R Z1816 u107 107),(R Z5207 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6102,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z3974 u76 76),(R (R Z7484 u52 52) u80 80),Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4867 u76 76) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1987 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6634 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4142 u20 20) u84 84),(R Z7734 u28 28),(R Z571 u28 28)⟩,⟨Z1476,Z4985,Z1476,Z1476⟩,⟨Z2261,(R Z5544 u106 106),Z2261,Z2261⟩,⟨(R u126 Z3303 126),Z6849,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R Z7085 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4515 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,(R Z5772 u106 106),Z2590,Z2590⟩⟩,⟨⟨Z288,Z3763,Z7241,Z288⟩,⟨Z1107,(R Z4780 u76 76),Z1107,Z1107⟩,⟨Z1852,Z5240,Z1852,Z1852⟩,⟨(R u126 Z2815 126),(R Z6214 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4011 u76 76) u106 106),(R Z7534 u104 104),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4909 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2042 56),Z5420,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3048 121),(R Z6729 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,(R (R Z4167 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),Z652⟩,⟨(R u126 Z1546 126),(R Z5028 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5588 u106 106),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R Z7126 u52 52),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),(R Z4585 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1735,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1735,Z1735⟩,⟨(R Z2634 u52 52),(R Z5810 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3824,(R Z7273 u104 104),(R u7 Z316 7)⟩,⟨Z1129,(R Z4806 u76 76),Z1129,Z1129⟩,⟨(R Z1895 u45 45),(R Z5283 u107 107),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2851,Z6398,Z2851,Z2851⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4061,Z7598,(R (R Z488 u76 76) u106 106)⟩,⟨Z1374,Z4930,Z1374,Z1374⟩,⟨(R u46 Z2149 46),(R (R Z5464 u106 106) u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3119,Z6747,Z3119,Z3119⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4211,(R Z7792 u52 52),(R (R Z702 u80 80) u110 110)⟩,⟨Z1578,(R (R Z5068 u20 20) u84 84),Z1578,Z1578⟩,⟨Z2426,Z5632,Z2426,Z2426⟩,⟨Z3386,Z6908,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R Z7150 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1765,(R (R Z5181 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2660,Z5986,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z333 71),Z3861,(R (R Z7418 u80 80) u104 104),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z4838 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1931,(R (R Z5330 u90 90) u106 106),Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6514 u104 104),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4115,(R (R Z7692 u28 28) u104 104),(R Z540 u76 76)⟩,⟨Z1393,Z4953,Z1393,Z1393⟩,⟨Z2243,Z5502,Z2243,Z2243⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6804 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4279 u90 90) u107 107),(R Z7838 u52 52),(R u71 Z746 71)⟩,⟨Z1600,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1600,Z1600⟩,⟨(R u46 Z2467 46),(R Z5676 u107 107),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3446,(R Z6980 u52 52),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z7051 u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4422,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1657 u80 80),(R (R Z5114 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2547 121),Z5748,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,Z7208,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R (R Z4761 u20 20) u76 76) u84 84),Z1077,Z1077⟩,⟨Z1820,(R Z5212 u106 106),Z1820,Z1820⟩,⟨Z2757,Z6126,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7502 u28 28),(R u1 Z396 1)⟩,⟨Z1235,(R (R Z4874 u76 76) u107 107),Z1235,Z1235⟩,⟨(R u7 Z1995 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z6666 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4146 u20 20) u84 84),(R Z7740 u28 28),(R Z621 u45 45)⟩,⟨Z1487,(R Z5002 u106 106),Z1487,Z1487⟩,⟨Z2268,(R Z5549 u106 106),Z2268,Z2268⟩,⟨Z3318,(R Z6858 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3569,(R Z7093 u52 52),Z35⟩,⟨Z873,Z4539,Z873,Z873⟩,⟨(R u65 Z1703 65),(R (R Z5134 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z5777 u106 106),Z2602,Z2602⟩⟩,⟨⟨Z292,Z3780,(R Z7250 u28 28),Z292⟩,⟨Z1113,(R (R Z4788 u76 76) u90 90),Z1113,Z1113⟩,⟨Z1859,(R Z5248 u106 106),Z1859,Z1859⟩,⟨Z2825,(R Z6306 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z443,(R Z4027 u76 76),(R Z7568 u28 28),Z443⟩,⟨Z1341,(R (R Z4914 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2052,Z5429,Z2052,Z2052⟩,⟨(R Z3069 u107 107),Z6734,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z657,(R (R Z4174 u20 20) u84 84),(R (R Z7764 u28 28) u52 52),Z657⟩,⟨Z1555,Z5052,Z1555,Z1555⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5603,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R (R Z7132 u28 28) u104 104),(R u65 Z67 65)⟩,⟨Z935,(R Z4614 u107 107),Z935,Z935⟩,⟨Z1741,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1741,Z1741⟩,⟨Z2643,Z5842,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R Z7281 u52 52),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z4813 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u109 Z1902 109),Z5312,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2865,Z6418,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4071,(R Z7607 u104 104),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1378,(R Z4937 u90 90),Z1378,Z1378⟩,⟨Z2194,(R Z5469 u106 106),Z2194,Z2194⟩,⟨(R u126 Z3200 126),(R Z6754 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4239,Z7799,(R u7 Z707 7)⟩,⟨Z1583,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1583,Z1583⟩,⟨(R u109 Z2431 109),Z5637,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3415,(R Z6922 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z156,Z3661,(R Z7156 u52 52),Z156⟩,⟨Z1044,(R Z4739 u76 76),Z1044,Z1044⟩,⟨Z1773,(R (R Z5186 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2665,Z6006,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z3866,(R (R Z7442 u52 52) u80 80),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z4847 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z1942 46),(R Z5339 u90 90),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2941 57),(R Z6538 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4124 u20 20) u84 84),Z7701,(R Z545 u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z4960,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2248,Z5510,Z2248,Z2248⟩,⟨Z3247,(R Z6827 u52 52),Z3247,Z3247⟩⟩,⟨⟨Z764,Z4322,(R Z7851 u52 52),Z764⟩,⟨Z1604,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1604,Z1604⟩,⟨(R (R Z2501 u104 104) u110 110),Z5696,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3469,(R Z6993 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z7005,(R u1 Z6 1)⟩,⟨Z777,Z4371,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5101 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z5711 u106 106),Z2507,Z2507⟩⟩,⟨⟨Z180,Z3690,(R Z7168 u52 52),Z180⟩,⟨Z1054,(R Z4749 u76 76),Z1054,Z1054⟩,⟨Z1791,(R Z5194 u90 90),Z1791,Z1791⟩,⟨(R (R Z2714 u84 84) u120 120),Z6030,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z3882,(R (R Z7449 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R Z4858 u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5350 u90 90),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2952 121),(R Z6582 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z553,(R (R Z4131 u20 20) u84 84),(R Z7716 u52 52),Z553⟩,⟨Z1461,Z4972,Z1461,Z1461⟩,⟨Z2253,(R Z5523 u107 107),Z2253,Z2253⟩,⟨(R Z3260 u125 125),(R Z6839 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3530,(R Z7071 u80 80),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4434 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1668 1),(R (R Z5120 u20 20) u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R (R Z5756 u106 106) u107 107),Z2560,Z2560⟩⟩,⟨⟨Z267,Z3749,Z7220,Z267⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4767 u20 20) u76 76) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1829,Z5224,Z1829,Z1829⟩,⟨(R Z2767 u125 125),Z6154,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3990 u76 76),(R Z7520 u52 52),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z4896 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),(R Z5397 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R Z6694 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z631,(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7745 u28 28),Z631⟩,⟨(R Z1498 u125 125),(R (R Z5012 u106 106) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5568,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,Z7103,(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z4563 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1720,(R (R Z5141 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2611,(R Z5784 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z3801,Z7258,(R u7 Z305 7)⟩,⟨Z1121,(R (R Z4794 u76 76) u90 90),Z1121,Z1121⟩,⟨(R Z1867 u104 104),Z5267,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2830 56),Z6354,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z453,(R (R Z4050 u20 20) u84 84),(R Z7591 u28 28),Z453⟩,⟨(R Z1364 u28 28),(R (R Z4920 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2105 u45 45),Z5442,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6740,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4185 u20 20) u84 84),Z7772,(R u46 Z670 46)⟩,⟨Z1564,(R (R Z5060 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u46 (R Z2370 u45 45) 46),(R Z5611 u106 106),(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3373,Z6894,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7137,Z87⟩,⟨Z943,Z4679,Z943,Z943⟩,⟨Z1757,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1757,Z1757⟩,⟨Z2649,Z5864,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z326 71),Z3837,(R (R Z7297 u28 28) u80 80),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z4827 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u109 Z1914 109),(R (R Z5318 u90 90) u107 107),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2873 u120 120),Z6446,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z503,(R Z4084 u106 106),(R Z7648 u28 28),Z503⟩,⟨Z1386,(R (R Z4943 u90 90) u107 107),Z1386,Z1386⟩,⟨Z2206,Z5488,Z2206,Z2206⟩,⟨(R u126 Z3208 126),(R Z6762 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4260 u90 90),(R Z7823 u104 104),(R u7 Z719 7)⟩,⟨Z1589,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1589,Z1589⟩,⟨Z2454,Z5661,Z2454,Z2454⟩,⟨Z3428,(R Z6937 u80 80),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7037,(R u1 Z12 1)⟩,⟨Z783,Z4380,Z783,Z783⟩,⟨Z1637,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z5716 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3703,(R Z7189 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨Z1067,(R (R (R Z4753 u20 20) u76 76) u84 84),Z1067,Z1067⟩,⟨(R Z1813 u107 107),(R Z5202 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,(R Z6082 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),(R Z3895 u76 76),(R (R Z7463 u80 80) u104 104),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z4863 u76 76) u106 106),Z1222,Z1222⟩,⟨(R u7 Z1981 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z6610 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z561,(R (R Z4138 u20 20) u84 84),(R Z7728 u52 52),Z561⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4981 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2257,Z5538,Z2257,Z2257⟩,⟨(R u126 Z3293 126),(R Z6844 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R (R Z7077 u80 80) u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R (R Z5125 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5768 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z271,Z3754,Z7237,Z271⟩,⟨Z1104,(R (R Z4775 u76 76) u107 107),Z1104,Z1104⟩,⟨Z1846,Z5233,Z1846,Z1846⟩,⟨(R u126 Z2803 126),Z6178,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4002 u76 76),(R (R Z7529 u28 28) u52 52),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z4906 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2024 u104 104),(R Z5407 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z6713,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4162 u20 20) u84 84),(R Z7750 u28 28),(R u109 Z641 109)⟩,⟨(R u126 Z1536 126),(R Z5017 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u109 Z2339 109),Z5583,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3333,(R Z6879 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7119,(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4573 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1729,(R (R Z5146 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2629,(R Z5800 u107 107),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z312 7),Z3809,Z7265,(R u7 Z312 7)⟩,⟨Z1126,(R Z4800 u76 76),Z1126,Z1126⟩,⟨Z1871,(R Z5273 u106 106),Z1871,Z1871⟩,⟨Z2836,Z6374,Z2836,Z2836⟩⟩,⟨⟨Z462,(R Z4058 u90 90),(R (R Z7595 u28 28) u52 52),Z462⟩,⟨Z1370,Z4924,Z1370,Z1370⟩,⟨(R u46 Z2141 46),(R Z5454 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3116,Z6744,Z3116,Z3116⟩⟩,⟨⟨Z695,(R Z4191 u90 90),(R Z7780 u52 52),Z695⟩,⟨Z1571,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1571,Z1571⟩,⟨(R Z2422 u45 45),(R Z5616 u106 106),(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3382,Z6898,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R Z7143 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),Z4715,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1762 u106 106),(R (R Z5176 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2656,Z5958,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z330 71),Z3858,(R (R Z7360 u28 28) u52 52),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z4832 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z1926 46),(R Z5326 u90 90),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2877,Z6502,Z2877,Z2877⟩⟩,⟨⟨Z518,Z4095,(R Z7688 u28 28),Z518⟩,⟨Z1390,(R Z4950 u90 90),Z1390,Z1390⟩,⟨Z2212,Z5494,Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6786 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4275 u90 90) u106 106),(R Z7832 u52 52),(R u7 Z725 7)⟩,⟨Z1594,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1594,Z1594⟩,⟨Z2461,(R Z5670 u106 106),Z2461,Z2461⟩,⟨Z3441,(R Z6961 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,Z7046,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4407,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1653 u80 80),(R (R Z5110 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2541 121),Z5741,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,(R Z7198 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R (R (R Z4757 u20 20) u76 76) u84 84),Z1074,Z1074⟩,⟨(R Z1817 u107 107),Z5208,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6110 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3975 u76 76),(R Z7485 u80 80),(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R (R Z4869 u76 76) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1990 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6646 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R (R Z4143 u20 20) u84 84),(R (R Z7736 u28 28) u104 104),Z599⟩,⟨Z1481,Z4986,Z1481,Z1481⟩,⟨Z2262,(R Z5545 u106 106),Z2262,Z2262⟩,⟨(R u126 Z3306 126),Z6852,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7086,(R u65 Z32 65)⟩,⟨Z859,(R Z4518 u107 107),Z859,Z859⟩,⟨(R u65 Z1698 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R Z5773 u106 106),Z2596,Z2596⟩⟩,⟨⟨Z289,Z3775,(R Z7243 u104 104),Z289⟩,⟨Z1108,(R Z4782 u76 76),Z1108,Z1108⟩,⟨Z1853,Z5242,Z1853,Z1853⟩,⟨(R u126 Z2816 126),Z6218,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4012 u76 76) u106 106),Z7535,(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4910 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2044 56),(R Z5421 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3055 121),Z6731,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z653,(R (R Z4170 u20 20) u84 84),(R (R Z7757 u28 28) u52 52),Z653⟩,⟨(R Z1547 u90 90),Z5037,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5589 u107 107),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3341,(R Z6886 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R Z7128 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4587 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1737,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1737,Z1737⟩,⟨(R Z2635 u52 52),Z5838,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3826,Z7274,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z4807 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1897 u45 45),Z5293,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2862,Z6402,Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4064,(R Z7600 u104 104),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1375,Z4932,Z1375,Z1375⟩,⟨Z2151,(R Z5466 u106 106),Z2151,Z2151⟩,⟨Z3120,Z6750,Z3120,Z3120⟩⟩,⟨⟨(R Z703 u110 110),(R Z4215 u106 106),Z7793,(R Z703 u110 110)⟩,⟨Z1580,(R (R Z5069 u20 20) u84 84),Z1580,Z1580⟩,⟨(R Z2427 u45 45),Z5633,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3388,(R Z6912 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R Z7153 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z4734 u76 76),Z969,Z969⟩,⟨Z1767,(R (R Z5182 u20 20) u84 84),Z1767,Z1767⟩,⟨Z2661,(R Z5990 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z334,Z3862,(R Z7433 u80 80),Z334⟩,⟨(R u71 Z1171 71),(R (R Z4839 u76 76) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z1935 46),(R Z5333 u90 90),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6518,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4119,(R Z7693 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1427,Z4955,Z1427,Z1427⟩,⟨Z2244,Z5504,Z2244,Z2244⟩,⟨Z3243,(R Z6808 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u71 Z748 71),(R Z4291 u90 90),(R (R Z7844 u52 52) u104 104),(R u71 Z748 71)⟩,⟨Z1601,(R (R Z5088 u20 20) u84 84),Z1601,Z1601⟩,⟨(R u46 Z2469 46),(R Z5678 u107 107),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3447,(R Z6982 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R Z7058 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4423,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1658 u80 80),(R (R Z5115 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2548 121),Z5749,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3725,(R Z7210 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R (R Z4762 u20 20) u76 76) u84 84),Z1079,Z1079⟩,⟨Z1822,Z5215,Z1822,Z1822⟩,⟨Z2758,(R Z6130 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7503,(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z4875 u76 76) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),(R (R Z5381 u90 90) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),Z6670,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4147 u20 20) u84 84),(R Z7741 u28 28),(R Z625 u45 45)⟩,⟨Z1490,Z5005,Z1490,Z1490⟩,⟨Z2285,(R Z5550 u106 106),Z2285,Z2285⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R Z7097 u28 28),(R u1 Z36 1)⟩,⟨Z881,Z4547,Z881,Z881⟩,⟨(R u65 Z1704 65),(R (R Z5136 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z5778 u106 106),Z2605,Z2605⟩⟩,⟨⟨Z293,Z3782,(R (R Z7252 u28 28) u104 104),Z293⟩,⟨Z1114,(R (R (R Z4789 u76 76) u90 90) u106 106),Z1114,Z1114⟩,⟨Z1860,(R Z5249 u107 107),Z1860,Z1860⟩,⟨(R u56 Z2826 56),(R (R Z6310 u28 28) u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z444,(R Z4030 u76 76),(R Z7578 u28 28),Z444⟩,⟨Z1355,(R (R Z4915 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2083,Z5432,Z2083,Z2083⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4175 u20 20) u84 84),(R (R Z7766 u28 28) u52 52),(R u46 Z659 46)⟩,⟨Z1556,Z5056,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5604,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3355,Z6890,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R Z7133 u28 28),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4618 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1744,Z1744⟩,⟨Z2644,Z5843,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R (R Z7285 u52 52) u104 104),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z4816 u76 76) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1903,(R Z5313 u90 90),Z1903,Z1903⟩,⟨Z2866,Z6422,Z2866,Z2866⟩⟩,⟨⟨Z493,Z4079,(R Z7613 u104 104),Z493⟩,⟨Z1379,(R Z4938 u90 90),Z1379,Z1379⟩,⟨Z2196,(R Z5471 u106 106),Z2196,Z2196⟩,⟨(R u126 Z3201 126),Z6756,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4247,(R Z7801 u52 52),(R u7 Z710 7)⟩,⟨Z1584,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1584,Z1584⟩,⟨Z2437,Z5652,Z2437,Z2437⟩,⟨Z3417,Z6923,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3663,(R Z7158 u104 104),(R Z162 u20 20)⟩,⟨Z1046,(R (R Z4741 u76 76) u106 106),Z1046,Z1046⟩,⟨Z1782,(R (R Z5188 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2694,(R Z6010 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z338 7),Z3868,(R (R Z7444 u28 28) u80 80),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z4849 u76 76) u106 106),Z1182,Z1182⟩,⟨Z1957,(R Z5341 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6542 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z547,(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7703 u52 52),Z547⟩,⟨(R (R Z1445 u76 76) u84 84),Z4965,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2249,(R Z5511 u106 106),Z2249,Z2249⟩,⟨Z3255,Z6828,Z3255,Z3255⟩⟩,⟨⟨Z770,(R Z4332 u106 106),Z770,Z770⟩,⟨Z1605,(R (R Z5095 u20 20) u84 84),Z1605,Z1605⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z5698,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3470,(R Z6994 u28 28),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38228 ok38228)
