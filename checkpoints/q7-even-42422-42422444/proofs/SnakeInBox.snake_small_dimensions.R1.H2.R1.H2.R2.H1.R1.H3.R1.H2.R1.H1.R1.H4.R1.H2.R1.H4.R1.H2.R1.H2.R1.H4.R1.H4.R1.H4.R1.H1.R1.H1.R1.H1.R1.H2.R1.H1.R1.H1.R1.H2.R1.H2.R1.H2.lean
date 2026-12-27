import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27304 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060139019) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 12482723880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412128261) (lf 108860778528776) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143526567) (lf 7453376415266868084784) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 109955995058183) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 864793387331960886) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 107761535320076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1859763)) (node (node (lf 14027202705) (lf 15033171979) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 112163071557696) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 12349259798) (lf 1745107) (lf 1745107)) (lf 3244303)) (node (node (lf 828750302635278472) (lf 774704901438930972) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559213) (lf 8634085152666482901082) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 8560181050895361425440) (lf 15101321375) (lf 15101321375)) (lf 3473729))) (node (node (node (lf 1335435) (lf 1008889888475185176) (lf 1335435) (lf 1335435)) (node (lf 123708011454609) (lf 1008926169741606952) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027628456416746422278) (lf 6272568601973985820684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930565173291) (lf 1044946176573243466) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 95118293049477) (lf 136347495350279) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 1008918473160097846) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 7305604288900155785236) (lf 112713566560397) (lf 112713566560397)) (lf 1007707)) (node (node (lf 1946361877) (lf 7084252369413516525592) (lf 1946361877) (lf 1946361877)) (node (lf 106114751766673) (lf 9150639008433912496192) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531274456545656852) (lf 6272631660065350516762) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3244315)) (node (node (lf 8043618172539877081226) (lf 1053928081825644572) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 936839990213214246) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401323032608) (lf 96768029491236) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 981870490002604060) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 6272613637970259607564) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 127556503011396) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 1053952273028038728) (lf 1433745) (lf 1433745)) (node (lf 59926672416805) (lf 1117015860944044086) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448519) (lf 7231871355800711905300) (lf 14027448519) (lf 14027448519)) (lf 17181687998)) (node (node (lf 954848893111279762) (lf 102264782405656) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 20669939732) (lf 128656283091016) (lf 20669939732) (lf 20669939732)) (node (lf 51133398212635) (lf 104463939911706) (lf 51133398212635) (lf 51133398212635)) (lf 3162411)) (node (node (lf 103914654638221) (lf 7822320292945868685340) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 7674512142180183867400) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 8560081975002093977638) (lf 1859779) (lf 1859779)) (lf 3359079))) (node (node (node (lf 1122439) (lf 128652189450280) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 8265096202707324796972) (lf 30239724199971) (lf 30239724199971)) (node (lf 1044949476249747592) (lf 828755799320117260) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 131407411994799)) (node (node (lf 5435957261) (lf 981901276328181844) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 116560715481146) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 108861583835156) (lf 123709085573325) (lf 123709085573325)) (lf 3350935)) (node (node (lf 13745439023113) (lf 8634085116382599184408) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 9150621000632472748108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 828759099197227040) (lf 6241869901) (lf 6241869901)) (lf 3522869)) (node (node (lf 10805829783) (lf 119857237147676) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 828753600028393480) (lf 5033746499) (lf 5033746499)) (node (lf 129757943185572) (lf 96768432144426) (lf 129757943185572) (lf 129757943185572)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 702645114081869848) (lf 286739) (lf 286739)) (node (lf 106113677910169) (lf 1053947873035026472) (lf 106113677910169) (lf 106113677910169)) (node (lf 13758931139) (lf 127552476479496) (lf 13758931139) (lf 13758931139)) (node (lf 1071983720075411622) (lf 114361021104176) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 112155286749195) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331913224) (lf 1053944574500094006) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 42336231399437) (lf 122055186694156) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447)) (node (node (lf 5570256915) (lf 1117015860944044043) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 8634031095177303195712) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 108861718052886) (lf 1794259) (lf 1794259)) (lf 3195157)) (node (node (lf 85231410240267290920763402) (lf 8043555121041219354652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 128657491050586) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 828753601907441700) (lf 1827035) (lf 1827035)) (lf 3178821))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 15033172008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893165251) (lf 6125012663782550487052) (lf 13893165251) (lf 13893165251)) (node (lf 109412288167125515646877738) (lf 15570763880) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 6346382602072256233604) (lf 1008908580441292858) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 981901273039798326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 6272613642368306118676) (lf 130305886822541) (lf 130305886822541)) (lf 893021)) (node (node (lf 5704491029) (lf 9150287705672744402968) (lf 5704491029) (lf 5704491029)) (node (lf 864788446912544912) (lf 8265060189303468556360) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112082825364) (lf 7305658335394219212826) (lf 117112082825364) (lf 117112082825364)) (lf 3490077)) (node (node (lf 15944730714125) (lf 8264979100320919928860) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 5460866824533992112136) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 12349374500) (lf 141302345375905) (lf 141302345375905)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 1053928084040663068) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 8633941012189639344172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 7305631306099873546252) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 8781587036667273412678) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695883) (lf 13422911560) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786292772) (lf 15704342582) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972619) (lf 828755799856988180) (lf 14966972619) (lf 14966972619)) (lf 2105569)) (node (node (lf 1237015) (lf 9150449835259330035736) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 8265096220299510841420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 108861986488346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326251)) (node (node (lf 846763051944411276) (lf 7822338307344378200092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197695665) (lf 8191029983444245594120) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 1044936279760633894) (lf 15504007331) (lf 15504007331)) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 136348502523944) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035923583015338118) (lf 8265123224305089069100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 8781415867995595816972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040911023)) (node (node (lf 3288604689) (lf 14228217940) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 9150566947541339553850) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 7305604289999667413014) (lf 123709085556881) (lf 123709085556881)) (lf 3383707)) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 8265123246295321624660) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 891813892027105312) (lf 6510321693) (lf 6510321693)) (lf 3473719)) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 93467615510536) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 108863060230186) (lf 1892455) (lf 1892455)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 837753102634795032) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 13690830888) (lf 106113677893785) (lf 106113677893785)) (node (lf 14295834821) (lf 6272559594774731063308) (lf 14295834821) (lf 14295834821)) (node (lf 66527500509225) (lf 909834889216999492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217805837) (lf 116557561364534) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 12885426230) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 828744804740546580) (lf 59928820162573) (lf 59928820162573)) (lf 206716307161192)) (node (node (lf 14161191059) (lf 1117019159478976519) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8634058116775067467840) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 6051252716781923729434) (lf 14698569875) (lf 14698569875)) (lf 3211543)) (node (node (lf 102814874558611) (lf 837755296490635292) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148511) (lf 128657893703776) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 8560036937906308562980) (lf 1827023) (lf 1827023)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 774704907143184412) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 16643981352) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 7010456379322219577356) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 7674737351848366751806) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 1116994971229945914) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 14227767350) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 7231844334202947633172) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1941693)) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 450611) (lf 116561655005256) (lf 450611) (lf 450611)) (node (lf 14161600663) (lf 93468823470106) (lf 14161600663) (lf 14161600663)) (lf 3277089)) (node (node (lf 10478164980977407000588) (lf 7527136358968959959068) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 5682263782215928414216) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564843680) (lf 7674737337554715590692) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162463))) (node (node (node (lf 13221666949) (lf 3624206347) (lf 13221666949) (lf 13221666949)) (node (lf 2751766533) (lf 109962706092076) (lf 2751766533) (lf 2751766533)) (node (lf 128107132035269) (lf 828752500785184780) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 122059750096976) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433759) (lf 981896878281670732) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 105565599039546) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 936849887495585812) (lf 16040845519) (lf 16040845519)) (lf 17248821441)) (node (node (lf 10256524826167014998022) (lf 112160387203096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12886417560) (lf 8265123241897275113548) (lf 12886417560) (lf 12886417560)) (node (lf 122610245001371) (lf 7305649331493499338784) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 4228128799) (lf 9150503880653881835548) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 87970057289736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638225093) (lf 108862791794726) (lf 15638225093) (lf 15638225093)) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 981879286095626284) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 8634085127377715462188) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 855785093665898508) (lf 129207314784459) (lf 129207314784459)) (lf 974931)) (node (node (lf 10805715085) (lf 14630469643) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (node (lf 941365585509941392) (lf 87970996813846) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 101715094462601) (lf 864776894657396764) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844221098) (lf 8486511196778003169364) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 7674701306558673305632) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 14966841503) (lf 136349911810076) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 891813890416492552) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 936849889374634032) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 954846692946640920) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 1035944469373550632) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931077) (lf 7305577262904345001996) (lf 13758931077) (lf 13758931077)) (node (lf 16712016073) (lf 13289062470) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321394720901) (lf 128652189450294) (lf 86321394720901) (lf 86321394720901)) (node (lf 102815948431523) (lf 13422362678) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 6272586620770541846548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17181909224)) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531274456545771588) (lf 7010483408616565243930) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3326231)) (node (node (lf 6862900449933387776138) (lf 954848888547098652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 136354877866086) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348688) (lf 93469494558756) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 864776899690758172) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 11543167020) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 84671790792716) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458690250) (lf 108864805060676) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1053962166686400566) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 6493992585651732906004) (lf 6376005711) (lf 6376005711)) (lf 17248805055)) (node (node (lf 117108257235077) (lf 981868287690719256) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 14094483606) (lf 855785094605422618) (lf 14094483606) (lf 14094483606)) (lf 3309861)) (node (node (lf 86322065875085) (lf 8633941003393546321948) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 6493920521460625080328) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 130852890460196) (lf 6913024067) (lf 6913024067)) (lf 3440993))) (node (node (node (lf 73735) (lf 116557561364520) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 8633995055385167888428) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747652) (lf 6272640659568023879692) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 127558247841886) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1053954472319729740) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 7453367392674450538516) (lf 53331750395977) (lf 53331750395977)) (lf 3252619)) (node (node (lf 10671562903) (lf 9150539907251877609496) (lf 10671562903) (lf 10671562903)) (node (lf 136352328261784) (lf 8634085144969901506636) (lf 136352328261784) (lf 136352328261784)) (node (lf 122060489179290) (lf 7674593220167616217120) (lf 122060489179290) (lf 122060489179290)) (lf 3391797)) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 7010501413119470108680) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906709669) (lf 8781587019075087368230) (lf 15906709669) (lf 15906709669)) (lf 3506547))) (node (node (node (lf 900803497552822404) (lf 11543863340) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727649128487) (lf 9150620983040286703660) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 936849886958714892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811091)) (node (node (lf 11879456905) (lf 1117012562409111563) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 7305676347593705472022) (lf 1728595) (lf 1728595)) (lf 3260685)) (node (node (lf 6789122479188201341064) (lf 1008892084880736284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 126458065109076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 107762877497376) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 53328528777241) (lf 102258474139688) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336097181763) (lf 1044936277747367944) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608643271) (lf 104465416306736) (lf 128108608643271) (lf 128108608643271)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 112159246352395) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 1116994970222805032) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953832472922519257092) (lf 111059801817096) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071984270166999238) (lf 7674737344151785357360) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 352267) (lf 109960223064118) (lf 352267) (lf 352267)) (node (lf 57727649128457) (lf 954865381221548086) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 7674737324360576057356) (lf 1679437) (lf 1679437)) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 15033524320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 9150503900445091135552) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 104463671476246) (lf 14698586323) (lf 14698586323)) (lf 3260687)) (node (node (lf 828750302635262088) (lf 7084324429206577840156) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559197) (lf 123159932829786) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 114359947362336) (lf 15101321423) (lf 15101321423)) (lf 3506497))) (node (node (node (lf 1597579) (lf 1035911486239457304) (lf 1597579) (lf 1597579)) (node (lf 7084274890716363292816) (lf 1053962166686400552) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027736546106338197510) (lf 7305586270103599759372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930564976683) (lf 13960151120) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112710479093893) (lf 136347495350283) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 1053954470104891446) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323589) (lf 84672327663636) (lf 130306155323589) (lf 130306155323589)) (lf 1007675)) (node (node (lf 46731190542357) (lf 8486204919017992585240) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 136352327729216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 6493992588950267789338) (lf 117112149942421) (lf 117112149942421)) (lf 3375389)) (node (node (lf 1286173) (lf 10469425180) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1507451) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 8560081973902582349860) (lf 141302345490641) (lf 141302345490641)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 1008892087498440732) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 9150422824656682041388) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 828750301761896460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 111063962566726) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 13422362631) (lf 1695889) (lf 1695889)) (node (lf 59926672416781) (lf 1053968763756265526) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966989007) (lf 7305658332095684329492) (lf 14966989007) (lf 14966989007)) (lf 140753462083774)) (node (node (lf 954846693886673028) (lf 9150422813661565763608) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328146415636) (lf 9150639012831959007304) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232909905947) (lf 7305793443383040573466) (lf 52232909905947) (lf 52232909905947)) (lf 3195179)) (node (node (lf 720662262378037388) (lf 8043681221830785957916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557171361) (lf 81372987424776) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859747) (lf 891813892429758502) (lf 1859747) (lf 1859747)) (lf 3457383))) (node (node (node (lf 1237127) (lf 1105960) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 8634031084182186917932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 7010528436916257636364) (lf 1663051) (lf 1663051)) (lf 16040943823)) (node (node (lf 2214731785) (lf 1053958870366240852) (lf 2214731785) (lf 2214731785)) (node (lf 6936768500368374268044) (lf 8265123232001670463546) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 7674755343157132083220) (lf 123709085573321) (lf 123709085573321)) (lf 3449251)) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104749883086422042) (lf 128656551526476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 7305703374689027883040) (lf 6241869853) (lf 6241869853)) (lf 3359031)) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 7305658325498614562824) (lf 13356277955) (lf 13356277955)) (node (lf 127558517031076) (lf 12349423658) (lf 127558517031076) (lf 127558517031076)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943735320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 12885426216) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295802051) (lf 5534689831825006821388) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 122057602613296) (lf 1908841) (lf 1908841))) (node (node (lf 1400971) (lf 112159514787894) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 12482723894) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 130851279847436) (lf 59928551710733) (lf 59928551710733)) (lf 7986798647)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 8191246163922941165590) (lf 1728707) (lf 1728707)) (lf 3227925)) (node (node (lf 85232590831888008332066826) (lf 8633850931400998748188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 9150639022727563657306) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 7010510435711887654948) (lf 14967070879) (lf 14967070879)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 85770966990876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624741008) (lf 15435874344) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503777987) (lf 6272586616372495335436) (lf 15503777987) (lf 15503777987)) (node (lf 131407546245323) (lf 7305793463174249873470) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7526974222789667537028) (lf 12482723847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695816810634) (lf 1008922871206674486) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062963875027697860) (lf 6493974571253223391252) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 208915397443676)) (node (node (lf 5704425477) (lf 1053925882802274328) (lf 5704425477) (lf 5704425477)) (node (lf 105564995960976) (lf 8633995070778330677320) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295793812) (lf 6494019610548032061466) (lf 14295793812) (lf 14295793812)) (lf 3522845)) (node (node (lf 18143888187405) (lf 8633913981795782049820) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 5682227753418909384712) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668560) (lf 1044936279626416164) (lf 140752589668560) (lf 140752589668560)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 7674566187574735667212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194860736556) (lf 122059079008326) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1302663) (lf 1117002666804314119) (lf 1302663) (lf 1302663)) (node (lf 11068532857727317475340) (lf 1117021358502264886) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 93468420816916) (lf 16040714443) (lf 16040714443)) (lf 2105537)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 8634031101774372962380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 111061009776666) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3440941)) (node (node (lf 846764701413179532) (lf 8265060165114212745244) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197695649) (lf 5903651732698609958920) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442819) (lf 7305793449980110340134) (lf 15772442819) (lf 15772442819)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 136348770959400) (lf 40134926082057) (lf 40134926082057)) (node (lf 126455045701766) (lf 8634058105779951190060) (lf 126455045701766) (lf 126455045701766)) (node (lf 129206509478091) (lf 828759097855049740) (lf 129206509478091) (lf 129206509478091)) (lf 1076488969238724782)) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 5436088337) (lf 5436088337)) (node (lf 8707709974640019669132) (lf 123157785346106) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 828750302432985110) (lf 123709085524113) (lf 123709085524113)) (lf 3178761)) (node (node (lf 84122774184073) (lf 9150638986443679940632) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 8634058127770183745620) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 936849888300892192) (lf 6241820749) (lf 6241820749)) (lf 3522871)) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 828759097586614280) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 114360618450986) (lf 61029942616135) (lf 61029942616135)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 837753102903230488) (lf 1335429) (lf 1335429)) (node (lf 123705863938201) (lf 1117004865827602472) (lf 123705863938201) (lf 123705863938201)) (node (lf 13490495621) (lf 828743704692031500) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 936856486981271620) (lf 16712016103) (lf 16712016103))) (node (node (lf 80999653353768227677749252) (lf 119856096297014) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 981894675969933366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 82473304375316) (lf 59928551661581) (lf 59928551661581)) (lf 25233924214)) (node (node (lf 10403111059) (lf 15704342539) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 119859653066816) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 6125039693076896153626) (lf 1744981) (lf 1744981)) (lf 3227927)) (node (node (lf 120407060603027) (lf 864776894657511452) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 9150639026026098540640) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826975) (lf 828755800930730020) (lf 1826975) (lf 1826975)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 85771235541020) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 900814488306368556) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 7231817308207136849932) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 108864402407486) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385035) (lf 1116994971498381370) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 1117009263874179126) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027648652) (lf 7305631310497920057364) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17181802684)) (node (node (lf 117108525670547) (lf 864774695634255896) (lf 117108525670547) (lf 117108525670547)) (node (lf 483379) (lf 9150539933640156676168) (lf 483379) (lf 483379)) (node (lf 14966907031) (lf 8191120065332397817882) (lf 14966907031) (lf 14966907031)) (lf 3195173)) (node (node (lf 10478164982626875768844) (lf 8043645193033766928412) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421857) (lf 5903624711100845686792) (lf 106115691421857) (lf 106115691421857)) (node (lf 140752589553824) (lf 108862657576996) (lf 140752589553824) (lf 140752589553824)) (lf 3244383))) (node (node (node (lf 13221798021) (lf 9328574504) (lf 13221798021) (lf 13221798021)) (node (lf 10773096719422698307588) (lf 9150485875051465343020) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912455598217) (lf 7010501415318493364236) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941709) (lf 127557308317776) (lf 1941709) (lf 1941709))) (node (node (lf 1695903) (lf 1008918475777507404) (lf 1695903) (lf 1695903)) (node (lf 103915460059301) (lf 109963645616186) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 12349243412) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 10256632915856673923078) (lf 9150503878454858579992) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16644571321) (lf 8634058123372137234508) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 90170691190816) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 6375612447) (lf 8043735265026314502172) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 6125057697579801018376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638225061) (lf 8560181054193896308774) (lf 15638225061) (lf 15638225061)) (lf 3359091))) (node (node (node (lf 684626317392527492) (lf 1008900883591462956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461699) (lf 882806691430170636) (lf 129206509461699) (lf 129206509461699)) (lf 974899)) (node (node (lf 11879456909) (lf 14630871130) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 9150639005135377612858) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 6272631657866327261206) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178765)) (node (node (lf 101715631349909) (lf 918820090991149084) (lf 101715631349909) (lf 101715631349909)) (node (lf 855787295844221082) (lf 8634085149367948017748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034719) (lf 104464342564896) (lf 53332690034719) (lf 53332690034719)) (lf 3506491)) (node (node (lf 1318945) (lf 1053936877918584872) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 909828288926007304) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 12349472816) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 954846693215076376) (lf 1335431) (lf 1335431)) (node (lf 106113677861009) (lf 1053958868151468072) (lf 106113677861009) (lf 106113677861009)) (node (lf 14295801989) (lf 7453151215494289850380) (lf 14295801989) (lf 14295801989)) (node (lf 136355080093896) (lf 1044943977549987910) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293082253) (lf 1105974) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 1117002666804314166) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939109294114897932) (lf 828747003763834900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17181909176)) (node (node (lf 7748434236364146507923) (lf 16643981323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 9150593972437638709312) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531274456545771540) (lf 7231844337501482516506) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3490073)) (node (node (lf 8043492070650799079562) (lf 981870486713974812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 136355146301546) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348640) (lf 828759099465662500) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 918820095219302428) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1116987273641377836) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 8781343810401557757964) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690218) (lf 8191246189211708604484) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 12885426187) (lf 1187979) (lf 1187979)) (node (lf 59926403964965) (lf 14630469686) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 90169885884436) (lf 5302214727) (lf 5302214727)) (lf 16040845503)) (node (node (lf 117108525670533) (lf 1008889885857595416) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 9150566955237920948296) (lf 12550824083) (lf 12550824083)) (node (lf 14899789974) (lf 891813891624452122) (lf 14899789974) (lf 14899789974)) (lf 3162407)) (node (node (lf 103914386186389) (lf 105563585773596) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 828743704423596040) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 828759099599880230) (lf 6913024035) (lf 6913024035)) (lf 3490145))) (node (node (node (lf 188423) (lf 119856096297000) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 112161729380396) (lf 30239321546787) (lf 30239321546787)) (node (lf 936859236700815496) (lf 828753600296828940) (lf 936859236700815496) (lf 936859236700815496)) (lf 1648378493627121710)) (node (node (lf 1140957193) (lf 13691314252) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511117) (lf 9150503897146556252218) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388905489) (lf 7674728321559367811092) (lf 44535388905489) (lf 44535388905489)) (lf 3260675)) (node (node (lf 711652314142883974) (lf 8486484142194890063896) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 91270202834976) (lf 120410617757850) (lf 120410617757850)) (lf 3424565)) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 90169080578056) (lf 1597507) (lf 1597507)) (node (lf 15637979301) (lf 122056931524646) (lf 15637979301) (lf 15637979301)) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 1116987274916986924) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112241161) (lf 128654404042796) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 12349177868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987)) (node (node (lf 14026940553) (lf 1117012563684425818) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 7822338327135587500096) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 96767089967126) (lf 6107603027) (lf 6107603027)) (lf 3293453)) (node (node (lf 720660063086346376) (lf 1053928081825529884) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559227) (lf 128657088397396) (lf 12953559227) (lf 12953559227)) (node (lf 15101321435) (lf 7453376406470775062560) (lf 15101321435) (lf 15101321435)) (lf 3375425)) (node (node (lf 53330676293661) (lf 442408) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734143692867) (lf 1071957875511640072) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777095) (lf 7305793455477668479024) (lf 131407277777095) (lf 131407277777095)) (lf 3539325))))) (node (node (node (node (node (lf 286727) (lf 123154362793995) (lf 286727) (lf 286727)) (node (lf 106113677910173) (lf 954868679756480552) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490495683) (lf 114358336749576) (lf 13490495683) (lf 13490495683)) (node (lf 1071984270166999206) (lf 108863462883376) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 614411) (lf 109955995058187) (lf 614411) (lf 614411)) (node (lf 10920940892388331929636) (lf 981886979388424246) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921925) (lf 108861046964236) (lf 44535388921925) (lf 44535388921925)) (lf 15168323762)) (node (node (lf 1543675923) (lf 1117015860944044039) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8043735284817523802176) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 107762206408726) (lf 14295916739) (lf 14295916739)) (lf 3293455)) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 9150593986731289870426) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 6272640672762163413028) (lf 15101321375) (lf 15101321375)) (lf 3522881))) (node (node (node (lf 1335443) (lf 1053925885017407512) (lf 1335443) (lf 1335443)) (node (lf 8264866511433774596240) (lf 14630469672) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13490512067) (lf 82472767504396) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176133265261609034) (lf 999913478834339920) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552835717) (lf 136348770959414) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 13690830902) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 6051252713483388846100) (lf 114912724033677) (lf 114912724033677)) (lf 1007725)) (node (node (lf 5704458261) (lf 8633778871607937433624) (lf 5704458261) (lf 5704458261)) (node (lf 105564995961004) (lf 7822338331533634011208) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295908548) (lf 90170288537626) (lf 14295908548) (lf 14295908548)) (lf 3391773)) (node (node (lf 18143888236565) (lf 7084387479601361141788) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 936853184352747582) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 891813892295540772) (lf 123710025113761) (lf 123710025113761)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 1008892087766876188) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 7822284272944942678060) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 7010483400919983849484) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 114362497499206) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302667) (lf 13422878792) (lf 1302667) (lf 1302667)) (node (lf 59926403915789) (lf 15435874358) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 7674593213570546450452) (lf 16040730831) (lf 16040730831)) (lf 15973728446)) (node (node (lf 954848892909928580) (lf 8633941001194523066392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 20669825044) (lf 136352864600136) (lf 20669825044) (lf 20669825044)) (node (lf 52232909840411) (lf 7453376403172240179226) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 846764701413228692) (lf 8265042150715703230492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557105825) (lf 828744803935240200) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 936849888703545382) (lf 15772475619) (lf 15772475619)) (lf 3359083))) (node (node (node (lf 1368199) (lf 327691) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829174317131) (lf 7453250294686092181516) (lf 58829174317131) (lf 58829174317131)) (lf 16040943791)) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486564) (lf 8634058113476532584506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556937) (lf 114359142055956) (lf 123709085556937) (lf 123709085556937)) (lf 3514795)) (node (node (lf 18143619751945) (lf 9150593950447406153752) (lf 18143619751945) (lf 18143619751945)) (node (lf 105016045559979) (lf 9150639015030982262860) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 96767761055776) (lf 6510321749) (lf 6510321749)) (lf 3408183)) (node (node (lf 14966595743) (lf 8634085118581622439964) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 91268592222216) (lf 13624713411) (lf 13624713411)) (node (lf 129757540286628) (lf 7453376411968333201450) (lf 129757540286628) (lf 129757540286628)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 83571943850008) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 13422362664) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747322053) (lf 6051198665889813790732) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 12752191550) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 116557292929078) (lf 1663115) (lf 1663115)) (node (lf 58826892337187) (lf 1116994970222805046) (lf 58826892337187) (lf 58826892337187)) (node (lf 59928820162629) (lf 5682272796012252938260) (lf 59928820162629) (lf 59928820162629)) (lf 2039929)) (node (node (lf 10403094675) (lf 15435874315) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 9150539929242110165056) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 114359276273686) (lf 1728659) (lf 1728659)) (lf 3277077)) (node (node (lf 102815008792731) (lf 94568469331996) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 136354072559706) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 7305658340891777351716) (lf 14967070927) (lf 14967070927)) (lf 3227973))) (node (node (node (lf 872488965) (lf 85771235426332) (lf 872488965) (lf 872488965)) (node (lf 8265006124671490523280) (lf 15704342568) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15503843527) (lf 6493947545257412608012) (lf 15503843527) (lf 15503843527)) (node (lf 131407546245291) (lf 107764890763326) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7527046280383705464964) (lf 12482723851) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 1035944469373550646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936861435992506508) (lf 828750302298767380) (lf 936861435992506508) (lf 936861435992506508)) (lf 2105581)) (node (node (lf 83418980732527781374738436) (lf 10200875032) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105564995944592) (lf 8043735289215570313288) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967005383) (lf 828755800259641370) (lf 14967005383) (lf 14967005383)) (lf 3211553)) (node (node (lf 10478164982626875818004) (lf 102265050841116) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926222913568) (lf 5903588682303826657288) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 7305766427282834440228) (lf 123709957996704) (lf 123709957996704)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 13221601413) (lf 13221601413)) (node (lf 3020202019) (lf 7527172396562072010796) (lf 3020202019) (lf 3020202019)) (node (lf 110514274869385) (lf 87970325725196) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 127556637229126) (lf 1941739) (lf 1941739))) (node (node (lf 1433735) (lf 1117002667811340360) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 16643981366) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 96766955749396) (lf 14966972615) (lf 14966972615)) (lf 17249018081)) (node (node (lf 30238650343447) (lf 8486421091800106762264) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 116561923440716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 114359544709146) (lf 122610245066955) (lf 122610245066955)) (lf 3457325)) (node (node (lf 2214846491) (lf 8633995046589074866204) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 84671522357256) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442787) (lf 107763280150566) (lf 15772442787) (lf 15772442787)) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 94567328563244) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 126455515504774) (lf 119858310889516) (lf 126455515504774) (lf 126455515504774)) (node (lf 120410282221763) (lf 7305703363693911605260) (lf 120410282221763) (lf 120410282221763)) (lf 1007735)) (node (node (lf 5436219409) (lf 1008926172627337306) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488437388) (lf 9150593969139103825978) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322191048) (lf 7305631311597431685142) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 101715094462613) (lf 136349643374616) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 12349341728) (lf 6241820701) (lf 6241820701)) (lf 3359035)) (node (node (lf 12819095703) (lf 128653330300956) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 96766150443016) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 882806693846089776) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 900803497418096664) (lf 1597573) (lf 1597573)) (node (lf 106113677893777) (lf 981901273039798312) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295867589) (lf 7010429357724455305228) (lf 14295867589) (lf 14295867589)) (node (lf 15638257865) (lf 13154844740) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000833945388945089052676) (lf 123151745204235) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 1008916274136809526) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947140) (lf 6051225691885624573972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 25233924200)) (node (node (lf 12013723795) (lf 15704612970) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 9150566950839874437184) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995624981) (lf 6272613645666841002010) (lf 51132995624981) (lf 51132995624981)) (lf 3277079)) (node (node (lf 120409073885339) (lf 900805692213346332) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893935505438) (lf 136354475212896) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 7010528450110397169700) (lf 1843297) (lf 1843297)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 837755301926486044) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 918828887084285996) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 7305604284502109274124) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411765419) (lf 8560181067388035842110) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647179) (lf 900825487650652224) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 1008926169741606966) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 87970862596116) (lf 5436465227) (lf 5436465227)) (lf 17248936159)) (node (node (lf 86321931657349) (lf 918817891968008216) (lf 86321931657349) (lf 86321931657349)) (node (lf 417827) (lf 8265123239698251857992) (lf 417827) (lf 417827)) (node (lf 14899888326) (lf 7305703371390492999706) (lf 14899888326) (lf 14899888326)) (lf 3227941)) (node (node (lf 88521223397517) (lf 8265006121918684200988) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 6051198663690790535176) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 114360215797796) (lf 1859683) (lf 1859683)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 109960223064104) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 7822338316140471222316) (lf 11611185315) (lf 11611185315)) (node (lf 128106595131529) (lf 7305649320498383061004) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941677) (lf 130855843250256) (lf 1941677) (lf 1941677))) (node (node (lf 1695919) (lf 1008918473160097803) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 9150485882748046737466) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 104463537258516) (lf 44535523156041) (lf 44535523156041)) (lf 3195139)) (node (node (lf 10256632915856606773254) (lf 8634031073187070640152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16644513944) (lf 119860458373196) (lf 16644513944) (lf 16644513944)) (node (lf 122060489244874) (lf 828753601639006240) (lf 122060489244874) (lf 122060489244874)) (lf 3309873)) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 6493992579054663139336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15235326117) (lf 114360350015526) (lf 15235326117) (lf 15235326117)) (lf 3391859))) (node (node (node (lf 7379382255801213173892) (lf 1008900883859898412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 9150593961442522431532) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 891813890684928012) (lf 129207314800843) (lf 129207314800843)) (lf 1007699)) (node (node (lf 14026940557) (lf 1117012562409111559) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322158224) (lf 7305658333195195957270) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195149)) (node (node (lf 101715094446217) (lf 954848888546983964) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844155546) (lf 123159530176596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1576312652513787934) (lf 7305793446681575456800) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522875)) (node (node (lf 35736342749213) (lf 11543085096) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 936849886690279432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118569510) (lf 1044936280431722544) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 981868290710913048) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 14227767336) (lf 123705863905425) (lf 123705863905425)) (node (lf 7822338331541218279556) (lf 7674512144379207122956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 936859785516154954) (lf 1925227) (lf 1925227))) (node (node (lf 112710479126669) (lf 442379) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 954875276826345526) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 7010456383720266088468) (lf 114912724082885) (lf 114912724082885)) (lf 140754200363192)) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 126456722931776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531270608053633044) (lf 7305631313796454940698) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162395)) (node (node (lf 8043618172539944263818) (lf 1008892084880850972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 101165002874900) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600452128) (lf 7010555471708161441828) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 7527109346167288709164) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 6051252709085342334988) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071986469458493610) (lf 114362363281476) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 1116998269764829248) (lf 1187975) (lf 1187975)) (node (lf 59926403964941) (lf 1117012562409111606) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 6494001592850987663380) (lf 6375989323) (lf 6375989323)) (lf 17181819102)) (node (node (lf 702645114753925252) (lf 10200989720) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 102266595197074) (lf 123158724870216) (lf 102266595197074) (lf 102266595197074)) (node (lf 122059885166742) (lf 936849887898239002) (lf 122059885166742) (lf 122059885166742)) (lf 3309863)) (node (node (lf 103914386186381) (lf 9150449837458353291292) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 7231790284410349322248) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892579) (lf 7305703377987562766374) (lf 1892579) (lf 1892579)) (lf 3514795))) (node (node (node (lf 319495) (lf 123154362794024) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 9150503889449974857772) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 7305658327697637818380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943847)) (node (node (lf 2214731789) (lf 1117004867103031372) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 8265096210403906191418) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 107762072190996) (lf 53331750363153) (lf 53331750363153)) (lf 3293443)) (node (node (lf 1253401) (lf 8634058094784834912280) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 9150593979034708475980) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 828755800662294560) (lf 6510321755) (lf 6510321755)) (lf 3473717)) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8560027915313891016712) (lf 4765294659) (lf 4765294659)) (node (lf 15906414757) (lf 828759099868315690) (lf 15906414757) (lf 15906414757)) (lf 3375481))) (node (node (node (lf 1138699) (lf 102263909990454) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 9150638997438796218412) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478226456714) (lf 1071957875780075532) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 13651140118577370775602)) (node (node (lf 11879587985) (lf 1053965467436007520) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8265060184905422045248) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 891813891356016662) (lf 5704933443) (lf 5704933443)) (lf 3162383)) (node (node (lf 828750302635278484) (lf 10469310492) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685107373) (lf 9150639019429028773972) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 7674737335355692335136) (lf 15101321423) (lf 15101321423)) (lf 3408193)) (node (node (lf 53330676293657) (lf 136347495350312) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128323) (lf 104462731952136) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 7674728336952530599984) (lf 131407277777063) (lf 131407277777063)) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 702645113813434392) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 1008911876090232872) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 122054918258696) (lf 117111747289283) (lf 117111747289283)) (node (lf 1044962122311188646) (lf 8560181059691454447664) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1155211) (lf 112155286749191) (lf 1155211) (lf 1155211)) (node (lf 10920940888539839889416) (lf 1008908577555300406) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388921869) (lf 114358605185036) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495)) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 8265096213702441074752) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7674737329858134196246) (lf 14295916691) (lf 14295916691)) (lf 3326223)) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 126458467762266) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14967070927) (lf 6494001601647080685604) (lf 14967070927) (lf 14967070927)) (lf 3547567))) (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773784) (lf 1117012562409111592) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503794375) (lf 6051225687487578062860) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133265261609002) (lf 1044949475108126800) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552966797) (lf 981886982677020730) (lf 112711552966797) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 1117004865827602486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 6125039689778361270292) (lf 130306155323533) (lf 130306155323533)) (lf 1007709)) (node (node (lf 1946329093) (lf 85772107743256) (lf 1946329093) (lf 1946329093)) (node (lf 97318457409680) (lf 8043699260418551283784) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295908500) (lf 828753601236353050) (lf 14295908500) (lf 14295908500)) (lf 3440925)) (node (node (lf 18143888236557) (lf 8043618171436002656284) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 13959651408) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490593) (lf 936849888569327652) (lf 141302345490593) (lf 141302345490593)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 1035913685531148316) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 8265006130714777223212) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077006856) (lf 7231844329804901122060) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742765) (lf 8560226107782356140102) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433739) (lf 13422362635) (lf 1433739) (lf 1433739)) (node (lf 11068262641749675245580) (lf 1117019159478976566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 91269397528596) (lf 13893198023) (lf 13893198023)) (lf 2105593)) (node (node (lf 954848893111279748) (lf 105563317338136) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 34638307581975) (lf 8043735291414593568844) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 7674737332057157451802) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309867)) (node (node (lf 846764701413228684) (lf 109961632350236) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288670369) (lf 82472499068936) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 12349390886) (lf 15504007363) (lf 15504007363)) (lf 3457387))) (node (node (node (lf 1630343) (lf 1138728) (lf 1630343) (lf 1630343)) (node (lf 95668720124038) (lf 9150539918246993887276) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829979623499) (lf 93467883945996) (lf 58829979623499) (lf 58829979623499)) (lf 16040911055)) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 8707655931444491223180) (lf 119859250413626) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724066449) (lf 828747003898052630) (lf 114912724066449) (lf 114912724066449)) (lf 3547567)) (node (node (lf 1261025489527668744) (lf 126454038577176) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103916399583387) (lf 136353133035596) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 855785095008075808) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8560036922513145774088) (lf 14161584323) (lf 14161584323)) (node (lf 129757942939812) (lf 7674737340853250474026) (lf 129757942939812) (lf 129757942939812)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 83572212285464) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 1008918473160097832) (lf 88521223381137) (lf 88521223381137)) (node (lf 13758963909) (lf 6124985642184786214924) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 891820490707484740) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 116553870131211) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 954868679756480566) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 5903633724897170210836) (lf 44535388872717) (lf 44535388872717)) (lf 206716307161192)) (node (node (lf 12013707411) (lf 15436177510) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 8265123235300205346880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 122055857782806) (lf 14698569923) (lf 14698569923)) (lf 3162391)) (node (node (lf 120407194837147) (lf 9150359765465805717532) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 126458870415456) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 91270471270436) (lf 14967070879) (lf 14967070879)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 774704906874748956) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 1117021358502264872) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 828747003226963980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900334283) (lf 7453376422963449479230) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 7527046286980976582794) (lf 12483387450) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695749628042) (lf 1053958868151468086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062963875027697804) (lf 7010483405318030360596) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2105533)) (node (node (lf 86321931657363) (lf 8633850929201975492632) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 8486457146985404858440) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 7674611231267590848538) (lf 14967005335) (lf 14967005335)) (lf 3244321)) (node (node (lf 10478164982626875817996) (lf 9150422815860589019164) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691421881) (lf 76974940848136) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668512) (lf 104464611000356) (lf 140752589668512) (lf 140752589668512)) (lf 3490139))) (node (node (node (lf 11074183301) (lf 1116978478823964700) (lf 11074183301) (lf 11074183301)) (node (lf 3020234789) (lf 8633977040986658373676) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035271) (lf 6272631652368769122316) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726093) (lf 122059347443786) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695879) (lf 1117002666804314123) (lf 1695879) (lf 1695879)) (node (lf 103915728511147) (lf 7822284280641524072506) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 855785094202769428) (lf 16040714439) (lf 16040714439)) (lf 17249018049)) (node (node (lf 84022336846697872777953286) (lf 8633995044390051610648) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184537) (lf 9150539935839179931724) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 6272631663363885400096) (lf 122610245066907) (lf 122610245066907)) (lf 3506477)) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 828750301493461000) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906709731) (lf 7674737338654227218470) (lf 15906709731) (lf 15906709731)) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 837764098019508268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 9150566939844758159404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 96766418878476) (lf 129206375243971) (lf 129206375243971)) (lf 974947)) (node (node (lf 9731940489) (lf 14630838362) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (node (lf 8265082710607389065360) (lf 7674566193072293806102) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 101715631349911) (lf 85765531172892) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 9150566961834990714964) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 7305766425083811184672) (lf 6241755165) (lf 6241755165)) (lf 3391803)) (node (node (lf 14966579351) (lf 9150638988642703196188) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8560081958509419560968) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 909828291610361904) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 918817895927611416) (lf 1138823) (lf 1138823)) (node (lf 123705863938193) (lf 1008922871206674472) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 7231790286609372577804) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915977) (lf 936857586492899398) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 123154631229494) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 1053952271081603126) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947084) (lf 6125012668180596998164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303956185273)) (node (node (lf 12013756563) (lf 1117021359777448042) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 8634085138372831739968) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 828750302701420570) (lf 51132995510293) (lf 51132995510293)) (lf 3293463)) (node (node (lf 120409073868947) (lf 918820090991263772) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 128658296356966) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 7453250307880231714852) (lf 53332689952801) (lf 53332689952801)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 864776894657298443) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 1053936877918666796) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 7453178237092054122508) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 114361960628286) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647175) (lf 981890281211904064) (lf 647175) (lf 647175)) (node (lf 59926672416811) (lf 1035947767908483126) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465223) (lf 6125057704176870785044) (lf 5436465223) (lf 5436465223)) (lf 17248936127)) (node (node (lf 117108525703317) (lf 954846689523843096) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 8634058121173113978952) (lf 3959873587) (lf 3959873587)) (node (lf 14899888278) (lf 96767358402586) (lf 14899888278) (lf 14899888278)) (lf 3260709)) (node (node (lf 103914654638235) (lf 8486367050803601473564) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389089) (lf 6124985639985762959368) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 122056797306916) (lf 7181492323) (lf 7181492323)) (lf 3408225))) (node (node (node (lf 1105927) (lf 112159514787880) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 8265060173910305767468) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035209) (lf 90169349013516) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 8781695128555888640080) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 1008918476045942860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511141) (lf 8633995063081749282874) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 7305793440084505690132) (lf 53331750412361) (lf 53331750412361)) (lf 3227907)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 136352328261784) (lf 9150566957436944203852) (lf 136352328261784) (lf 136352328261784)) (node (lf 122060489244826) (lf 7305658338692754096160) (lf 122060489244826) (lf 122060489244826)) (lf 3375413)) (node (node (lf 4228112411) (lf 8634031075386093895708) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 828752500516749320) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906709701) (lf 8560226090190170095654) (lf 15906709701) (lf 15906709701)) (lf 3424627))) (node (node (node (lf 900799099506311300) (lf 11543085067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 126455380754476) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 909828289194442764) (lf 129207314768067) (lf 129207314768067)) (lf 1007667)) (node (node (lf 10805715081) (lf 1117012563415990362) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 8633977051981774651456) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229187940496) (lf 91269531746326) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244301)) (node (node (lf 101715631349897) (lf 981870486713860124) (lf 101715631349897) (lf 101715631349897)) (node (lf 846779546229620890) (lf 9150593983432754987092) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576312102422429726) (lf 7674728328156437577760) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3309887)) (node (node (lf 35736342732825) (lf 1116987273641295912) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 12349145096) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 7305766433879904206896) (lf 131407277777123) (lf 131407277777123)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 981868290979348504) (lf 1204363) (lf 1204363)) (node (lf 123708011454617) (lf 1117009263874179112) (lf 123708011454617) (lf 123708011454617)) (node (lf 43435608825923) (lf 81373255860236) (lf 43435608825923) (lf 43435608825923)) (node (lf 59930565173323) (lf 13557497930) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112711552868493) (lf 1138742) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 981896874993221686) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 7231817312605183361044) (lf 114912724082829) (lf 114912724082829)) (lf 1007723)) (node (node (lf 5704425491) (lf 702645108377616408) (lf 5704425491) (lf 5704425491)) (node (lf 106114751783085) (lf 128655746220096) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200348022960848916) (lf 87971265249306) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3195163)) (node (node (lf 8043618171440365453450) (lf 1035913683047727132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 936831194120192022) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457250336) (lf 7305703376888051138596) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 954848892238331932) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 8633913990591875072044) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 6125039685380314759180) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062978719843958954) (lf 122058944790596) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 1116998270033264704) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 15033172022) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 828753600833699860) (lf 14027448523) (lf 14027448523)) (lf 17181819070)) (node (node (lf 7822122132367603810436) (lf 8633913979596758794264) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 20669939748) (lf 126457259802696) (lf 20669939748) (lf 20669939748)) (node (lf 1794139) (lf 12349292570) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 88521223348365) (lf 7527172387765978988572) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 7305577260705321746440) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925347) (lf 96768163708966) (lf 1925347) (lf 1925347)) (lf 3539297))) (node (node (node (lf 581639) (lf 123154631229480) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 8043735273822407524396) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044945627757707400) (lf 91268860657676) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 131407411994831)) (node (node (lf 3288473613) (lf 981901276059746388) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 8634031091878768312378) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 7674737328758622568468) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 18143619768341) (lf 9150566928849641881624) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 126457528238156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869909) (lf 7305676353091263610912) (lf 6241869909) (lf 6241869909)) (lf 3506485)) (node (node (lf 10805829787) (lf 8634058096983858167836) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 6494001586253917896712) (lf 5033730115) (lf 5033730115)) (node (lf 129757943185604) (lf 7305703380186586021930) (lf 129757943185604) (lf 129757943185604)) (lf 3408249))) (node (node (node (lf 106507) (lf 105562444922934) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 136350985551916) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058123378647646346) (lf 104463000387596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1859795)) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 8633995066380284166208) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 936849887629803542) (lf 5704933395) (lf 5704933395)) (lf 3211535)) (node (node (lf 828746454143238280) (lf 1116978477548240924) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685107357) (lf 136353669906516) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 108862389141536) (lf 1843423) (lf 1843423)) (lf 3440961)) (node (node (lf 87045020344130017658339344) (lf 1053944574500093992) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 107761266884616) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 107763951239216) (lf 131407143526599) (lf 131407143526599)) (lf 83571943604235))))))
set_option maxRecDepth 524288 in
private def p27304 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c15742a781160a9a154c08b055139ce0458e72855b022c156462d811618b2217c067085d056e031815a80eb018403a407b80c201ea055c087015502a604380a8815f021c057407780c201da734c0891cd1066e044819a833302240cc419f8112067a74ac0451d293a7e07d8e9e84df01941374f878d921aca7c2c30d1e5d3e0e32986b29e93018c0f0816f02b53c3e7a4806c82d3078403181691e1d3e062e5802a9eff1294278430f8cca0c3a7bec75d0e9b1f443a64f1f81ca3c7a7bdc4a71d193bc636883811ce10c76138831c8eef041c02d8ef087af1ed43bb43cf87ae1abc1e7471d8fd61c727bcc10502be053a7bbc2eb01e60caa7bac10d00553dce11b8f718616099a73ac08b1ce93a1e0238e869edf018402280768e07133430440b98e0602e27b6c1010986035a383c707012d3dae180832a8e1b1f2c3864f69874e07fa7b3c0f503953d9624184f088fb023423e4f6381fa0892240c08d09013d8603282fd01ad05560eb808102a93d7e06180d5064d00061a3800082ab041c1a381549ebb00b404b4f5b81860caa7acc6ef0e89054602c816302a13d0605f80d1064d3c360b18f408dfb1bf405c47d585620c72382c70504c91cf63f987d50cf9002602c8273006201b2001c16301c609dc178800180b200043da873d04c600240018f0c80030164378871700013d5e05f80d106553d5615883229ea71c4c39047478f6a1d1a3c6c7db0f193d460858f2a8f271de43c947078e0e02e27a7c04b05aa3d3611c82588dff1bfc05c471f86ba02e438f81889e973ce41d64f499e5207fa7a3c05901b6024c0378f458dde1bda148c08305213d0e18c83ac8edf1fcc3b74f4180b2038c0e781ff029e1c4c3974f3f81fa0caa79ec7470f6a1bea79dc0f305b20c8a78dc08701e60b6478d4f398fc21dfa348c6911e6f1aac3ef87f30fe13c463ae873f8fa21cfa77fc4fb0abe3bfa372c6e50f4913de27b859a9de33c443a247ab8fe61eaa3b6cef10ed91f863f187e08f3f1fcc3cf4f3586660d02374c3a90dd21db2799c21907a93cc6199833e837f03c40df4f2f898a035a796c23704b13c1605f80c51e093cae03181ed02b53c961998f248e831fac3a04f298e5e1bbe3ed86ee9e3f017413b8f1e9e4f016c0a8415580b60552792c33f1dc20d82791c7fd0ed93c8619f87539dee1a4237ac6f50ea60c7278fc02f00d93c763f686f48ea31d4418e4e778cfa1aac73b87d29e37012c05447438fda1d0a383c6fd0fd61bca370c79301721b8438347918fb61e42000c06d0002053a74fc0451d3d1d4e3f687529e3302343aac4bf01ad1c0638080b88db31b6405c47138fb61c4a380c7130fb61c0236cc7030e2a053a0aac0b90e021b6438981548dbf1b7c3aa41bf810e06fc782470f8fd61c3a784c05b0062038c0b1806d1e0f02e478386ea84cf0194133473b9e121cea78bc1d5029d3c563f5873a80e70184039471f8e3e1fb437f419d81120672789c0b90e023c4636c871302a13c3e085815a9e1b053c0368f0b8e1e3c263f586ea8e131fb438442ab81160aaa754c08d1d511c1639e80b90dbe1c12155c30505550686044811303411d4605c87511e0f1fac37e4f05809202a203cc06100f13c0e00a802904b11fbe3f786aa9e0302240d0476b881a1492373c6e70ed53b86770876c8487090412186849dff146c77ec7a50d261b9637287e69df702742594ef9830e06b276aced50ed93bde3ef87598fe61d62371c7e10dc61dfc1d44ef586220ea2774c6ab0b3a3ba43f8477b847a00aa374c6e90ef53bce0fe83aa9de31ba43bd83aa9ddf0eac1a58eed8ef61d8e3fe87629dd716643cf8ee98fe61eda773c1fb07553b962808ee3826e149a3adc75b07561b8c3bf4ee18ffa1d5a76fc3411d571aac755875a9dbb0cc412f83488faf1f5c33e47a18fc61e823d4c7a90ffa1c8a76dc1170d091c6e372871a9db31ebc3de87729daf1ff43d44ed58ffa1f72769c37306ea0ce41544ed18e4e3b3e3f1875a9d9b091c18382a89d970c141534ec986060aa227bc7e10fc61ee2276c4ed018613da763c011004e1072762c23b04720dda761c37306ee022c11c830505513b0611c82d3054d3afe1cc83729d1f0fac7474ebd811a131c1f584809d77042c09e4eb9980a10e4600469d8d9a1a7275bc37d06ed3ad63658eb387021aca758c0c301a6089238ac7cb0e293abe21785f98bf21a12756c0c9019e00aa755c7e30fe908f611d823d0d093aa626484809d4f29fc752c37d15e93a8e33f85369d431b3c34e47b18fd61ec2116c0bd019608a2113c22d017e089a74fc06108ae01da74ec5a51d37130c27a4e9986563a5e06882289d2b018407c80769d27018422a80769d2303f41e3832a9d1f023426384789d1b16a435945a38b461aca745c1e504460894744c6d10d653a1604683e51d093a1e03080fb08a601d2742c49d097e11e2741c6ab07521fc43f9877c9d03195c73fc3850d6539f61c186b29cf7158435084670c8a39e62a386ab0f5239de3fe87ee8c5b18b473ac307055539ce11f82a69ce3195c3594e6f8d421584233854a9cdb15742a44e6b89c613ac06b4e698232066a733c67f0c0e180c18582669ccb184434a4e638d121a4a283c5050a0e00aa730c6930ce60cfa72fc64714593976351833707160d7a137c23f060609ba72dc25f0509) (q (ReplayFast.packedGroup 6 0xf8c7df5095810a12f437e509383d20db40cc509183c6035a847c0fd211b079406b508b9c2a1104711508985f60c9a843c239054d41fe031907ea10b41d406b808906ed305e2438485182d420e79b8e62a103058467d507f80ce14ea83ec4cf0d793cf615a8f3ca0f7013c0a14f3d81263cf4148507989f639ea83bc2b51e3e3d167a280929f571eec3f84fa981b600b47d485a509de068c7d5507581160c1406b50739d7a3a3c838c64f0c7541be25384f2a0db15fc29b506b822e3c02789c05b1e253d667ac8290a0d30ad4833c23505214196029802aa0c71b2435e50618bca194c32a80b085270bbc11982b305251bd637a8096a08b131c8224701839e1c040a9505f83d20db418283a2a0bb0db4765432d81e602b2192c32d01820c9282dcecf0efd416605381ca9f430f647d085b2a0af1b3c3594147821a06620a0c1470022050282ac6190d31414e1fb8518a0a31494827c67f0bbd413628185249d830c1c760504b81ea13ca824c6cf208f0d3c34d504587d610ba821c0f5015941061988761067d40fe3d287f0a07b15742cd503b8a06149a81cc5030a5140de0ca81c8a06b104429550338fa61f1431450318a02149a817c4150bc940b62388fcea0570a7475b50298b7e18e2813c21907a540962388554a04706542ab50218b8600aa80fc7a10a3540763ef8692a0371edc3dc879f20331f8428d86710d25404e8098340a02f04ec29450158b8617040154ff18ad23fc2809c6730d25404628d8519023a0fdc0e584b303e6134c2d0500f8a061552806c195201714242ab500986fa1aca7f6c55f1fd9401e79c83aa842f085c10380d6a00b0c343355003825206c2800c7c50fa53ffe79187229ffb0a7431d4ffb8d5619b43494ff98fde0ccc79183629fef0a741b84ff586660d8a7f9cf370d253fc6040807f1fdf07ec0d74fed89f6152a7f5c08701e2035a7f4c01104b13f9e35884aa9fcb01340554fa981fe3ea27f1c70f0de53f862e286389fbf381421b8dfe9fbb010405545878b0e3f6e28485549fb3079c08981989faf195c2584fd58a9e39a27cdc0931f3608027e9c0f91d27011c7494fd182da056a0a7c1db068e053a7e7c5090af215527e6c0e10072123c04b4f998c9a3e627e5c199033a04642aa4f818b9a3e022ffc5ff0d091c7e16d86b287df15fc2d543ed87de0fb434242f781060bdc38f4fc985fe0ed47e04fc787ce10727e2c3cd078a1aca7e1c4c1085d1cee280852484c708c4004873b04c53f06080832a9f7f112c2174fbd817e0e8a7ddc5a504553ee61e086b29f6f1b242bf86c09f6b042c0b6813c83df07bc0ad4fb38c9e18fa7d8c5bf0bbd3ebe0f682ff076a0e8a7a9c0431ea53eb62ae87c89f57120c04a4fa98b4a08a27d3c6cb0d7d3e9616e86b29f4707c41d143bd877a1aca7d0c2ff03e23db23f9c23305261fcc1294f9f8b8a18fa7cec5010ed53e160f680631f093e6e78e872c9f3316fc31f4f978e161bda7cacf2904011dde3bb82929f270ccc1af47eb867e1d643be83a88e2b3c9c36dc7150db50b8607887ea85bf0b8416f86b29f233c8c3f74f8f8bd2186a1dcc3b90d653c2678486ea9f1b0f8c20e4f8b9d8a09627a9c17500e5062e7938f5303151f2e3e5865a9ef7006c12c4f798d9a0d5a7aec4cf1e8f0f8c2174f2587460c3435e4f178ca20b92173c10b02b50b8e17386b105c53c2e32786b28e3b044434246f9820e073437986f90e3a1cc40c481ff06b60e941d14f098e1e0542757c65105d10fa63898f2687cf0fa41f386849d33012c17084a9015939b60368f0b1e2d1ff634b83528ff71b1c34d47f98d9215fc35e47f786921fd63b187568fe71cd43a247ed8fe21eec2cc47eb89ea3dec278470780fe1c1a382c05d0e091f8e0338eae8fb7073c784415585f205523ecc07f1e8d1f5e07e8e988fa3073c7bc4151839e0542001c1cf00051f3e03f8f5c8f9b1a8c7924071809e096202cc05900e101b602c806c80df016403746298d3e18a2313c69f0c4d189634f86248a8f1a842a3418981020622131c05d04c5025e03f80968527020c149418b8102062a049c07f012511a604284688843017c210442380be108a132c05d04c9054e02d8152829f016c0a7409580fe02521afc6a306bd152e350854a8a931a842a447c78d4239b21b1c6a306c50d8635183608f7b1f8c3eb47678fc61d9a3ccc7f30fb11e1e3f987988e4b1fcc39246d78fb61b5a39ac7db0e691c2e3ed870a8dfb1fac37e46d38fd61b4a3c2c7870f091dd63c387748ec31e1c3b0472b8f0e1caa3ddc7bd0f751ebe3de87ae8f4b1ef43d2479d8f7a1e72394c7bd0e511f163e887c68f871f443e1479b8fa21e6a3cac7d10f291b763fe86dc8f831ff43e247b58ffa1f023bcc7790f9d192e3da864a8f971ed43e647398f6a1ce2398c7cb0e611b563f686d48f171fb43c547338fda1cca355c7fb0d551fc63fc86aa8fb31fc435547d38fee1aaa3e4c7f50d5519f63ec867c8dbb1f4c33e464b8f92192a005c6dd00151b6e36d800a8daf1b5c00546d58daa002a369c6d300153c3e07180591e1d3c5e083805b1e2d3e26077804100e53b360458ecc9d93022c7644ecb81163b2a760c08b1d813a7607f8e9c88f3023423c40b1810e02c2056c087015911ee046847a88ff023423f426b80ca09aa134c06504d109b6032826c855f) (ReplayFast.packedGroup 6 0xafc1938d2a906b021c0458089078221bc41a884710b7021c04482b9056630b241ac3af078220b40c3883510b621c2437c3af078220b4158800f0042096441c818710de20d442dc35d10fd20b6158800f004209640638267010e022c419882d049e20e4418835d18a60ad46ce48358562003c010825907820ebc0638267017643347a98809112620d442d4857849e215a43ac08d011215ec2ac4871811631c443881a7035232a2438cc71010e022c60881a5188121be043808b189e069c6a7485f91e62134043808b0112061c0488839185a0acc61548598432071a422c5650fe21f243d2901890370234045864711b115061c18087011242e41aa40738d9e0d3c0398383215e086440d834f070642bc10c83c70d9e021c044881f10121acc0e48643023a150432a886f10e221d43518f350aba3aaa2a0c6430662003c01082b104b20d043b088f30d42150435548358116093c41c883106ba362c5ec82771b3920c66ca8cf3068e36122a0c08d011615842ae88a910be235c127864f107223f42a0828f1b2d207e043801f001e022440f481b810e007c007808910fa225c199881306821d8440d881f8286072240dc6a310121acc4498643116d204e0438089023a0722039c34f00e6007c007813d206120260468089106101ce00f834f001e04f4404807310fa203c419889106660d042b6875f0e521e94409851b011a13ec4498fcf182a225a409c8330ada031405d808d03e608940d681871f9e224a404c809024204a440d48099012049441f4073811a01cc409856d0abe15944208fcf108901ce00f834f001e04f4063802104ce05bc06280bb107e01cc64c822480e721641a7881b0176003c03980870112302c40f81631785204e4098835066e0d043af87a50a3613ec8608840903f329c5d98c8f068e09dc65783b51955204e00f834f001e04f440f833106821d7c3d28813011a3f3c4538c8d89f6146a409c813018a02ec45482251829207e00f834f001e04f4063802104ce02ec0b780c52182207c64c8225216e061c60a88ec9817323460581a7191d32660b786cf0192008c34c8fb70ff215fc1db853b0b5a17ec227842e903f0cdc044881f0682061c3ab8c8d192e3c8c1a38360982b07e465a48bf8ace1f2245bc55d0d55229628d886d868221ae3b087a6908f30ac15f8d2a9073021c0458089184e348415a8d229063140c2ad47cd84220d52373c00f004209620b7c0c5010e007c045815b115e42c43738839106205bc86088471f5e0d3c435884f11f6061c3e6824b049e0b8c43d484790621b9c64e891c82df007c062815b02de327442780870112305469c81691acd05be1a7816f109d20c641c86e7216222bc00f80c502b6052406380bb010e022c01083a310da0cdc452816f109e20b419e884706961d943ac833f0496093c418832b05c5211e34588470d8e1afc36086990a5e17de2fb8684914b1fec4278089218223ec0c38d3890db007c062815b017620cc452816f0d361b34860822910da224a0b7c16f02da21fa41cc6e7216222bc00f80c502b602ec1c490c1116e20e40c38c991f6e08a445f86c70d3605b485b48bf914a0e2c45f4c998d963262665c6a31f220d8a64cc0c5003e056c82386e7123920e6419884f071620e485f9046916f23ec44990bb07161a6c1a788b698e3021c0458089185634540d58c98988b0ba406380bb0655189e14790010c4d23667cc88d898631a8c3cc4915922a191c43c4c15810e0224638487f810e022460a8c3090db0224419887f112e061c0fd8d188dcf430485888af029221b4373889310820cdc6228389217931166228ccb21a642da665c08701160d7463381a9199531160438d4119aa06a463f4c15982a32bc0d48c449a8302246a050a38ede1d92373c0c510da42c445780c721460e8c3738fb7018a02ec11490d08dcf1a2419b8149214e20e41c586e6a14f007c0c390a7216d428e062801f02b6428c859c6d1043e4322618cc311a31428e00f886d216222bc0a480870112433c7a490a32165434e00f90a79e92429a859d0b31065433e43690b1115e433c868d0d11065433e81890cf21a3061c85bc087011242dc65150cf8d120cdc3518845107e157427d8e630fbe1d643cf873d0f323cc428c85b50c86432e12583f70bc942ce86583892165432e19b90bd8d121b9e1a586930dce1fa285bcd1f035630e2436c0c5218242c44578149018e047485e83890746432c85b86a31066158c0c3833306c21dd43558643218e3ad443650cd803e003c0a250cb823a42dc44950c98afe16ba863c08d0116191c7cc8898a18b13d425750c386663b7a85dc38b2175430604680890a12156a85fc6cb107142f6062801f02b605b485988aea1771b2c45b50b1915e007c062815b216242cc00f80c502b6031c043808907460e0c85cc211038d42de344833706821fd41a550b5810e022410981c6a167022c0448d3f1bc60d7470650b1810e02240b7816d038542be0438089038d42b615890ab818e02ec193501fa03e1f22854d03f0a31429e043808921453276367869a986332740d58c30982b06940d38c14a14b06a46264c719a7231c40d48cce9acf31c40d38d66a147334c69f81a918f5428602680aca13f1d643cc82c50689427612282470d09426e82183850155426608084f2a12f017411886d29f7f))) (q (q (ReplayFast.packedGroup 6 0x194030832b09ea30146ea8e0904ee218a759c32b1c11208e1a887fa8c2f019436786990c2e375406780bd104539de03380630a0214e230bc7fb00c239dc30b8c049047186427a461780c601845e3834f0d9e033c06680bd00ce006400685390d3214040a18bc3107a185c411815f17a20edc35f866b09e6193c73e4617819e02f430b4e778ff60d3c03380630032003473b8d0d0a7214040a18ce502c2209a30bc61709e939de06780bd09ea382e36790549b4b3f0470548239016208c4064d9d80c22fda6cbcceb1b2e2eec0318061178b057c5e24d9780c633ac0308bce99d733ac0b18165192133ae656816119d5365600c800d0285362e06580bd04560e0c1124d85874a35025f7c27117dd359e1c290589abb06540e24d4f8eb20d02411c25f1045350606680bd065534e61cc8d2d86f60f5247ec467092d20f641e88fc9a5721ac79a4d2780ca01845f08dbb04fa3622692c27704e6366a691c2771015348603380651a3316f43034cf380ce01845f882731b49339e06780bd09e91c161788704999707540eb8eee99930df41b94caf8a4a050a3cbc04101de01d23c6c78d0f2d32ae756842e9953133c2174c9b8b8a190264cc4a1191f0f9423c454f8a9e3c02638c24304cd318e1bf86b285df0bbc79e4c6181e206d40544c598a160fcc3424c2d8372051a60ac1d5020e06940af818a982303bc03b4c0d8836013c2f2491583fa401c34a47c58d1230445458fb70ff20c34344889f0742226c3438ac50cce035c2bf88330d9224544d1900d042e30342d887c509d22a9248ac6890d0e3edc3fc8c110afe30544198ab10d920c3444f83a111362b1433380d715220e24338856d0f8a2a9427485b103e6087449e81230756146c3d0877e8f8b1fe461686590cda19bc32287c50fde1f0448a4c1587322a2a608c6890d0e1fe46168c11182a0d6c7db87f9061a19642bf86c90d0e1a24562889f11362aec33387c5154a31640f185ae98b30e8c06b8c53844213a42d84c4f81fe16ba608c35b182130b6562865d159130561ad868910663034608c8750a1215fc80587f91f9e132c6084c13899618c41f9847a98233edc3fc830d0afe1b24864853720fe085c7ec48338d9240c486481691065303655d855f1561302e10b85b08f8b19b433784670c8a1f4c3e2862497b31f043ab49158ff219645628abb0cba3f3c56484630c49240e0318061043e05ea47ec8070252206241ec121024a20f2476c37b0d65238e3688eb291c3010c03c48a58ce219cc45248d98a121554822853c91af1ac43568f3291a31ac445bc1c7038a012405648af8b7e3e647608638915311c425848418b7a2102453c5bf052e18ea44cc6490122225e3e9879b0935224e1c28657014e0ba2448c405082600aa445c04d016121fe046808b1f3d21e6367869890e316f442fc4270c0d21263e48ecf067d0aee15d88ae908318542ef483f8d1616dc73b476b857e318215dc2bb0ed6247240dc08d011215623b5c07319390af67d5859a8577227c0b7807310f20aec3b5881b109a217c0638087011600840448563030e0cdc3518d2d185e339c15e86ab0eea0d841a382671a4d20ce280906c903721e415d80730ed6213440d88e9051e191c19b8087003e003c045856d199620cc63081a703523574664821f027d20ce19b8647051e15b46658187218223b240dc81b101e238a40dc2bb0ed62134351856d101e1a2448a8ff2901f02340458f988cfb19f43d285188ed720b448142bb90f21dac40782bb10121a8c046808b103621042ae8e630fbe1e643238f991091206e04380890706072408e8813908a398a15dc80f0576204c2b2855d21822382409c81303e61a8c046808710fe1eec2d084d31cc61f7c3cc86430c9212bc40d4813870642ba15dc073101e1a243518087011620fc2b286930fbe1d643cc8f31058a0aec630480f8b2a20cc1c188128ed721e4039816f0116022444b88a7112220244498187101e1dac698828f1131203e0d18595018a02ec0448871101d1dae28080870116022461c8d3101220ad415c888b1a6e34943b5864f1f8a3a540c048a7912e21e434485690d463fcc04680870116190c324864710363e6447184150961225e43c80730ad221fc3d2851303461a8c043801f001e04a40a2851b0ce21a4c609909f0fbd21fe35187e70fe2398c863487d995a326c0d38c1290e308940fc8d16908b1f7c3ac8f3480e701cc422887890c30e247db485b868221663b087e90d25211642283c910af0e04429c6550d6521161c0883b810e022c32a82e8906b0cc4090834090630cc41a0407380e622ba416c383010e022442c48138d46431c44b88131e6a21143b088910d5620242ae88928a8332940d38c0c80e705bc039891d106a1504416821f06a920b61e183cb076e0f1c063802104ce0234045882d107620c47cc885a90771a8c4298897218e15a412788399d563cc2418c2b1001e008412c8087011620c4359865310ae024462c8c21068e318a41ac16f00e624742a08835107220ec4268871030e433442fc80911e520ee15880c701761b9c42d83271075216e1478861049e216a41dd0c110be20ec327886f8d961aca41dc83b030e234242dc8990d12211e34987df0eb23cc241cc2b1001e008442390ad10b6096441c4847818e0ac405d80870116022461586e71a42) (ReplayFast.packedGroup 6 0x1e4c033806517c60d9c6418c5d000e20bc6ae8c6c905f01940338c5d0d62033405e83c910ba0c8c13982d718a9168e1f487931762059408e806700c6018470b8179000e20821b3cbb103562f8c43986b10f26059401780cb00ce0064611800719ea06641be8367105e168c6f34cf580ca019c6e780cd017a006c1bf838507060a9c6f38cf50646380a67ac1ab02ca038c01790769847073c07180cd017a3e6c4218f9505620e0c1918f7b0e5921ce5d8806700c633f46838c23000e21ca5f1c0cb017a006400681bd1f2202a2439c6b1019a019c031801b0356210c1bf8385054e21cc67c85a3856a0ae45f143e98862033c05e806700c60fa40e781cd03a633a468585a320da15ec27a45a387d2073c031806703a6342c3c98bb102ca018408e843111ca168c86a817b217e072c40343e98862033c05e83e909e92f8e0338f7b21b6367a0a9c0cd017a054a396cf9f00ce2f8c1398d9e87d31e4c5d890d90e5e1cb4377816500ce01940318d4919ea04141f44d499a920594030811d0862033c05e80631e3e05ec40384f1019a02f40338d67094a0c9c7ef472d8f262ec40b2811d00c6018439681cb21aa3d960bd88068e5b1e4c5d8816501c600bc39786ef0e5a3c7421880cf017a435c85d8f6501293dee0068f7aa1b7033405e83c9064542ee3588067019a019463a8c5d1e3e42ec63650d782ca033406580bd00ce019400c81a303561f6c62e81991e3e0dec1be90d6a1b316543c98bb102ca038c86a8200a1af0c8c63650d580ce2ec46a481ab190935260d281a3019602f400c800d0156127c6a48fcf033535260338d48800f165c00350cf8356433a869c0bd001a0b5405450d1810608d436a50cf81ba02522d3c5a720fd433679986b285bf003400d82df04b1236e01a80dd11b5431e33f8528a17f033c05e84a709e142ee1e48fc09f2b058c7ca806ca1730afc04b4bc997923ee66a083c987923ee285bc7e90d2942c61da8d40a15b0a3c72e46e58dca1a52853c06700c619fc29e506d81960064780905986fe066a82ac76106894066372851897632ec4800c57120fd3f163478ef706813ebe36886b3078616ba6cec0671b3a3ae670c843b1c4530267d78c08888738e42218e4c9813019c0308eb918113ebe21d843d1ca5128e06780bd09453e7e188827717c536966d28e509f2f076c0004f9186fa06623a8c2bf0ea11c1613887049f1f1d4c4184bb197623d4e2bf907e8947128c2784f3d819a02f41934c8d8abe323242cc8591e693cce00e800d0ca61072760cd6b087635a26bbcd75087635da68ecd1d1b692ec65d888fe9d6719cc1a04e0f8fbe1d644184de9868e38c26dec06700ca37426c5ce45088a39326aec27710b93476139885c976316545d88431019e02f427a8d1c9a4f16f42f04bef8cfe14e25f3cbef17cd347600380611809318630d85bd0bc92f2606680bd176719541934bb19762182c003843117661a543ef87e70eb21eec2cf85990ad22f245e5c24b0689000e071806500c634346ea8e511b6a058c0e78031046201b478786eb1e2a000c1d482f900012f2607180cf019a02f4032806320fe13d46868dd51b6a058c0e7803104e608c40368f0f0dd60e9478a8eb3000701946ea80631a1a0bc40018e5504c92ece5d984371762001c2188617019e02f403284f51baa38f42ed8db504e621a25d9c0070862033c05e806717652ec60038431019e02f40338bb1176713d47224bb1887a001c21880cf017a13d47294bad8eb20d12485ce19087a38a2477ce17086e384a472c43119cd108e6928d26800f019c21180071c31236e0d58d5c8fb71f6c68e81a918911f6e0d581a51869001e47284d9000e057448580cb017a362c11583cb0d66194c46d470182c6324a26bc06700c633b40b08cb2800f239421184d909ba001c41384d70882019c71c44d7888a019c72685db00ce01940318061001a34246e88ce102f636cc0178105046209cc00486eb0dda1c3c78e87331e4e053c12981d51c660ac46a483b718c208b464281a301290b6e2388638800f239422084450846135c26e8007104d054e16d832282a30d1c17c8700800f019c0b98e4d1c7235fc03180671a12073c0328dd10036176c6d982730062002411886eb0dda1c3c399815102a6094c0038107068e0ac43ed8d491c660bd482e8de891cb108c3c9c06100ce300238cc657014e12ca211c4d70c2e10e421d843312321a543ef87e70f3e1eec5d68bb111ca159429085190b3613fc27e84fb11de1c640af8423104d1c6603180610b122f22211c15d0862073c79387190f263e3c2114bb189b2236c219843b00c210545ff4bad887210ec0308c0897571f7c3ac833e908b211434a4ba997562ecc5d481a717612eae5d58bad03522f2a5d5c1ab034a2eaa6aec0951f2e04b266bc5650b351e2e1bf8d5c806700cc03784030f161bb25dfc43b0882335a5decbbf08662ef26cbc06300c2365a6c6c43b0882383a603c06700c2301c21d8e4a9217019c031843b1a12058c6bf46178c2e1b1c34c886300ce01946c68dbd0876242c6e84dbd80ca01844858be49b1b186446247eb86621faa485c61312152f8e033806500c22f8c6c6827d1b79242e44d825f1215185e36386990c2e18647604eef84e209cc5f64e5580ce018c6868e45068e17c471b86bb1ca93b0606780cd017a)) (q (ReplayFast.packedGroup 6 0x10dc21880cf017a054c2788c7b094a38520a9c067000210ec00480db18f2038c76080cd017a0cac19383cd078a3e92004c001087a10ec033806502a609844778dc51c4e00242ed8da684c3000421b8e15176200bc0a9806d086209841c985db08450e4e25180cf019a02f47e084f511c60c9a130c0671215054e6ce815306461bac38786ed176200bc000811d08620194031806100ae05e43ff83931ada34046e384d70fa2073c0828e1f09760f8413043939762018c375870f000210ec6b58cff05bf073c16bc1051e4d098613086d485230774793426184c21bf20a9c001086e3852000c79300ce054c00084311d7208d616e8ce682a7000403382011c0a10c411a800117621e4c0178067017a00344028161020a0b5c0a98dbd04ee3c7c37687090e66176c6d98231052212a412982b10152070435983cb0ff90a4605e801d001a02ac20e81a305bd054e0338431019e02f400681531b160a44277909b1d190b5e402811d0862019c1f48d8b190a135c0b080e5019e032c05e806700ca015c6e882d71c860bc478f83b70dd61bb478e8fa90726392a26bc01d001a12747428443a07610721f4c80502c200bc0338dbd04ee3c7c37687330bb636cc6428231057e094a1c9c1dd21290b8606780bd001a0b84252909a86cf0afc049423580021e4c03382350647239416ec5a520fd087e10f821910790b5e072806700ca018c6848dd11c6609dc1788f96852310c40338d8b0946110a11ace3908823912100c3c71a81054e6c584a5088502560e086b280031e4c5d8806702a635a41008d6300023cf416e8fb88003019c0318ced020a01946ab811d09ae00bc2188057003a0034624807f01b6000411a86f70126025415884831ef6354400482310dda1b5438483f9025a35d4289841c846b019c62480db00c633b408280651aae047426b802f0dde1c4c0368009029e09ec6a88d6f1b02176c7e48d75088235f2000c0671892036c0318ced020a01946ab811d09ae00bc06680cb017a00640d187db03320d6c1488d6f03b60be41a3814f00021c5c13983d71aa20e4c1d2832305620b3411a8d5e85230064065819906b6033405e8067076a424c6af8f55046b01940338d57046a0bd406d807f00ae0a443a287470dde1b5c37d806d00121f3c13d8d5107f236042ed8d7484032ec4033806302a633b408280651aae04743c984d70196006478f82f10dd61d04387814f1ade08040d182d718921f6c84981991abe0d6c83442d797621e4c0a980670402068c08e84d700ca355c78f86f10dbe0bc413b80e5017a00343ea80a88403019c0318ced020a047426b80651aae3c7c375870f029e35bc37687330e123c74072802f0862015c0968513040235f416b8d7507fe0fec04a90d11892357c7a78d51212e0214401849f1af50b5e033801d001a107424184a5012a3122100c06500ce355c13b80e50862033405e801d001a006c2698441088a35dc6c085db083a35442418231012a094c62482b1056602a46af82a720ba0dfc0e2415380ce018c1f482d702a608040e78d0884031e4c5d8816500ce019403182011b9e341c70181050dfd08063c98bb102ca038c017806700ca1104222800704021cbc377806d0e5a0d9c78f8dcb0bb6374a1b3c0671bf6176c70342df8a2604b20a9c2d702a61e4c0718bb1005e019c08e80cd017a019403182df06ce001c3858dc319fa168c6c681cf1f2a072c6798e991d123cea385c367000e1e4c22082df05ae2ec40b280e3005e047421880cd017a019c00e800d100a04140e78743076a080439783230e16359c0968513083a38e2003c595000d1d0e5d8879305ae0d9c22084451b7a20140828d850e85201603380631a111d0e0b2802f00ce073c7868f0f068e09cc7158e350bb636b21b3c2d707d21e4c5d8806700ca018c70b8dcf1a0e04146a083a5076a37a478642df85ae1e4c5d88165023a018c0308f6485af0fa43c98bb102ca038c06580bd00ce01940318019001a068c0d581a505ae373c6838c831a8e073c054819905620d6c16f8f1b05a236c46f3800904620bd47ac42df8032032c0cc835b00c6019c68380651b9e380c1b38f1f04ee00043758e310e82424c8338de685af019c0318d091b7a2ec40d1879308820b5c0d5806705be321237fcf091e3d0b7e0a983e90f262ec405e800d015602a432b82df1f72367216fc6ff06ce02f400680ab0152195c0658019033606641ad844100ce12842a88e3b0d66165c25c82df0d92201237fc367019600640e7819906b6059407180670dfe0b7c25a8e428dff020c0428de51c020db413b80011c5d0d9e033801905e20be417a8df72126377a16fc0bd001a02a415881cf020a0594071802f00ce015c37e86ff0db21bac3a1806d1e3e1cb412d90d30522377a16bc1a5034605940718067017a01940318057001a1f6c6948d3b19d2350c05581cf094212a46a28fb9010a12d469a8f1f05e23c1a0a9c3e90d5e16cc1f4879317620594017811d0b460d9c0a9808f035621cc0e18c23000e01940338dcf105620bc13b8f7b05ae380a0a9c3e90b460d9c5d8811d00ce054c0e187db1906001c421415386ce1abc358879317620b7c417800710ba1cb41e48152905f0594071802f019a032c033806500c6373c6838d471b62073c0d282731e1e20ac73683a506fe0d1c1d18e3086cf) (ReplayFast.packedGroup 6 0x33a600e8ce899ff1b343594cfd8a1600aa67ccf4b0d2533d60928efe99e7134c38c4ced8406035a674c0cf0901339e3ef87e70f3e1eec8084c898d961af23ffc69f0b6e1a1c39e87fe990716f430448038d46430a36ac7ef10063b5c36a43f387e60f942ef4247848e08e42f04c6d855e00a42404c5d82ae00aa62ac40f108131260f38113033530e634987d18fbe1d643cf87d0984719ec28d4c1181fe13d2604cbab0d29301e1cc889897d31e643e487df1d9e3acc3474be383f606ca5e4d03f0a3d2ec64f6812916f52ebe7678344975b16dc401491382b614f2485cbad0fbd23be09488ee920f00ac19d89038a1a1a12477c1fb11cb20c482d83ac91a70da436048bd875a3ce434748afa1162fda453c32105d9226636586c090e73fd47708f3090d308e42f24865881e179242ec0530965210e7078e62905f401c731482b8832208612b85e4902f27c40948b7e90173b3c1a04805883212ca401c69f2065200617d832a8fff1f7c34747fd83f606b23ecc12903f632d23eac1fb16451f4628d87cf8cf60d023dfc6a31ff11e4e79b86948f2315bc44c414f81d2053a177c0df05dd12a607e84a882a719440a94747806e42e23a1c6b1115d1d0607a906e8e6b1b24864402d805a1f62004c1eb00111cce01a90ce8e5b1944453470f80b61f42385c37b1d7d1c262f8890c8e0b1934814429183d60a4237fc6c70d3101060208c108df707ac7ea46f78c663b32377c6c70d7d1bb61818e728597193416546eb8d5a1af236ac6790a95169e0ca85588b4706542cfc5570a9f1a0c1bb45138102020c7fa42cb8596244a277c30701ad0b2e32a869f0c8621dc3e9807f01061d34165824f10c91376309869889b708dc13344d787321afa17ec2fd04d912a61e38228894708dc135442387da3f0a1f7c4791f310fa6340860687bb16fc32685e0878b0cfc33d851887270114796436789960c1c31a866a864714242c4853485ef162480542f18d921b02170c04f028900f601e90a51a3d0b7607c832a80db00b403642918232153a132c0ef1fb9098e281855684c3158c77c42358d0a0f9c10fc5c9005508062fd8ca883bb08fc764406d81b63d14036403f807e10fc20141d58c9e172c23786388383042c7e84153853a0b92001c3dd096e3f3437b87910841000603184310002000c0a9843b1a1a339c0318065000600045d8815319ee10c4030843b1a1a10dc682839319f609dc08e90011a1e16940bd8cf102ca202a0a9c06300c22f1a0a7c1ab06cd03ae37b873504a503962af84fb0a310386118870480af0474818402f9f561682004c5510335001e12c85e480072ec40828001023a0194003843708760584001802f1812375471e80091206350470480e51e3e09dc17886eb0e1e3c542ed8db504c608c413282911caa3942004c0030002001c21d802f1762002436485b300ae0804704405780ca37540b08d22805f000c5d8800702c20414800857f005d00f60d581a5187100be2188001086e00245d8811d1c7e135c0a984a31f5e000421e843b176200bc06680651cb2376c6448e4f1b4a01fc1f08f1f0dd6425c2ed8db6800740040008003007a001c5d8816108760414004811d00ca018c0308617105205ec0f9859f0f7e1e144728dd500ae22f45e48e091e3e1bac387814f0755015e0328dd5078e382413b8868807b185c48340038862033c05e84f5000e000421e843b086e019c0318c091c7a14ec2b885db007a1a543f387e90f761e14001403d80ca37542ed8d1c800701946ea8db504e6167c2cc85690005001e5d8810500020474218806300c207540708bd102f6073c00384b7097630147938c031cee1c4426b88191e3a2ffc1ff803d102e433c24f8bae800f07540308bb1023a018c070817b0ffe2f440328be50012000402b834717fa03ac0308bb1023a018c0bd8bd1180a001c41081b58d9216ca075c1cf00ca01845f281051f922fb417880e91e25015e3ff81cf00c201945f281050862033405e80570fa21c440da86d901d603740748c05175e2fb40a98bff07ba00f48688be905a20c9a0dac06500c22f9417882f917da42c45fe40e186460384076c6c907dd03860048001064603b45d8810503aa018460284b7043e10cc5ff80cb017a08a40da80e11e26032c0308bb1001204140ea80010646301425b843317fe08d45fe821f017a08a40e0822b0862077460386b91dca4332076c06500c22f9406682f11d222fb2070c06109ba136c07080ed11a62ebc5f684a91f7108d60308065046a2f920dac07f01022ebc0da8bcc843f01940308be500ae0f1c1db8bed17fa0bc4076834703b6200436c41d580c200045d88431019602f40ae815f17a207545ff8433180a087c16e822a843f0474673852b043d07560308bb102be2f440ae806517ca002406580bd03aa08ac1db8bfd046b0d1c44d41d588622ec408e800900c2057c5e881d507960f0c13086b283ab10c40008061176204740ae815f17a208d460280cb017a088c0e081d504c340c479941d58b4e1aca0e0c1a3096e018408280cd0196015c00d81c1036e0e141bf8baf179a0a9c07081d517d20bdc1d18bfc80132ec4030800904c205845fb426180c63402004c06100122fda0a9c0cf017a3dfa004c00901c6039406d8001087610dc21881531be237b463582e11ac1054e00480db0002)))) (q (q (ReplayFast.packedGroup 6 0x1b7611a82f706fe3f7436e442d8812179211ac6531f9a3b240ca9001085a10244e5823494432dec3238a6493970dfc33f86810b8616f44e58f9f0d720dc211ac195085a0fdc36e82351e1a3d64372cfd50f923b3c8548de50cf6289c77c8a6e846b06543299001085a1b741fb82350bc2092c12c823d09f21b943d3c5190f4e1e943b087e71cc108d630d860b0ca63f340ca9001085a10241fb8191046a1a7c4ea8a198c160fdc34a87df0fc21d643cf80e51e1e28642b287c89433288477c8a6893ab19ec33983310d1e1f7c3cf88c181ca14642b28ab4846b0fdc4608de7046a1a5427c90188dbb400476486cb06fe194c45a89d50c16178412582591ff608dc11e83890d6e13e430287eb13aa2c345568ce9067e1d5c36e8b7b0b6e2cbc3088a1893ab2dfc4ea8b0d8d421a7c5b549d599d2302434a89d50fbe2c343cc4ce986622ac2216c1950ca633a42164c838f921fbc7678ed71fda367c55e4aad8d121a1c556442d832a4004329842d0bbe179c2e18258885b0654800818d06fe3b24329861b18c209647fd8029067208dc1cf86b71aa2320c04e842d2109402e75e8534900b194c0518804a00f28a43088b3ca003194c00a80a308323542586cb0d14c93fee7a6825906720dc2372c5650abe2e0a28ec6e50a393fe6198868906913f7e0b485369fbb1a042e18e0e9fab15942af8b849fa31f7c3f4879f0f0a14642b2855f07562c3a586c6471b7927564ea824f142a157450b401786fe0dcc1ba801706723e7a50fc31907511fae5598b0d143e1fac5334cab970a13ec5bb49cb832202247368cab13963e527e6c087011a02ec06490c4902b000440a40178112005c7d74fc99f220dc27cfcf9f1f293ee607f8efa99d302f40678ce909ea12aa434c869019a0a7c7ca4007805200542e080069f4b13242658e4e9f3f033415448b59f3e1cec20d841108160dfc77285011cda22d47ca80891f2e0e647d748b5819e22d436583991f4e1acc2eb8fa49f5f0dcc1ba808b1f213eae2b88c069f53022404583749f4b0334690866a9f3f0e9439d841b08160dfc7728f970a0239b473b8f949f3714043424f978176031411590ae9f2b0dfc7c8802b0322383a7c8c339067600aa7bdc089010e072279cc37501163ce2717cebd08fa34a429e466d86823dec3b08ecf0cda1fa43e48e2f1cc63d127bfc39907a53dee1a0885b1d9e38bc7ac87c89eeb07140e480f104553d961c486c09eb31a8434f8b8a9eab1a8434f8ab89e971fa47fd4f458ace157454f4d519aa212c279ec4b101ea13d279dc2fb05513ce636583991da60dd479bc3070d7d3cce35686be9e5b0dc437b86849e3f105478dc3e508f52d8e5b186450c8e296a78ac4d916711f3e3e785489e1f2e243238a6c9e1b2e6c3238a7e96cb2d94322864714b92d9653e864916c93c265b1864516a93c1e3238a389dff08541ea4ec384963b0c197833e9df3093c19f4ef5830a39ba766cd770bc531563298c549d93194c6314ec19aee179275fcab50ac22a8275cc23d04b12b2e08e81f3038928be5658a2f1d67093c6cf4de58d42379274cc7991d231df41d64e8d83f638ec0d94ac38d0e1a245614e89849616f4739c60b0bc508d60158339046939b619c85c30d09396615f834496c72d8c3248a7a9cab15a42b389cc9ca310542924e4f8d8e1af2405c80b0cda19dc42d4e4b882a1cea485c90b0d29390e2b4855d13bd38fe09b852a9c771c9c3958ecf0d5638d633b83409c63159c7f947fd8ad21ff2717ce2f0ac215745ae4e2f970a159c5ab45c98b921a12715ce2b170a158c4f44e2b8aba15a44f14e1580d6059a707c37706e60c141544e078662216a4dac9b30aba26d245ec1fb1179380e340837089ef13dc3494e01823a20c2405cff30f9219cc4054dfb85320baa6fbcdf713a2159c4f44df78ade15a45ae4ded823a40ea4d8c9b115fa15bc4da49b18ace15a44d849798ade25e2530c053009e14a2434c8690551275652f855d14c1274e4e9855d0ac627524e9cb690ad2274a371c6e30d1d36961888da48fd70c643f549dd8ada27726f4c1250a3521a62e188689bcf157c2b28b8093bb157c2b289dc9bcb13ec8544ddf86621cf480e4b518abe15ac2b28b509bb7049461c4dd385160baa6e5c0250551371607880a89b8721b42904dbd849e286a6dbc5e70bc210648104db187123bd25d7c24b175d36b62a9868497572eac7314da7811e06ca6d2c1f30759367e198833e8b470dfc2d14d9da0aa1aaa6c6c6590c05362e82086aa893302443f8879d093136160948c389397018c29e49c9939636144e4856713a936162b4856f1691272e2b585650ada272a6c0c04b015535ee18882e49873229461c4bd98cf6147a314cbd90c5135de125833e9aeb1d7c3b087a50d5619d428f4bad8c8a2eb26b7d03f0a4135a61f584c708f5358e75b837103d2066a5d5c331175535862de86849abf127425f85250a0a140c2404d5d897e13d26abc90b0d25354624084bf096524960fd89249a930234292852707ca3dd26a3c0270901351620b90169a870e0482b4d41871620ba69dc6c70d81233600088cc916b000445a48c18002230269acc610bcd34a6069815a9a470bec1574d1f804a009c15780d5090131b606880d318d9347601380150285339e67386949a1f103c38c4d0b89ce035a683c1250681) (q (ReplayFast.packedGroup 6 0x3b5c2a4402f9dd60392003c00703a621e400381d3005e0dfc15e819508010af645a86cf1d9213f430c84ed16c6184c1bf84010732301c0c681910dde411c2b8859102b619ac183830106160dc41ea832f03e60af43908f1509b21b5411a894a8e433ba45cf8f55174a0d1c5d042bd8e421a7c15e472196a62d2c11a894e83a7005c0e946d589b22cc2312c9d50a3701340e44235824a21b464641d3800e22d401786c71d921bfc27e86190c262d8c36a869f0d561d840e98abb14da0cc428d41d383a62c2c580823515f1074e34f86ab0ec21c8423387a30c4a29940e98a508f472de459f81d389f6074a312c4670d3e1fbc3e087f10f5e1aac3b085b7175a189432c8e4f0dde15c41c485471d0619ec159833e8e43296c5528eb314211b5636a86a117111b565b186ab0ec229ec5168eb3159119b644885de8ae70cbc6bb451b9df2289222fc55d16d900be00386c71d92147445a8b910d3e00bc764801709f900be355876114e62afc198802e87fb0ff45ba440187323ce21fec56b16b50e4e264847a800f005c003428d8ace2d32126c5bd0cd906260928c8c805f0cfc1278a28800f001c017824d03122e320eecf710c0507661988ede83130e4c27d88b509fa3d645b287f10f5e1e941bf8de50a36047408f812b0802076422f818914ba28ec7378e7b107e06142b881dd14f106267ac8b650fe21ebc27d83f708be1f24767837f03460d6c146883f0daa39bc1fe8e7b030a02042b8857303121c843d186151a42210435686bd0d8207140e486670cd20e847f547a39222221236acb610b7a1854766428d89f63d645b287f10f5e0dfc0d1835b154e22844518e6f07fa119c73d81850ae215cc0ee8189158e1c845d6828d0dad117e19783310daa3bd455341d989f62d9445a84fd1eb21f2476787f10f5e068c1ad8b5d1212241453a8a1907fa39ec0c281d90daa0624197833f153e1c82200c8b509fa3d645b287c91d9e28bc53e4393916a2dfa126c007005e093445a84fd1e1210043d1869f1102420c85483f71fe61a1c55b85bd0c2a109c2f186070726117a3d1cf09157229ac1988f4b0ec20cfc1278a2289ff08e479d4401916a2db2126c007005e13fc27d86a1116a13f4218837f0f461fc43e490831bca1e943d78ecf0fc20fdc28d811d023e04ac12687b3030a3f7436a832f0d2a100419f47b389f639bc34986951cc23a2456147898b7a178a126c3f706fe28d412681851fba39842008694849b221c4448fed07be100c3c486d3049a39823d1c6a1146d1b561bf8a568cdb109c30145778a92153e2b886c083bb3f7430a84270c0e14d40ee854e89ff1a8445a84fd14aa13fc2bb84670d421f243f087ef0f823fcc34a866f155a182c31285bd084e36322bbca5514c62abc19887c91d9e36f419f44ff916a2d3227ecb510fd511967d58546805f001c017423589f6119c0e9c3ff09b2146424a879b0f4500be0d1866d0daa2d4411a8b651eb21e643f886ab0f6e1e743d2876111822cec55e8b8b11ea23e45378b5707fe13648548521005e166424a84fd09fe04ac0e984650aee22143d948c196ca1aac3b087f10f5e1e940d18b6709f60d6c28d8de5023e04ac1ff83fd1536233c4658a53168639ec737857303121c84442c6d7049a367a200c24b1ce508d65a88a9508023c2411a87df1cc63d5454987f107fe1e9446088818ce23fca200ca950d4228dc27d86a106b608d46f287f10d56420c3ef840107fe0ff43d287af0ec222144408a971466146c7378e7b023e15cc0c487211cc22a7e12686d6952b2a547848b53153e1a7c8414a958d422a5451bc643146e1a245654a958d42420c5524a698d122a5236acb9510d21474534466d916a2a8c52a8b2f1666299c5a784d916de1fac58687f1169e2df4233879d092e023c55983310d561d8401781f31b3e19b415c811d0daa06140e14b2f94aa1fac586908315612a8e52a87eb161a2ddc8418aaa946f2a8c3248645146d2b2e27d83310d261f7c3ac879f0e7a0cfc07285b521952a8e551864714692a5677e80e494d32d443f887a521062a8454a8ab507fe039252aca550c9219145314a559696191c52a4a579c1e289e00989d48f8f13ec3e34a1996ba32ac5c28e6f172527560e281c901e202b24e5c0130052107211ac79f0f321a8433a869f046a1462434c6a10d3e2e023f5c7eb0ace15745a347eb969215845b446e58ce242a236ecf4b0ec20cfc33b86731fe5147628e86450c8e295a28ecb590c9229c211acb5307fe2cda003c007002f162480640078ca6005c20780071d921b2c1bf88b520023544043809d10d214742f2824b1f1609647fd8185031a006c1c4839f01ae137c2558463046a3c347ac87eb1faa320a11ac653002e103c76480072002354404388690a3a17942ef8259003602741bf8f8b031a3fec1cf80d709be12ac0c28c550c16092c45a823508c6302434a83310fbe1eac7f68aba846b2ab42ef860b046914761bf86810b860dc47ca86b9214d08d62f2824b19d23c8200bc6dd046a0bdc28e860b002e3c347ac89cb07ee1b924e5c37f1e1a0bdc7ac8fd50f923b3c7ee86531d86179228ec23505ee40041bf8fdd0ca63e2c2f040178dba08d417b900106fe3f743298ec90d96272c1fb8409002e0e247c585e113aa147433a8a188a3b1a5428e8acb1fa1272e7ee8f8b0bc9) (ReplayFast.packedGroup 6 0xa9a7e5c1e906da3f2a84dc4c9191d01be0e7816300dd425e29f819aa12b42747655093817e034c2784f1b897e3c6a847c33706c1422e0f58198a0ef014c205802a9857020c0408c2aa0df06ac4f54ab98052009c55c506d808a096432a85de94af295c1b84f7581f6115c27a804109da12fc2584ebb8d9a16ca181c5bd0c26178211fc23f0606099a0f0cf7503c20712021c0431d750e4e1f283929e4f193480846db869a3c9c02d86daa0d311c42ad50678af6155a82ac30b04d9412e094856d18713c9e1a4834d03b63c9a823c4c908f140fe3418536a06711dc2aa500b8a1a14e2754cea92015127e24f904aa05f1b3434c50298b123f6a76cced90a914086516901d8c8a284280cc2a3052a001a3aac1df011203fc3aa50178a5a4272210c24304d500fe242803e87c312ec1f08420877f0efc1d986b28e1f1ccc7f1870ea02316fc31d4fd79fae1df2706cdc7068e3832806c3890a9d3ff63dd85710b353fee208865510813fde2e28f4a9fd7159461c4fe990623b440d64fdd87163f427ebc76f1fa13f5609488309fa30ccc1b04f29866e0d22037c0e303fe3ca403744f78aca13da6cbc3551b2d3e7e03380630a12162429e45218ada14825f8cbe10be22fc27cac33707160d227bfc37d1fed3d6632a8f55a18e17927a5c6511ff93cde3418538829f00d40a742df82be0b7a761c6cb1d8527760538fd693a727744e9482b8cae20aa748c653205d054e1be81528e8f037c3a348a98c9e22a26c9c6c71e6d20fe32a8d9282a31a7c41f405d80ba054236cc05b0db1332e0e68cca9cb33964161c6a50586427c7484e598f321f243be8ecf1cb20eb2190c321063e035a79cc5610f913cde35e830d0d813c8633486be9e2b04a479a4f0980a2107277ec2611deb3b4479a4a2f8d7e0c1c5178375022e066a775c12110b53ba6180908e9d9b0e741cd80d691af1b241cd86bf0602235a761c37b1efd3a260fd85690b3539ee3088a2c9ce72e6c3228b6699a7334c5fb81611a01229e04d88a69cdf011c03c4e61809a01440e14e2f8c761bb43044de7810e02342584de58a72133429b4de18b82102c2ef4ddf8abe37926eec3830432072a6dec5550ab6161c0f580d69b333dec09b8f969b27170c12a85e0848f091c1574d8d83be3c02692c1cb038e043483d4d21832604bc0e44bad88ce2eb2675c1e303852f3e01581911f5d01b65fb8da900da09cc6e34bc5851e1efa164c28f05912eee6758bcf178a2eea128c2511e612d961278b649a170acc1d44d07881614142944ced8c92191c57f4ce98a023512641c08901160dda638c6af03951dae6ee876b1b252e4e0468b9298cf319c6f08c6f05723682633cc7105660afc6334c7198ae0ad46cc4c5d8aca16822cfc1930b3d308e17d83010c752fae06082a6969316fc2f08b4917a3014c2ef47eb8d0208ec3f54ba583ce044c0ad4ba183d23c025cfc0251fd12e4e1f2802a971711fc2e083e50bc91c065c58cb50e022f0a5c5cb8b178e05946784b8b82be05845e84b7d82f6018c62e4b6f87e211e25b5c3890eb71d6c19f4a578d061a0452b4b6997ee37cc13b8dc6899b13342174b65943e416c798447b8a22064c23d83930ab511ee2aa855708f6064c7564b61831e155a24dc4d909352b0e5618cd4957b2af45eb8d251b110a16127828496a3093c7984b4f83e214ea222c439088a2fc25a4c5bf0c7e3d342f04b3b82ae143429e418386a6060a55ecb3b157921560008854968f0c2c1344b438ace2d0a1fec3fd1ee92d0e26c85a0967709f41388be0966f2fe46fa82771b912cce283802b0266149a597c1cb0392080c7804b0d86663022565c0a7095d01b65fb806d18f52b0e5618d02958f38346f983a71ad92b0e0b08bfc957b36ec6928bea95730cf41f34ab380a2050a38ec10f0e392abe06180d304552a9e08c86849547083c6764a9b85ba36ec13d8bea87fb07940e243f58a160fd2146c3fd0aca0a3254bc685022a14e253ec4d9154d167e288855685bb09e41418be0803b0e142df8651053a18ec00e81950b3e1aec1ba401d954616fc328829d0c7618fc2658a9b08f20f942ef801d1d1e2a5404683850cca197453e809b05d20b7484c8a96954f0ffc71e4a978d661b1c54b4aa38ca22a7e1c28f8695372a542df8651053a18fc046863b070a029c415889308de0bac1808255065602f407e802b0322071a54bc45b0c3529f633280d7074229f254ac6511d6929f60c6837494f7143c23d4a798da2086486444e9800e20cc003837f0afe3edc39a907f07420e7c109881f09d129d629c81ef0a6929ae419800689d31b242748a5d8b5616cc2c1821694af0fd47c84a5384261cd251dc3991f6d28de36882190b6528d6366904694670dfc1d0818d06e528be1cf8f3706e113a627484e101ad171e28083310b8d0af615e8e2e8b8f149c08e8ede843f1a142e3821e94331a0430149118b221af2484c6891bbd2416435851e83a7074c3ab48f98662341a47ac1250f923b7c3d08c2288bf159422f48cf8d421a7c53548cb8d421a7c5c448c19de6416c1a048b584be17ca451c6c70dde228626886c089bf137c68548898c161bfa443c1c5038e2216024814290f30c2c638486d866208d23f5c5df00a609623e0c6190dfd1ece1f8847e8f470c1c7d347218a161a1236ac00111890af6264847c83a7))) (q (q (ReplayFast.packedGroup 6 0x2f7e5ef8c011c710c26184826c924b24940fc81fd1371249649289448dcb15943728690a27f16642a384d308c612aa89ec589064635a4807513b800e195c63143d38d960f4a813c68b17cd3e8636883831f42409a89cc5bd1d2144de32b90089fbf13141864e45a06214047ef4c0198023912290c1290a4144d6094856d035944ce329846d081212c26dec17700f52d866de847501ae162e2c58b608c8319747f086410ca21bb27e7c1150679305e28190310af23f3c60b853702d216b27efcfdf0b5d44c607e822aa25f43bc1f6512d8a72042c53a512b854a0922894c33306850f4e1e986c09ddb3bb41a451278c9e318a892c6890d21448e1cc83d3180d36263268d88a19f1b2c1bd90cea2431a8c19b873ca23f1624284902491eb159447a4f798da23de22fec5fd20a9160e2c186670d79447620790ba87a71b2c1e983d11dd21afa15ac08f056a1daa88dc3091f4502be07880aea2333c943605117809e012c0e4511583c608a406083a299fb044467e51138afa16b4888c4c10a75358e1be829d21da00746b1510f821a066a886c0490155326631f82eb0996326216dc64f05b5442e01482a7055a0c1c0ea510986da0a42883c04500f14416328829d06fa0baa881c399114544061c281c4824715b40915059a0b20dc287fc56d1385048e091901ea1fb1f145c150fb804e005409e50f9824a04844ec508d811a132484650d7824227c2868c1eb1e012d1e5a3863aa04f1b441c1902698032f7c2208c00a143195c2784e9b82023a6a0b1c1631ad93bae1988eea8933192424c5091858e3df419f5089881a14aa832c6550bc93aae7558eb29e5f194414e863e9e3722a4203802b0b9a0a94778c4711f653ade07a80a89597195c565430d861a42426e4c15d02822eea6d5c38307a933ae0f48cea8e7303cc16890888de31284850423189e23bc427a405984e608c4018805904a61ce43784d898b7e17925a7c101169d338e644905e985f155c2404c1d855e332415446018c021a125a7c3011e5d0f7e84e82ae83db07b45a7403f87be00fa22bc3e720c9039e22b807a80b3039c02c431d85660c7260dc4c921a1305e24e8f1a97ff0e1404d81ca97c3287c82d8ef8828f04dc0a34bdf97be2ffc21d8e3c97bf10cc21b8c0495cb1a7c5724bdd8a0214da43ecc2f10f92cde1be8b3695cb1a843518ae497af305c66d4bd597aa338c2448c1c97ab123c2428c1a97a700542174737820a1b62386c70d0e6d0a06028814484f709d46d58dc904e62fe213ac28104f609d45eb42819b120a045f04b379d6e07a41b8420b841616ba54dca9b166d0a0e34283690c7d066608b819884f32f745e9828304f22f745e9828317a92f4e5ee827f050209d45ef427984f22f4a688c0f917b3011c03b443f887e3912487c0f900f522260948bd91dbd09860fd8260889311242ef485f9a22182c44485bd018e0084133885e91132224433860f121d34464648d1111113b5609490d69b0f194c6c34ca39cc63b5472e403d807a328a6c3c4151bcd34463088866994b021c0458eae9937104439d4c95810e022c35686af05d530f6046808b193515062a08c94835330f468881a919490a0e13d82830502361a87bc35d075143d62b486a303f63a6261fc6531f9a103c6f34c19835230fa3edc7db1831136e26d8d26a1e7022c044837d06e943c61bd83749113222448e50c98b8a43226dbc6531b6d43be01480270679431e32985de961f16f48694ae3882a431c74849a98d3e19142b78798934f26a45718569134d26a62b1855d135126d64da85690ac62c3a876c5bf004e0a7419d8f4b1f323adc265819708f1208632a841b104143ae14e837d02a643a617590e781e602aa721c5c304aa3a425c0ce4313ca158c5c04d5f882a1c646af89dca1cb162435e50e38ad21e6249bc9370252247a870c6890ea6367a86fc2190b5d12962528fe485af076c16b50dd81fa0bb22c0c20b0b0216ba4edc12513b5087610e85b29e2319442e2863a916b1a2c45a47b59e220a122f9c3310d16097c77c85f30f6a1d5a86dc64d0cd543662e2865d0c7535ee1c58e5d07520a2c6bd50d78ada3b7a86ac6a31d05434e11f8608a1a30fc42a68480a19f0e641e850cda13a0aa2865c2991d6d432632e86028163012405850c58caa1782794c4411bfd3ba62688ee88b4f11c42d34dc18b261b026d1c65d0c0936462848b6e97cf097c7944bdd9b222f9c5ee4d919b2209dc1398da29b23364413e8dc0866b0cd41a0478d8d62071a234c0290042006c009837f1f91100e1ef84690f1a100a85fc501206214940288fb4a17340c402885249b5b36b41bb4d1780a204f2004c651053a0dd41b88681022e002431f4c2fa172345c61750bb8ca6179a85cc1ab185d37d60d581a518512286450866a9b770c1c1574d1b8d16097c7ca46e99cba0e2c3744ca1994236ac6fa82711b913286650827f04ea36ea650cd9b04f2362264bc6cb1d9a1b02627cc4f0b55311e2b68798986730cc0d481a5188d30ce61981ab1a3530666508c18981f325c6074ca3983e328c0d38cb4994f327c0d38cb0994332cc0d38ca0992f325c0d38ca6985f310c0d28c2e9a2f06a468b40eb806e0afc075874682c72fdc0b18d00a1632e7c09e50af804a04f27b6c5bf0c9a3db2853c71d02793db66118f6ca14b0e0c0e3509fa13a) (ReplayFast.packedGroup 6 0xdc06f881303ae09fc64d899484ff3cd43af872904c2326c54941d7807e00dc06f914b04160e144e98c39000a3cd43af872913b209845b640df8416452c1c08385136a001401f80df19362be206fcc39160a3cd43af87a506663234547868910b500de1058381163200fc0028f350eae3c8c105914b070a279c01b8187170500de7ee8abe800b0df41058aeb07020df4568837d070a00fc00280df0fbe1d6401b834081bf398c4c8403786622642002d14b06fa0e1410589a7007e07ec00283ad19f21df43398d4e800b07ec69583890d5e00dc0028345091a1d7a002c80b03f634ac179827f01be1a4c33983410ebe1ca43dd81ad03663fc474485a103ae12e424883bd000a03aa06fc7df0fce1c943ac87bb03660cd42d0849101d500de0fd8d2b05e6202c1be82b10d2a242c3ef87e70e4a1eec0d681b31d1216840eb803701be12e424888ab0e0d153e0d9808f05c704c41be8ab90ea2437c84e82e2891b1b043dd848c896b0e24360848d8ae23a22201c65d1fc10d7e07b8f6e807f04748188381007e0d7c585438d8b6a3c921afc38122960e1401f8129136613ec10589b5229a0ccc35186b106be092c1c6860b0d2a1f7c3cf80e507ee41946c485bd13721ffc4db438d8bce349c2f083f7136e16d4343867c86bf0e048a58385007e04a44d9914d1e621d7c3b087a50fd2039434a869307ee153c343835f136d0bd6343860f0d1d00fe01f8129023a40c417a8ab086bb185469342d396f619145a6403f870a047481889d9041600fc1c289e6859f1edc3be81fd071a3bca01fc37d22960e14357803f071237040ce914d05ea1a341c0896f06a634fc1ae8de305a60b3c11f81279b5237cc1388dc6807f0e144be914b070a2784093914d06660e1401f8f3118121d7c30787a501ca0fdc4f5835f8d62210201fc4fb025604942b281270862453419982b10dea100c13f90d507521df43c1876f0f3e1eac3dd835f01ca151c2cc848d007e188c325878e880713ec2b286a30d2a1e4c3ef87e70ede1e7c3d587bb06be03942a38599091a188c25a84028deb0bd408e868d04160e141be83810d5e15c4360891f06a6446488a815902f9049e09381290dea1caa4cfc61b07b91cae8a5838513c11bd60938129229a0ccc35182f509f6153c34a8c090fbe092c3cf80e507ee1cac37a87f38b7a4192395c69504961f7c343873d0b6a419237ac385133d153e2a78385138d153e1c2861112f9049e08e9031024e0e144ec438da01a166a093d14b023a40c45b6914d1fae049c8a5820b070a047481889d30562061c3959053166207ec0c387bf071a18442a78f310ebe1d6439487bb0efa3f945a183ad01be1bd22a7c1fb030e1efc1c6838906661abc87a86930ce21fcc3db854f0b351fce3b787ab06c61fcc2a550f583f60ccc3ef87e70fd21c943b787bb0f0a3f941b18b43075a08cc075505383f60ccc34a8c090fbe1fa412587250ede1e147f28363075a023c8a74fd784160e1417a8fd7025226727ebc20b023a40c417a8aaa8fe7188c3f947bf9fae0eaa395c6a321ea20e435587bf0622092c395828b05c6023c7f24f2587ee419217ac11d20620bd47924acf8b6e22d2417c11d134a04a48188ace8dbf103c6c442f58416452c1c0838505ea26d435186890dbe04a44d984fb17562424349824b0b6a1f7c3cf905320c91b7e1c082f500ae2c2a18ec9bb0242251a17ac3370d120e2c731882f217a1f7c3ee87e905be1dbc3b187850e2e39741a483a90dbe0bd4074831d175545562658478a29b0df41c2811d206245320aac4b502a9453e14591548447003400c806104452fbe2668beea11f061c336c129229d113e41f866c8893113c22441d3830e074c79a4ed98ada061c27d8ed9211d2a067ea8a809e4b0e141be914c844705140bf420b84461abc2bf820b06fa0e047928fb6a0273b1c14047cf8ac606b439387231d9e3b5c3e74c4f8ac6061c0908ef50359088e1c283810d5e088a073c0fb01cd088e2bf8c4f0b5e088c7efc1e31b811cd636080ed1fbe1cd2695c3ab0efa1dfc3ac87e12025276e6958c8c92b3256409089da92b325640948928a2ab0c4417151538a1214da8a8c6a30f25435e86b896c81bb159c2b789e6812f037404b514b86fa0e04357914a912f311c3db83ff09b235bc2d081ab112d048e090856d024619ec76f50c38ada04a48614f759eea12ca8a7cef5226945365708adf825226b24d5c9ab02522b7a8a1c5092285452e2c482f70d8207a488c51498d3642fc29c4925924a2c5c4f281f712c1451e4b1894703f6249a3eacb950faa27c28a0c50922810c2e137826906163c9a8a2c86b0685450e2c4914185ee44ee7ec8536a01f14242c490e505ee403c7ec853d11b219746b4507d8b2241f20cfc117033d437e098813900553b4e7d48ed28c8317143204fdf81fe3f7a801d127227500261be80089dff0e0c77f42c98c8e0b227ddc1e51f7511ee012847a914f0e0c4534fef8ada400a7f2c5691fdd3ec636890de808705ac0214da38b8a368a24fc4bf093d160e364858298a719347d84c2b80fe30aa600c501217106860f381a0894b03d42524a2f873e28ba001c43300052f3e1bf8bce88f7004423d47a387361e8a200c37b080113be3688c52899f18e431f84cf09dd1dee0788fe48ea3013c3bd43bd81be1d421d8c3b10779)) (q (ReplayFast.packedGroup 6 0x18413e827117c9185e3508f38866b0cc419a44618d423b7a16ec385014e195c176422d870a195467f41518c8e05420c0c18100ce018c29d857f0c2d06061a98845104e060473b8818830320540c088ff045a209c16e806700c6018429d88370f7e15c40f9811d1f3e237c446855d0d120cc44188fc50ebe182c3dd846109a616720c0c0cb017a018c03087bf030204dc11448159cee2052116c8270ff623ac030806303021efc09b8833045921ae1c583aa904f2114435811d0f7e209a43cc347101920560318061102921ae3fd891920fe3fac2bf88fe902b20540c0484582ba018c0308019001a39dc42248559c1a3402422c14319a520de031806103012056109822285bb018c03082dd0302058c40a42dd819602f416e822b1066018c03088151b2a334a16ec001110607cc031806102fe04743fd88cd0d1222e4032806106623f1447282dd10a920be32e8608902709f45f2480b8d0614443ffc2a506ed146e028851a8feb1a141b7909e8f9f0dec1cc8fa922451f1e76683d28c0f1a04341860710f228623dfc06100c605fa3dec6390c7e0c1c84f47b1881e431a3c7c24b22391de66ba83410cee19ec5e4476d8c32104434c86ad20a11da673689068ea71c7429187508a831fd41a641a98b8608dc2f041a58a8206a40d581a5184d1d262638d90887f070c0038f0085670acc628441d883a194c6934435886a10fa3a2ce411c9a10cc729473d8a4204a48a24735839e076c6b8472b80fe021461b47078d0a1bd62a684c916dd065e0cb8f008db70c6453f44a38a0e14a2226c4a3089a185425146d7a1be14a2288c5110a1e00aa33ecacd16460e2c57a444d889a08dc339c5bd20d9196e4f68645139d113622a8f73094611342ea86028c973f0406a81f48c5f1b2439a428185c20a042f244cb9e5e132c7a545778ace25e22bac6510b9a0a6c31d454f86fa0a7475745138ada12f60948d9c832f41641bc40dd81ba273c2b48b5a8237065c288811a833307a41b58198897302fc06984f4896b172c2e690de891b2fbc75143618ade15ac4e04317a1f204a449342e38cfe18bc2ad42518d7e3ba4360420b864a37c20fac10109e904ae36583991b55047e14e8f26816f029c32b8d50812f394433f8e9080af06143df403787ba103c30d4005800a0e1401b89f1041600148a5803702560df402b8aed012e19cc08e84b8812f2e140c381290c95015e002914b006e2e3402b8187000a00dc752405780ae04a409581fb000a452c01b837d226a1c9c76787a1191a3c545744057825607ec002803706fa025c02b8a03016e250c090811f06821d7c38d8e1519362b5205bc37d006e001405b811f86622a3205bd031023a1404292914b06fa00dc00288b3116204ac0fd820b070a38ac1a08a8d0ebe239439483110a9d015e01b800522962e34095818703f61abc3df83890d8215c402b87ce812f00145bf8037825600dc1c2837d0d5e0b8c04b81f5016e047c1288ae085273bb41d542518d5e0df41c2803702560b8c04b81f5016e047c0fd81870919047e0fd908f0252188c0948831151502de0fa812b070a1abc1be803705c61a6430589d9134625f44f589ad071613ec19886a10d16346c12f87650ed21d9c3ac876f0e7a1f0c3bf8d9f068209442898e5d0b7616e42db83a9023e0a4c18b87450e921b5c3bc80b700be196c2fa41f5a2960e144f086af06fa0e1401b82e322962db404b812b03f6452c1be8ae71e2a1d643be83610755025e8a5820b070a1abc1be803705c6274c09582b117061abc1718aeb13ce061c04b8b7115563f743b88a170ece346a04bc18709f604a48478f1503ea1d5c3af8ed70e521e947f685491fde147c25e84890072025c2ba87b10de504ae1058381163204ac8a58381162504ae002812b07022c8a095c6af07020df41c2803702560b8c585412b87020df41c2914b041600dc095867d030e26ea095c9b50d5e12d43b284fb0d4219f419989db046a04a4095811f0aee26dc4c988370f8e1a2c3d689710f7a097c2dd85b90db519f64d2882f1502188e4358c8c8aef15c44ed81290d8226dc4c983890d162f9c4b844b589f61dbc3cf87ab191a152441785711eca3f42171c6990a021cec8a484b51572112c26642619fba428c68d403f83d6067201bc381000a00dc591820b000a0e148a580371c5600fc1be86af0c4615dc280826115da22c445981fb151a20c4472875f062219f43948943036640c404782e30a4919f63ac82ce84c300148a58037171a00fc8a5820b000a00dc31186731dea0982339cb85030e192e56088311dc23f722bbc623041600141c2914b006e38ac01f82b11d4e1abc79a87570ebe3b5c79187290aee061c5c645779fa21ff41c48b85195615da311c005006e00fc094805716fd12e68188b76891b123455844b58a021a6c85f8536891b0e2c3b68fdc877b0e2c460436187162aea06fc17b00ee03e407d8e08807f0e1400289f1006f1abc26e400581be00dc002803f108a18441c08a0a866b1a247e2427f8ea63cd20ebc3e320fa10ba06fc005066600fc8a586af1e6a1d5c76b8f2301be075c13f8fc50ce243f42b1818706c240342a4427f8d5e00fc002803701be075c10586111451075e79a87590efa1d7c3dd84b51dcd037e01f80051e6a1d843f48037102639941c2896e806f001401f914b070a) (ReplayFast.packedGroup 6 0x26cc2ef4b77882238fa0bfc71d02fd2dc66c082e88fd71a043f54b61a20e39bc2f34b5b882a413c72847eb8fd617821afc17f06be05f2592c5c109192ba68228fc3095908a606180d3045122e6094901e815b0044056453d8a0214f2446c5090b15010e021853890eb140c342445da17200aa226c44d08b919a600282ea8b0342e445c4417882e149c292840714b9105e282850714ba105c29541d38ac6074a10ec6c90b02223410e45858d9221d42d785851119199e334866701ad270e2b28dda937f2e8c7f9421f8a16087a42ccae9137e270a1b0c85906c22c925a7c7591c0240c2482c55f09f6241479a4b3388ee18e2597c385165b029c0e34a938f0a2a4a594d02d182d286636882191b5527060948fc48f7f08644168a191f6119863df89c10ada158c596465f8cbe198406b4b278ac22ca2582c8a10d7d087610e80d695db140410f4ae98ac615bc59349bf8ac226fa4e2c9c50ade15a459449c5938a159c4df448981823a5a243c65d0d890eee2c880d684a31b2c1dd8250890b12245748487090a31ca574ce11091e31da244cc791c3a1224709406580ca072256ac24b15252a8e6cf88310496047454947b988e21ee21dec33307792a4e6b38da505b92a3e1c280a7165d1d061c28740951b446467586c093a73ddc17241e1974a078210bc9d3042e3d9c06b4a81818a034406981e903c620f44e984a70f1929ee1aa87ce90171bec0cd833b1e590006000880a8ea700043a944a38002128a3e3c0010f8d144600085108f9f00043e746d780021b5a25ac00109691da600087688ea300043a842518002094252ec00121bd133e00084ce889f00042274a5780022d8250cc0011f410f4e00083d2942f00048464a03800233f24e9c0011815087e000821e936f000478c44578002115a4dac001169d0c36000830c9367000480a49078002241a4d3c001192d26960008f6c9327000483b497980023f224a1c00114ad0c86000832092330004766475580021d5247fc001179d23de0008aa291d700045c948df80022cca26fc00109bd23360008f90918b00047d748c1800236da45cc0011a91224600088909167000483a489b8002421210bc001042d035e00080d6911b0004735402b800200aa283c0010a0d221e0008e668c5f00042bf862e910307dc1d648798b961c8243ac0010d922972431c57b20ce29ec2ac439d8b120e7242cc56d0ad626fa315c56d0aca27121cec3832092142469d839d1c9e167c814905702b618ac6b4853c907b00040699093181520de32b8eb4905300040538d670e3227743aa81c8903b0ea414583111125206644090a89023195c6a145a199e61682406c52d213d201e1578dbb060a1afa400c5c51c5d1efe2af90fe8f73193c20147418cae029c17546eba192368c74786408c5f18bc3fc46d5853a380c79746bd80023c6c20b88a882370cec0ab811a8b4f169c1b690688b4f193c23886bb0c79060681285a70cfe06022d1c2130f150336066869f168106062388ef11f961562066c181019a14242c482f7064615541f584c7085e1974033905f0d8913de0008511206600aa254c37f206d0e3e0008f8084f300042bd88750c5e089213ac65d1fed08962bd906284470e7c33286be819b1a840668b3883031a8459c40cd8b12301c066413f8cba1af2067c5891a7503363518ad28197194435940bd8b1214da037c0010b46408c14c851080cf171432e86eb0c7501966c681ca80c71a8473c4061880e1492018c0fd100100360808f608003000446281811c16003200dc24b1755003600688628033049442c400d8daa39dc83f857100623d4c0c080cf019a032c032806300c2006400686cb00ce01bc05e8145003605ec1e184a9076e1acc13c8fa70c2a436a05ec0630062088a037cf9f019602f4112806f071204fc40388191022203476c881c827f0064006813f1b2d01be00c800d027e0194031806106aa20f46e48c91197e21e46674067819600647cf819b0302019c0318f370e1500c644d806f006207cc7a988ff03020e3c3448e630fce1eec13a8fab09ed09d60c0839904e90e3e0c0821111d60d541c7406f80623d4c47f806f11d61d041c7c181042220a42b286cb03e63e7c47b87b907760e3c36047b983020e0c45986b28e8301bc7a988ff11d615940c08031042220a436581f3076e3e7c36088f7071f15c42cd87b70f3e0622037c181006207cc7a9806f076e0e3c47f856503021b2c1c180cf0196019c03080191f3e1b04780857109ee166c33887b70f72406c3cf87e1023a146434a81c907ee182c22e87410d650e3e44688ff1cc61f9c3dd827583021b2c7cf86c111be15c481e406f83021b2c0f988ff00de223473187e70f763e7c46f855d0b3615c436083bf077622ca037c8ff0aca060436581f300ca018400d8abd04ea0eec34a86c11ffa1f9a018c1810706032c00c8031110e0d547cf8ec31e0100c641b81810d96006c0c08383034610c406680bd00621acc1c48bb307a9006e006801b11720962018c181074a019403187bf071e363c67b8d5b006201ba3dfc18100c22ff45ed83b50f7e2fb21c7c27304ee36bc1da8da084bb0cdc12e838f069122e642b8180916701940308abd0bb22a6a458ccbd177209cc65c48aba1023332441c53f08f1211632a8e7e904f15e446c48158716342c72e47bf80ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8a076c3b9042203b21dcc3b9193606621dcc1990c02114c25e82110332182c2de842710e20ee41fb86030d12178a301cab113462a9456481290c8a1a7c6b745e397561a4c12587df06ba190c5408798897b06642f18448842312f44198211097a06642f1cf9d01b9084625e821109a606643058411209a178c3298b5a8bc7232c5b185e30fe228e44d18aa515922aec3ce809111f9138e08e9038897b066442f84bd09c6112225ec603042228840cc860b150212f2510c1990c161a9425ed11d049612f2271c4e315422aca301c21116c62a041088b632106180a25ec4bd16f636144f644bd897a26344ec89a30c8e2f1225eca0f0d561d846cf84bd1561283e51086470252210c51c4887910e275c2b589cc910f15b42b78b4a8c0f333c50745e38d560cc43b085e3067d180e5588d85134513ae52789fa8423066430184e309d6084442f89191f6d180e0cc860b03ba326c2294211842220cc10881991f3a08440cc860b082219547fd85e7186e092c06e86dc8423066410884e50c033154229cbcf17cd112622489d90ad22dd2224c5650ada279a108c1990c160844271883f0caa2acc2de84490c06181c68c88870c01084634683530c162d1c4e48fc1107e099c0cc860b1726183c6508a9b08a619cc1084ab39f6e40143fc4aa189d6109c7db857f0ff23e1429d4a9da096268a540c69f15922f145bd4a4f8c1e2b120eec427107e16f40ee8870949b0cc45454a0f969a15bc4ec49c5981e37d460c8d12932f1a8c34f89fe911b22342c49118932b2654550856b155526562b385651539244e44685090b3e244a4b9c02712d3142c53a48b9870608140f683d4911322242b4856f154115de2bb8a0f0ad225ca44bc015015122264cb85671339218e72a89e490b3216454e856f133121662b6856b132d06660cc844c8c4f1964313462b82ae2c922e3c4fb121116c65b882e48af715b40948dc284232de45dc8d8513d506660cc860b0b7a4314108885f0caa177c6f083e98ea640c2121c0f105d106662bd85c70422066430585b10c5616f400388590a0621d4877847b067a090c1f48d69205121666138b2716690666444860b042216c431585bd0b8e21642c181988b8f218c10885b1019a26542e3488990c616c410889950c1618ac4e280cd0b8d218e2d88a989017202c5268645149d202e323864916551e26818873d823a210a2d8c5b10af720cc10842f198021cec2058768833315ec431887503320bc2330c1eb101518ae2de8c168b631844108860b0b7a305c4fd8a2d1816401c5088689203a38c228bc567210511162228bf5087a385a1e2ca5d206108462de82110c160f142de90c50a2b092c5d58a98878b182c862824b0c222eac4fd421184222cc4108861114390d863298f868423084428a899506c22a6452883c5049e2eaa1b0c5170b7a217c305862b06c219848638cab083215e428487692281145e30580cd0fe222243d2824b0f120fdc2d845158422182c39e8611078b182c1e285650ad6168c3e286930fbe1fa43b7879f0f0a27ec5d58e070496047428b85150f12349c35886530c4a2acc5808a5b032a205456c45a3800e2e4458c8abf14e60a3c57543c59bb630e408e83c50d3e232c40c89690b46001a1e2c3c50d122b2451c8647042f085c36e48198d461a7c57843c58d261f7c3cf87590b7a3fcc32185df1a4e0fdc12583c48e7b16f439e824b0f12349c3218653199e222c8098bc519a508461088a5115322eac20ec24f1419085e125881907ee1e22108c8970b7a182c10b824b175622e45648a390d3e191c10886710f8a42a42b28abe842f225c1c186cb10be182c3c48d2707ee190c3298ddf083a160c3e288d70d261f7c3cf86750ad62a945aa8e070af604743608a81042d19d633a8818883b182c3c48d270ca63b1c4e5864307ee0e0c2de885f000e0a3455c82ad067a10747848685009a13e40e590a904a2319c65c48978c16225a675c141183d13be7db857f09de2462669ca391346334c55248978b7a1cf41258d270c86225a39ecbab11721cf434f8ac8912f349c3298ccf1bb62f1449e90b3112d2f1634490831c0e1a7c09489ec912f333c56489a3154a2afc34f8896932b2d043238a509113033428986ab208226522d8c889138d08461c185b117562b2451c893d04222f142b2856b157e2a943298bfc978b191c6ef8abb1ade04743c581c5151606145e248b987ee0ffc8638bab15491cf639e8bab0cf62b2451c89a30c8e15b445c473d97561cf44d14cd3812204a460f4ccf8ada15ac4e746758cea1462147c28f1945216e3448331024a216a65fc219000d32e6351869f147d32ae20490c6992f3c9c7cc866308f1324650e860f16f131de025804f0395314647b81ca986f30dc3079020986f2e5c3228b5e984f159c2ae8b5491b3162446c4c17882a431a605c69f1cf603322f1c24b0bc52ff63688e7c91c719544714bef92d2191c4984ab381ca14642b58b548b6304946ab44e189c216c2088c1111565178e2f1867f0a492f9e5e48b92979f183c4f5904b16f12e1601380151e0619545c24b93972628725e4cbb30c1e2ee65bc8565171d2ece514856514392e8e72f89f4972736144be4b4781820354279444d889a28343078b3e889b18443068a2a877311342f143af875e0ee2137c26f168d2e1642f860b1122) (q (ReplayFast.packedGroup 6 0x1e244e488250d22412c3718647130900ee00c8ee5020e001c0d1838d1cc61f7c3ac869f02ba03b401d83311062220473187df0ede191c52a8a3d07163f746a08621217a13ec60a403b8d3e191437191250ace00ec56e4107820e1a243c489c904a5041e07680191dca249437190e10496195434f86890d1a23e41468b8b0d22041c2e38b54924b03b434f82d311030a3489246e38d3e1b8a1c6c88113621a7c34480ed0719220600c8ee50d3e1a24076868f0fbe2204517879911fa15ac57e48f9a05235a419148818d3e2c1c57d86450ace1a42412c0ed14aa1a42386c24b1af518863448ca30c424482371c6450ad6449230fc0c118390a3e34f8ff30c8e283c4c642538d3e3fcc32282d30467412c4e7412d80823f4c17641078c3e0d4c70f403ba1c21a2434787df0eb220c401d83310fba1d8c3b7828f07163f7465186e30696041c11982530e1a04b2144c13706fa320c1448a5c8eef26ec7ea8b0a8e37361c72184168cdf311c75989708b43260c7ea8a44871b28bc348428986720a641bb8b37221d096e3298c61217508463448eb3140905961c2816483bb22448324165814e24ea037c6890d3e1a4200cc0191592006407686890d1e1f7c3ac8165125601bc759892e80df00640b28945125603b4344868f0fba1d8c3ef875900de24fc1c586e280df0df432a8f8701da1a2434787df0eb21a341ab801902ca2514495806f0caa367c12587e90f0a24941138a9a80df0ac407686890d1e1f743b187df0ede01bc49f833707163f747ca8ca304ba0d2c665825b0eed01be07686890d1e1f743b187df0eb207744aa8385104a03b4344868f0fd21e143f387bb0fbe1d645518d9f1062253c125811d0caa15ac7c3896100de257435084fb14d20e3448441dd870a20940768d9f10621b8c125811d07123d64683841b11fe0a643c541679b3e03b40b386e31d6619ba0b3c9f3102a27fa0b2c0ed0d121a3c3ef8759003223e45598b7a8033006449e8167003203b454889fb14721a543f487850fca1cfc18c8f43049e0a240b2890a82cf03b410881dd00321a543f487850fce1c6c4d189fb03ee22040908166863b00144294167921609f40b341dd8caa0e1400c80ed063a3e1c2d086a903ba270c55845a18d2a1f7c34f860f0f310c76108801915b203b434a87e70f760c743548645157e2a940fe84150b410c7607686950fbe1a7c3cc831d1abe2a9218ec567157d08465488019863a006407686890d1e1f7c3ac8927135225441088fd512ad0846108883104960474571431d80320c7407686890d1e1f7c3ac8947106a3acc4c6431d803203b459286890d1e1f7c3ac831d128e19543ee8763106a1b8c1c589a4964b1a341ab86890d1e1f7c3ac831d044e35b44b1c1f71359251e41a897c8a2f176c38c4019803203b4344868f0fbe1d6449685171d6624c228bc6890d1e1fa43c287df0eb20e1432a8f870a2d1b8e3448d9f0dc609c47fc451792c6251c34f8aa312a2191428b4019956603b4344868f0fbe1d6400c88f9143a2c067598a6480332b6400c4a079af62802502ca0711fa281251fcd670b470b74018874080332acc07686890d1e1fa43c287df0eb21a7c00c88f90b462a8c169828d1fe500663448b0b147e005c00c4ad9870a2b4632a8f86956703b4555c6890d1e2d3c3ef4aa985d6348c1764aa1862e32b254dc3ad062209c4172823f1aa92a265718e91150304ec09989b294b32b8c748813b0266361c4d94a578e3223ac565491585ce14da301ca711686296218bc31721f2255a18ec31d1061168e003869f0d1203b42d1860311fa191c5f78915148100664a3801915a1293e3238a4a947f251c67a8b12945f19145804a218646411481443bb8b260eea4f3c6451549275e60e8378922b0e2c48a483d81a220f24d6c9bb03fa279a4d2c9ad06fa3e1a460c5bd164921c64b488c0849b185412645238c2a21c2088c52302211b561be86d492f303fc7dd49698b8232aa395c0810e55250e2ae913e927715946734919993218ea24cc56f093123f62b2869091373ea44a1486381a228ba42dc50914ad20e63448eea856b0c4415a46bd90121af240cc65121d51efe35188388f3b19345a4478f901e26923c5cfa912f119be1c58a3e8c4f1a141f385231e11183e55f85651561180e5858ab116f629941478ae08c032dcc2b489d68bc7178c2b6855f1335178e55485631331166e013842b12d112f61d0839f113512a6076879288f73954431856f16b10ee67d3859112310cb610c8ddd021a429210bc7bf1dca0d52037c78b095207cc050859b0ae201ba0eec93b1bb62aaa0ccc6a30d3e2a22076c3b915921a7c1968abf03ba066430584eb18aa2a942b3864501da2ddc10b8ab0889f159484143b98bc606641dc8c550b7a03b4196885f0c1612f44658819000e20fc32a844f218a2e1423d45e38772182c321801b1a4d12f6196819903ba03b45bb83b918aa0a3484143b9833207740768b77065a12f434f86890332182c1dc8bab0f1e30da1dccbc91fe50cb60ee8a5301d907760cc8c9b03b908465d5893c83bb03b40cc860b077231542f1828d03ba084400388191fe620640cc860b0cde1a245648a391516189c12642d985b20cb22f1c85f0c5d0ee664884eb10b60ee225eca2d0c1e2e5a229ca65215a2b821dcc9670c1e24b2108cc5503ba) (ReplayFast.packedGroup 6 0x87e481821f00551e1e8228ca90e091c6e5df8cdb086e337a371cbbd17811a9e5ea8bd719b119be6588437196518862e28f9a8c1f2ed41388bb68c073a7488884f08c03034c17342739452136450841a5834a09cc4e245c7847e17f479345b58a4a361c283451d9b1223ac7cc44ff860e0a9a271c63b0c7a02341c7449b89363bbc5ed82771b41126e6df88131b1d05860b0827711550586663816119ed12667948e0881c712645f240db81b6038c62144999b9a11046ea447b88f62f9221dcbe51ba210ec6ea447b9b9a10dc6e8444f859a13fa0fac4c103e91116222844e88db1054276445381f601ea227cbf91c4e10ec70d438d8c263a821a5c4d916cd0cde180866a851f2db42b189d8842325dc2af8974839b0b743a082fb07bd060e81482f708da00ee0c9802a803300ec00c8ac882cf005c446416589ca343a02ac3f70931006600c803b113e18ba00cc1650076059c30780ed00761a543ef87590032105402a8183035e092c0e6899d1216158c08e9039156907362b4855d1336138c48541af9b0e2b8c7488131027226ca0c1c415026e001c57190390496060c2ae8f31150d060e7988a8480ab361c20a87df0eb2390c02a8a5d023a17045e58e9082cb00ec55f869f01da05943c9803b1e0d0596076803b02ce060c548816503172a7455841658d2a1fa43c287df0eb2194c5588165187219ec08e8ad5067d060e725816680ab01547ac4167807600640b380ed00761a7c4f3879282cf26547728888819b3d1475f403b807603b487080cd049e1a241988fc502ce2acc4bd81291435033601d833101da1a240668fc5023a059c4c581290305059e1c6818b0076033434480ed0d1e1f7c3ac87e90f0a1f743b1876f02ce29247598a08831700ec066868901da1a3c3ef87591b3e092c1988fc5023a001c0c586a90d4e11ec57186011faa113c4f2418b8076033434480ed0d1e1f841988fc5023a1f7c3c387591b3e092c003818b0fce1eec0d781cd1d661924160821115c625ec7ea88bd16e50846076851d117a27320e6c64314e2262c82581fb14c62b8c0e68603101506be01d80cd0d1203b434783311f8a04743ef8759000e44940d78eb304220a3c01d80cd0d1203b434787df0eb20cc47e2811d224a06bc759897a851f3f5450d42118d1200ec076868f0fbe1d6406683311f8a04740039125035e3acc3508a23066203b43448ded1f8906be4c588cf209640ec531418b94922c5c4dc904b0ad22c245718aff19da185c0488b11207240d41fb849b15ed060e8188a628237022c0438c44819b033408d803b0d12006407683310e362ec47e240bd8a1202f2066c68901da1a3c3ef8759023600ec0668ab3110e06bc7ea82d30d1203b434787df0eb220c461889ab06fa2b42066c0ed0d121a3c3ef8759019a060c0d78fd505a5060e01d80ed0d121a3c3ef8759106204742958005035e2e44344818b01da1a3c3ef865521c2092c3ac8831023a046c00c868d117a0c4417682650ef6060a0d7c03b023627b2066c11b0076033444381ae819b1954344818b01da1a3c3ef8759007620c408e90e10496046c3f387bb039a44f45c091250d4203344348b5313be07ec5a141cd88223d520c5c11b007626e434480ed06623f1408e812920622c2208dc68901da062c34787df0fd21d643c28aa3071a006401d818b0d1203b434787df0fd21e143b783851dca19540e68b5916961594870828f04961a946bd811b04210a3e84186a10d4608465a9801715ad07360e686a50caa006401d818b0d1203b434787df0fd21e143b7838521c2092c6bd821102362bc400b8b8884233b9416941cd8076006477281cd16e615ac076912511f221a20e6c567035f1a243468353137d062e01d8b1e82132b8c20a8e4300ab095c251403b8076392c084805501da062c344868f0fbe1d647ea884d0c5d062e474862e80ab042402a803b1c961a24224828e82130e3401d80191c960154108815d035e001c0d1868901da1a3c3ee87630fbe062c3238109148106be003868901da1a3c3ef876f08a5062e34480ed0d1e1f7c3b7869f08a623f457590ad14e501562e380190076001410880ed06c2392c32b800500aa062c344868f0fd21e143ef876f0eb24384418824b1af62b7a0c5c6890d1e1fa43c2866f13b2062c5704055835e1a7c32b86890d1e1f7c3ac90e110623f54125811d109a046c02a89e0823713ec534890907ee16d42f240558cae142408d90291cda21c4236802b014a10647ba8054835f392c00286570d121a3c3f487850fbe1c942248b7513b207ec8708ee7117a092c1c4831105da023c05281af030a33244628681081241820c5c1fb10d504263b7838b1fba35040e6876f0d120cdc7ee86210696042427d818a8cdf1a2434787e90f0a1f7c3b78add1af6168612590e0842300ec07686e30422392c527869f0d121a3c3ef87590b4219bc585478996521cea108c01914a6006477286e301da293c34f86890d1e1f7c3ac878911fa084452347898d121a3c3ef8759149e1a7c1088a448dc700ec0768e4b0b8e1b8a3bbc1710a751b8e344868f0fbe1d643bb45c7807603b4344868f0fbe1d641988fc51b3e094e08e824b147d00ee129869f01da2d8c01d91251566181a01dc03b071b294c00c42538caa00147c3803a820f0cc44e0403b820e00ec34f868901da))) (q (q (ReplayFast.packedGroup 6 0x1b443f3812a83170f746c484110c361934112412786a60f742e38325024d041e036864d01bb0e0c437406f825222943e8868e80db03740c580dd0c0e01b44f2810716f60b4c03741078d1201b44f281070d1e1f7c3ac8fd50cb5041e06e806d0c0e08244f28106841308244f641078d12041a290c589180d08264f2806e80db01b44f28d8901ba216455883dd041218545628687134604a41fb86750a4211444c1467597d235d471a406d8d1236241ee82090896104c32685bf101e037403689e50d1e1f7c3ac83310dba3be440c838113522232104c20901ba062a112c5830cba100c1128c8e841301b454a80dd111227244f286890d1e1f7c3cf87591b120fdc36e82090cea2c02444c68d07ba186c6c480dd1d8e272c03686d11112114419e895091132794344868f0fbe1d6406e86dd1d6620665328fd513191b7650e8fd512f9037664d80dc8bef03e417640dd81ba01b42bbc6551d69037636e8a3913ca20cc2fb80dd0aed17de4f286890d1e1f7c3ac8831023a190c40c868d16c63d7c2df8d8907ba308c81d841b0c36323c7cc86390bee140484f46dd93ca15dc324883313061a5477b86dc903315dc41989e51032037627686950fbe1d6436e80dd14e6294452d879309b22e9a40cc5770d1a2d8c1ee861b1b12106c2e386430936049c03c807702ea030c81d8c8f08051b761278eb311121b722bbc8330aee27942768965141a27ec1398ba7224914867e28f8f06662a2a119c65505d908264d28233133d067e104821b138101b634680190a4220641a98d8907ba19342078005025a171c20485bf10560ac440789f313fe24644e682970056143438e819f0c361a14201811509420bb419580fd177621f4036419f833e2a9a4ffc37d053a24624f9c4711de20a6c01585111db6156a40cc0191b1214842289143003236241ee8819089614842df880f126a26a614d88911337143454b4819803236242908451228600646c485211336114640c804d2209016615883dd1b1210c4228845506a6171c02c490993963b1c19e894e80b336a46e38e2300b22fda474c5030b7e208432689c30cba2424187829b11d2045c17b499b87ba1a34445c61b0c9a16fc4cd45218032222c1ee85c70a4225d64e185090b120c3c24383691351148600c8d8913e6222c89c83dd064a171c346835307ee279409386950fbe1e7c4ba8521143927ce445801907ba171c4dcc5bf105f27fc41745f79b12102c1ee85bf101e23344bb85070bed25de19c89f292eb25dc07289748c93093c87042338c9208ca4cfc5211319222e00c85bf0d1a26e400c83dd1b121a34445899f0862114422a83530b8e0c947118bf71b5231ec6e38df3057e01624cfc68d133e00624ffc5fb1d1e1c12157c88d221a030415749f387ba171c89549e99e760ed41b847cb9e0e2b2238bc7cb0e2d279630583dd01d9277e1ee8d8908aa0c9455e49d998b227724e7cfc10aa62b2a4e6c29b12312716539856514c917e62fc8a3089bf137c259421f8ca2087a4dcc653137217824e1c65d1e4d2706407893292bf257c2338952937f4114654863c8db7024453f45f98db62c8a187c5c50cba368c2fc860885470e7c151830e937b11ac06b49b990ca186a4d8cb031642119c58a49ab8812096a033c067090e197467149a980ce425424349338cca198c06b42fd85fa36aa361d0290b1224ca16cc04b05b10cb610c86cb065a1b0c3c644fd96c603b457284fd0d2126965a6864914c926762e286511337197448484031d1e1822403d09d100d0e6e365839b1e41242632e823f1e2224221b1c3631fda2626145898588c63e624c1ca390c922a9216dc47120d2156433f86b505b500de01b8d8892e3193413585c7035125964fa8649142125861ee8d890822186a108c2110ac615b450a495d830e09824abc60b18a603b24aac92514fd1e8e3d1908692a319442e2813f0e0e100a467c29d119d253e2848684929b27c42b48b94929331642584947901e18ba4a2c4190bc924fe6c9866a927718fc31c8665210d24d664b83e51f3124ce6b48912925f30cc6538c1e92571a8c34f8af2925307bc49442ab9cea0aac35f46c397423c040f586c292533cac3604927833a07a40f586c0924b19245b3447388e6248e331863892232064024910490d711e484d886a91d3138c045838f166600aa404c80911d1060e8608182851f0a3c2b6855f13c123f647e856d0ac6297a484c5c50cba1bb4033863b22363cca47ec9870abe262245ecaeb0aca2b8222fc45f1706157c5ba4001832a000434241f783ee22f40fe89e891d30e3c43a48cf86ee22ac88748bd929207dc4de42a981a20aa445546058b8a41c4376860491570dc40f48376913f41147ae8638910f221c494432998460ca2114c229182121566ae84b08a1f065428784770ab51d160b188548873172c885884c886b1d1421a8e3d087238e2446d0e905c913fe3278fb309fe18e20fbc1f903ee2c6a443c96503f62522440c4cd207d21565638855126521ae33186c290d3198c488484d88de3eca2c3c4750b0d20961f68538843f21fc10f4813899a10bc300c6010a6d202e49a825f1299126624c8bec8fcf16cc2d78101098613c223fcebd14ea009c75442bd857a009c23f41a5834a2ea210fc5c5043d1f7612f89228cdf1f6c5d484371866307c33781a7193d) (ReplayFast.packedGroup 6 0x1f8e29687e28c0b40ac3408f2e82130954329860514ba0422169c11d05a521963298864911306042df829d10560c8c466902b166e39a434248718a5e08f2437c0c11f79079638e907a83c7078c0f28d3a90d7299418c8b0a90d31bbc88d8e4e90bb03547ad47dd8fba247a073c07b01ce03dc75d41df8396077c0e4485b98b211e242ccaaf18210bfe17f86ee90ab271c59f8a9915a6257459c484d86124154377482f94b61364539482d95c60002381c4d10e0520a6175803105d9208601380a722662a3a40dc7950fc11f9649f8e4e8fc319546c48aa88fa314942058a5c8f9b20fc015825710e11f1620d8d348f2b19542e182550bc916c633f88210a0d090e12185b08e3708f431e44cf92b2050467241df83be44c2112c4150449131e3268bfc84b7105412d426f898e133a11bc23704dd1b9676881b28dc7299c094898e8dbb2c642b28b0a8daf215427646d58ca21b54894824b05da0b94047828b03663ffc7c946d58eae1d7c79187291f2606cc145808f1d5d1b4638d86e28d2304ec28d85288ceb2e542b38b6688df11bc4ee465b8b9612321a5cb9506962d1231ed09d111918ae045808705d118960208f6f01f612ca234c29908d11816191840708de0b5425845b5814621722d3c29b0e81161e237802a85b7193c1bf86b3032a0b6a13fc59f04fd16162738efa8a3b193c23584c5095513966a38f0083ab075483882a5005512f632790710c7240644de423f89ca23fa052d0d9047e368a04fc64f06fa0a7488280a5013e0c8c04388cd0f1622ac25e893308d618f2261c32f0496130a272c2a50f15103632e8604837f139420685ab0a4a14ac2d98c1b037e12b2213c5c50cba436421390d285770aec317418188e23cbc36a867f03011416013819a89fb0ccc526444b8672112a27bc005070d01b60368aa889873dfc6d8815288e714fc747444b8b9a44aa223c4150b69104e1c28828879700746af432d8b9611ca191c5cb10990186282806085a73dec62842c38d520b0a157c5bd0c5509fe40d84f68303169c0c042178d9621a2104c0090d810666198833313f104ae22889110a55049e1c18dab0f9a0f42066d0ef18b101b602482ae80cf140436b40598cfe2a0429440478e3a0a02000c9e5008e04ac346806d000200640938059042e082432a838300cd0166023812b00da049c4f28059000e066413f80cd0f2509fe095806d00023b94361412b80da000402389e50c9a203c6c485bf0816106c02c827f05a60e1475a812b139a237a169c98304132a9455f8a8b0ace454202cc833000301b40008019070601643658852824f279c564405980b2011c4ca806d000227945b1800703321e4a02cc0010032238c13c806d0002006441682190d1a2ff4093832d11ae1612000cd89000201b402c864d070a16fc4e6880f07ba082434682d280b300040238d8907ee0162169c5c71372186a083c413080a23fa02ccab11576260c6ef400180da1a34000810705a601b40238059000236241fb89e515622afc54589830d461b92000c5bf1b12203c1bf81950a1e146c466800080b3279403680470c9a01645588aa50f8a2a2c2b586a30d222a7c4c140679cfe3254112840b0836237c14c82e507621e2a023c04700ce08762bb8018825736242088655003a16fc474889f0795019e346806d008e007403385bf0caa36241c2812b139a203c1ee899d0412186a033cd8907ba0c8c2c3858905ee019c7df412b8aee011e036821d0256011c4f2868916c6001c4cb8691075f28a42b38a10843b011c34489e5043a0eba1e6c2a511bd0f2e2c48ee5122508766c483dd0d1a171c4ba821d0c350ebe4b283ae825704ac1e5432d9f6228dc26182190da21f9c2788a1901ea1aec19643cb928e09e402389e516c61a241d7c68f0fc2289430b8a1084ff362420d840b101e237c0c5c5bf12ed01661bf8f86808f011c0368059003227942bb818a844b41945408f5883171a2434787e10c92001c65c8b6314e622fc52d404780da016400c8225008d0166346804707ba3624208861b0b7e171c417868d00da011c0c583dd1b12104430d83f70c9a1a244f2868f0c921f943ca8059003a3ad4474405994a229cc52d84d9088e01ac7728930808f016400c8577008d0826448844b13350166346806d008e082400e83dd04fe0164445427f93ca082403680470caa0e142df8d891232007440788a70d121a3c3ef879f0ede0a5c14583f7075e3fd47c98185071209fc365811d0796081449980d70c7211cc43543cb870a070c16883d4875f2b9c0728ae08413011c32a82091d6a006210ec44b064508266c4806d008e00741ee85c713ca1a241c288530d1e1f7c3ac86550d1a0b4c4538e93041208747009100843b32540c788a7070a0872169c5bf1b120164484421d8b0e216c190829705c908261e683cb157904ae56c806c808f082410e804702561a2427e421d80da011c53c80188413011c47c412b80da011c00c868d000e049e10c8bfd041204ac7af821c808f1a341ee8d890b8e049c0838353064a277c55e8ec71396011c5ec8beb0a39049e346806d1b120fdc1ee85c70c9a27941d782d3024d181e2028906875f1a2434786490fbe1e7c53280e514d90b4e1bf850f032a189428d88c51e120ebc1d88455157908963468216843b20b410c8ec306aa235c10e42098432)) (q (ReplayFast.packedGroup 6 0x8261cc86cb0411110e36f8000882716fc797825504ae43b423b802a87bf012408681b902790f6e12f8dc6879719344e1880d10010ee63288922833306641a042fb8d96135a119c00504650a3642f808d06a6006471088fb122e119c46e424787723222116cdd71cae17c4723422b9bb217bc7244213894e428482141a98a7e12020b9c3e508863a3a0b2c0e91ed1044e0d48f7081b71b1c7278fa30d7d02de0b98165022602dc06d86dc82e7112405b82b102ca001c45e4165851a447c22f41198d8e400a06dc0db05922eca089c28d04ba112206dcb7b0aca2e4205bc28d138a003422440578716015a01dc0a3083212c2019c89f228d00b65bf8b23159a27c44778b9480472704335400d8046359c1c28b2d021a02dc0448837014e068c24182b100761d04449825704aa238c4d98a571eae21741ed8969081244cc00689b51e023a7c4ee90730c120f2c83d801902ba044c32584310c320d4c5cc851117e2036c019802d18e5044e41b803b11261d0442e838500462cb40448f5704ae359c086825514ae00344d988e3081227740539133136a41cc304896902ca08b430d403b8046359c1c28b2d021a02dc04480a70076238c204913313ba31641b78c6d20d500ee0118d67070a2cb408680b7011220dc16e8113200226cc832840900560a6401d411385ba0bec1c28023165a359c08680b7106e06544e783de80773d5c7804023804600ec05b85bf0e3902de05b85bf1056203c47185a7005502de204846e80772b64011801d00762084209403b870a029c0e48023101e16fc2d081191db5008e41b80a7070a195411582030046201438c84af1116102405b81c90b4609544718191032600ec68f80d51e7e224a05bc22b0caa008c38c8409111604bc2d040238456084c61f883700461454011822b042630fc41f87cd0456008c05383850caa04bc0e481130322064c55480b7081e0d7c1158213187e20dc05383850caa05cc0e485a311c612fc0c98191016e103c608864b01aa091c44945158b4612fe05383850bb6238c69080b6804708ac10782030426057441b80a703461954158802312d210242e0913313ba419475e89b7097e3a7c36b851708623154066829511263d847b5835300322e642888bf1005a31d42f88c5a8a232fec0168c7c8457195454f8837014e0e1461f8aaf0a2a3e0c20984810a8220142d6883f0f9a14440c9859f0b16072435c91310456043c30f88928b5b1c6441b85db0b45150641b8c3f12f2167c2a04413906e2abc28a8655004e005420483f11f7208ac0688caf0825145656580ff0a29145e41b86191822145c2d145a1906e150647185a280771394899803a8a2b2b2c4ee840f09e9094e6cf8253106112ee78a87571dae3c8c7f689891fe911463568385013643745ff405780ae047479a87570eb23c8c3be881d1f25015e05383851ace07240f98056885b15a4090883503f21b9220ec28b130a152a1f4c0f71b790f5636685ad0dfe0f543fd83e18a6a14ec2868f4887af3754704827718090f56100869b004e142c7a48536872b004c857436198ee09621a6c68d13560002189c21914324174852425d870608963658f8280170894005860b168a03b428a83dc844b002c5a2831315a60ccc112824b181108961898ad300160d3457c825d138e2d144648001161a0e541c2822506c22cc459e8feb0d2a047454987e8872b10745284313869a09744e3800b168a0c4c0008a99003216fc6c482db1d220fdc59c8a6916610c4e0058b4504960c4a1a6c00b168a2a6412e89c707061b2c7c185a100010d2620c8d8920010a1632989b3085a23fa12ec00b168a0974000824b050a0c4e8708a98850b002c5a2825d00020a14305800b168a03b43268de118a616fc46483e8850b2cc4005904b168909760058b451c96412c598414d943208643f3414b8caa16fc00e829d1b1227fc7788450812b140439d85270816204c89640698662097c2a08eb280171b1c34c86c704ba2b4c33c8af907321afc32c87cf069e252c506837b22062a6419888c71186182c3098b3f0016294432a820907c212ec19b8307106a0f541748095138d002e12f868b06623acc12785f30eba1d5c2dc85bb0e7e1d8c1428287069a0d241898069029a052c1ca83d7001519e654c867914a21bfc3058613167e283433dc25f072119e612e8ad30d8e195480444bb8d16097c3ae87570f861d8c1a483890d7e082432c8acf16810f861048b0487233acc18c87b4859f159409282cf0eb21e7c33d425d95321bfc3098b3f0c16283442a8b3d0d8e09744a5904915f2346c1c587650ece2d943ac876f0efe29447988655000a1c3212ec68b04be231c46188e90eba1d5c3e18ed70ec6409c12e838907221afc36086590ae216242c985f5116a2b3c59c8679168215742a389c107c212ec06c86e090ab283454c885515f228d44a586c711d21d5c3b18861167e184c817486190c2409a42ac35b141a40bc47c861314a208b413c885491f32a64759824f063240bc3ae860b0c261cfc72d8b3e91d32d4479a8a51024221144e34209803a082233dc3410cf637a2164c319049e0b247be8b5091c7095c12a802a86f323341bc48d784763f3a078c0f11b0122fe2e9868491571b3c6d548a7974a070a452c4551cdd227e4d681f912c62c62434c5fd10d1222e043808d095d) (ReplayFast.packedGroup 6 0x5845f642739162183c13e8277196d099618082fe84a7140489642299aca33ec0af8ccc83f330144708ce483db021c20b8264836706441919127071e193c3c586b70c7506b619887f71061032e1c280ca833302dc3e94097812e00020c0c5bf0e421e1a0b3cabd0035048e3b6809480af092c08e882c8037059c067904913f6048c4fa805712fa006c2f98a29125a050421680911c962842091c0cf00ae25f42f98a29024607e4496904902cf059c51841538e7a006a091c01b023a048c0678057003604742f98a2902a628740cc814082a706040a980011462033c36788568303006c08e805712fa17cc51485690ebe1ca40d6818503661eec3ab8ed7019e054c5088181091612442ce857104c628940c3854308ca28020c0ca1104963b3c3b0805712fa17cc514856910ce1aac30b87bf0d3e289450084131459054e41b80cf80ae25f42f98a290ad2006c08e8a0b03f6033c32181ed030228b45d1901d06fa08a43fe81b3030a023c0a987590efa0eb41d5831107120bb4664804f04aa111c1704229803604743938ecf0245060606786a500ae282c2dd892d0be628a44be81fb0ad2006c08e8867045212d40c089f512ca39640d98e91175e1c9a0c0c1ed0be628a402b897d141607ec2b4801b023a0df40c088cf065e27ec1a088e50ebe0c443948da70a9d08a600d8057019e190c2df8046830306042c541ed80ae282c2f98a2912fa07ec00d811d14023cd43ac877d07560e2c4fd40cf8be628a402b897d0ad2006c08e80cf10062802067c5f31452015c4be801b023a15a40678a2d0d3e17ba067c05712fa006c08e85f31452282c0fd85691c7606cc04787fd030a033c0f689f506fa0a74815910506ea0cbc1258b6a83db006c02b8a0b0b7624b4098808f0be628a44be81fb0ad204740488e5914221a8435e8a24819f015c4be801b023a17cc5148a0b03f615a471d81b3011e1ff40c28a1d0ef20fdc06789f50122396450886a111522892067d02b05c2441202bc1ed019e280402b8965203a007451641ed93f6006c08e88311d9e033c50080571422185c00b8a24819f27ec02b85f3075e006c08e83330d46033c5148a0b1dbe407451685bf12ca0e1479a87590efa1d5c791864306b6219c1de8d7b1cba24b40278255051604bc19e802b18b218fa067c0cf13f506667f590491461033e2f9835b003604740cc87610fd2398c51886cf0d46015c1d780cf03b1015e00d811d0be628a40f68a0113f6015c49683bd04ba282a02bc5f31452006c08e81ed026e28747f58a31016e27ec50086a303321d5c3ac8f230efa4124505838b00ae39740ec83a9056e27d20f6c5f302ce046451841678036047442189fa82a7006c08e812282a31ab44148c70819f190c73f8964803740c450e80cf1462412c4be801b141627ec00c8e6317561f7c3f4824b0ede1e140008a3f04a627ec825897d05b628946c483f714d1006e4fd8a1d019e28c4825897d04ba006c00040cf8f82033a091c83113f5033e50e85f31452002c05b80cf20921b1c3fd86ff13f60cc40918167144a13ec0a981f304521e943d787bb01ca0fdc1ff8a111d92184c6b38653128628ac4fa857102a234ec88c8a2d03da10e43c34229819e412450e87fb13f60cc40918167144a054c0f986a10dfe282c2f980b70ee61d7c3c187f11b3e092c11481191ace094e500881513e908a632185f31452002c50884ed203a259453e85d1145a00143068a0682a71a844fd8a0b0be602dc50e82290ebe1e0c3f88d9f075a0eac125831105820e2c4fa8a0104a6054c81042298dfe1b1c2f98a2900161e943dd80e519ae31741fb857109a609cc7648f830c2634ec88c8fe7208a07b20bbc6231061048e50585f31452002c4be87d9025215ec114817719ca11045e140cf8be628a449680cf03f20e744be40cf925a287409285f31452196c36382cf14160e743308a25019e0edc4fd8b9d0245198643689fa873b28742f98a290d8e0b3c1ce8a0a82470cc449685f3145225f47588123085a15ec6088643011e124c1fb84b31421196e4968a1d024a32d21cec9fb143a21b4512825d0739162e407858a82cb07440b24167a092059a089c5fd0225192e2e2865a85c3043c17043cf879e1d1201fc661007d0f3604583cc8c930f044f444df9bce137a22ac651139904b622a812c8c83142c412460381fe180a062c0c51079187e4dc8da28c1b19444ff45f390ce18ba2f7c1d913f516ee1d285bb02ba208a2f1c569057e0b0474645bb946225f441c89fa8b732e94380414d8d9e05322d6c90f1dfe01ea1f9c3f3120d0f2e006888885e3197417d83ca8503043c34086830d5a0bc414045a3a1de21e22d0ca170c821c0a2c5c413029500b64a687d5005a3a64591402d96461f5435086a30cee1a7c5c68af5173606041d6802d0efa04ac3ac8d768b071834005456583b22b022a0ce910001145e3658d38884714ec81f85fb08451456010800f10760962288c9ef13c6119c4e844d792be25aa25fc04f216112ee5e885e0842323f410886490bc5129e2e085e487df3c0c7a683ee88df061c25d445d872e34b2030c06108b901be2b6806e841b0884106839b0b06035a162c2c50685016660b84151b0e016222fc95919d5084e07a821282cf1b1c0b343638f5a1dc41b143cb8d9619741cd83cb027d112634680370001)))) (q (q (q (ReplayFast.packedGroup 6 0x439c69e8e1d04e6085c63c4243800a3f7c7b18242855b20cc1ab822703a635b2139c4ed069635aa00fc021003e0792135c0290461091e0ab8c49005623ac302816e846319442e6829b03f1086601588cd219501b610c806c845340a426b8e1c8433004c31e4217834e1442030c5011b0e0182109c08d0b0d07e631d91550c7d01d63cb85f700e907de16089d083cb00ac7cb813c83a707dc44341a58b820fd20c0d02917410586521898f0dc63bf4537415596462e545f189f0829b1abc88b40f188d2001a071c053008a116a056ce73001a3c3204ac217134e091c33283ba80f7038c0aa400380360254001406b8b8a166c28090310c4242e41ca871d119a0cf2001ce0b00d601ec00140a9926e0484092899880f732741a7811d20620c5a034c68b00d101ce2848e6880072134367869900d632741a78003015a055403d8073015217640258c9d069e055436786990bb6415c1c08eb70da2002a054c073193a0d3c0aa807b04e60f041e383b5015229d427c86830a1203c429d87010ae21bec3ee83731282074c0c040f184e632741e086cf069e056c06880f310a60c9a054c0f30d9e004487380a90cae1c7a039cc9d069e055403d80f100e60ed41e383c10d9e058432a831f05d606946e0814c834b0094805811513362e942df8c1c82c332741a7815500f603c403983c70d9e1a647a0814d1336173c1e4414d94ea056c2848e690e0206943ee4073993a0f041da8073078e0d3c0aa89730d9e1a642e9899b14ea238c2848f4102b639a40b040f1993a0d3c0aa807b0d9e1a6413980f10bb207940fc853b0a6a1a0c0a641f9993a0d3c0aa81f9173e29d40f786fb02c107e636786990ba632741a78973000a20ec4cd88e283cb32741a781e507c10586380816083cb0f0c745414d8d9e1a6464e834f117e143449440f182aa09cc05f80f102b6143408a88be81e302fc13985390a1239a42ed80f100161f7436880ff0cdd01ee487879700f601e488380bf01ee004453a815b0a1239a40a68161807a1f720a6c22904e232ea056c06b193a0d3c071814d0159038e87d8141085e13342808600815b327407180ad000a327405686cf10a502b61a786cf02c2056c7a480d3085e02b48974161804e2e7c2178f5f04e5038e0018c9d01c61c041e380f182c209dc5e140e380d6038c8228003193a0d3c0f283c704e603c41098fc3098203fc1188f0281e3012c6e2881101e1079664e834f00d6000c3ee80e30a56411436781e506f60864013850b08520fb429b832f06821d7c394826b011e0ab40fc827310a63c0a0fcc37b076a07e2156c18503d606c40cd8827016d09ae64e834f0fba1b3c109803d06d607ac696819b0202209c27a4219993a0d3c07187dd03ca0dec0058fc3085e133444080d30a6e454c734837706e60ed413984991e9e09dc5d441e58a5641140f2808f225e3f0c109c6a7095a202a0fcc0f306e643c444082d1112d07964a08f350ebe1ca4897842f099a444c8a980b70362061c0c0c95b04be24e2071c6cf03ad000e0358c9d069e000c07183e3198e0b8468b40e3993a0d3c0aa8cc6800701ac64e834f01c6000c23d800a82ab094c0a04003921e1e5c470910708a632f460f8003057e32da071c0e3029b01ec03c80c317a5038e00580e31f8643ec663406b812a01aa0a1c1151205039e2e285fb1d1e18e2056cf4108b9025636784dc80d701ac64e834f01ce382c04a800b158a259c5bc8b5f07fe0cc4092856b1b8501ae70585e9193a0d3c04a81f900d6039c0568d1d225a0e74266891481cf0e0c3678f82815b084c2f4842101ce02b446085390a6e1a1426683e31e0643bc6c48006815b32741a78ba503863e2405688ab02863caa056cf4101e602b2073cc9d0bd210841a786cf076e0f1c10285ad01ce056c0a1cb9f0935039e10a8205193a0edc46085390a6e1a147d384cd1382001c877406b9c1607e407385e9193a0d3c3678095070619fc28685091f06060417f838f05fa0edc1e38219197e180c6c685ad028601ac513826a80d7053456181610636002c0358bcd17ca30146018155178d050e0f28143110a004c1568c6685fb17a4285839d0302327436783831f06142428686830cfe0d3c04a82fd03ca189c0a188850bca004c3c68f01000e19241898c6685fb1b3c64e85e905fa142c1ce838f03020e0c7c185090a1a0d3c1d7821384263ec217ec30905f9084e2be8212875f10fc7c487010299084e1c18a3719fe3774278809904250e7636780d31e8210bc45c438f8a1a32741a786cf0a62056c7a088b8830332742f486cf0d320e0c7c185090a1a1a0c33f834f012a25c432684c703020e3c1d7839d00f23f1c0a68d890e0234a41f743af8c9a0e0c3678f830a12142c33f8c9d040a08541f09047138218e21cec39d0bca229473085b902990e76022804b029a229c380438f8c9a079431385e483f31b3c422414d89da053412f893c829b002c2f4843b03ae038a073cc9d069e24c400585e901ce32741a7809514c9039e0358c9d069e1b3c34c8095070604947c181f904323ec451b857d01ce05343f384f101ea3494184849a83f313b441781f88007331460f8cc300063302039cfa900e50bfe3d9847e815b2e94173815b015a070a170c10b091a1c72167c4ed1ba90b064a98b57189e2b6a0b3c35902cd09f679a8aea82c3) (ReplayFast.packedGroup 6 0x2144026815300d701f403d804d00d61f7c17a890d010609d443b809f1139020e4568083009a01ec651889c810b193c235851d0c7102062c58d6280fb013403d83a5003101ee026807b1176000403e88f104ba212c042809711cd01ee00d807b009a399417a800b121a09347b9852280ff1044005407d809a22ec03d801b113a1a2434782f5121a0134040808301da18444f289570016092c207887301660bc203dc7df00d71d64392804d113a01ac43b8eb302a501ae026808100fe367c418824b023a00040068ae310963fbc473404d80f622ec035804d10ed01ae035807b019d01ae12783190156246c035808100fe020c163874b0e9e3b3c3948ff1021a07cc7f7809f068a2254447811d014e40ec03e410d8e9a1e047a140b5849e006a04fc33100fe020c18c824f21210136026891a810b0204042807f013d02ce2c588ac815701ac42540a78d9a240203ec5b30a56149c2528e850b5e1bec395406b923601ec053806b11e202cc36381190156157403e40ab91aa158403ec2cb18c501ae05981950156001c287837f00fa1b1c35982e3059602dc281806b10e902ce055807d0102020c363810f1f4a02cc05a8d3b1c9e0434699886f061a345461580810106127c69785971201043631a82aa816b043c05580b3016a02040418d30816b3e94363808100fe1bb415586370c6a1bbc0f8909511661bd404e8c29187614b43048709186902ce08786c7015602cc15586351c9e1bbc88490948167043c0958fa50d8e02d4059807f010604842a881eb05220684868906b09ca216c3428c21021a18747858631183e06dc6348c410e2e0b7a090cd3b1b2607a41d1410f8d8e02ac0878121010a02046a5412b8d8e04860de81b90d660b2c81880b6821f1b1c042807f0106319439582ab021e34ec37782910c5a1bdc3de410f80fe02140418c650e563b2c012818081570e1400b80b70d8e0b2c35940a780fa18ba04fcfed0f523fba03dc003123501ae34888cc80a3193c25584b30146084a00bcc9b000a20cc00b865100a2168c0358ee501ba01ec04f8ba50156077c05382d10b7e436446c81f88157027c002806b1dca20cc00b865101ba3e5c02885a30a0204ec09983df03ca1d4414d8668813f00140358ee51066005c32880dd1f2e01442d185010d220bdc04f813303ca1d442d38230813f3b9441980aa80f700140358ee51066005c32880dd1f2e01442d1850100f6027c34882f704d600ac09980ab83c20ff45ee409f800a01ac7728833002e194406e8f9700a2168c2df8f9b022e0cf4471829b1e2d01ee006806b802e01ec3108c01193601442d18005015632942e2865d0aea00ac3288fe1021e01ac015809f00cd01ee00280170156329402885a30a02450c03d873b206204ac52e407b993601ea055cc9b0156048403dc50100f6149a090c501000a005c39d80510156450c0958c010b46326c81882e1024104ae11e85cd08a904862d1833d048e192c34240ab8e760c446008061002e01442d1804d0ca220cc64d80050cba436461e86211fc217142ba828b059a0b440158143022e1c7403a809f882e05cc4cd407586ae089c03a8bbb10fa250449086e9123d018654a801680a3005c14e82750ca220cc64d80050a020144785911f013e0c8c11e8a610f1626fc7e6841711be1ae4030853c80a3005c00e805080c30a74624902b06ea0cec1d0815a80a3140400b812b047a014417b85812051014600b829d0a0224d42924017802e0136363831c8093000c4114017843a14040248ee5009a1b0c00b8d45039a08f40c1404d80923b944198c9b0aee0d5c0268aaf10b201441a58e2280a3195c05384af0e32101c240404d923a012402680511066326c28084b909da359c597889305ba04cc3a88f01080e0dbc4ec40519066326c280804d1d3607d429a404d809215dc772883319361404028834b057a0d5c6b5804d0451014677285010cae029c23f84ae809b38744d881fd1729012648e804900a201b44198061082e01341888e7300590136024805100c2105c89e80050a02300402681210a6e164c05583ba824300140ac8157005602ac1dd80d7085214d2055c39f052a090a026c049009a014403080ab082e44f4061847d00c230040ab802b000a19544d9840b034a0ba47cd852b0a660a0446940ab809201440308c011936140429c873b07c623344838d61091901b600286cb180e0e642c485930b223ea443183210776086c28b404d810e01240288061082e44f402680ab018611f464d806d004e0abc483406d8caa021c030804d193600ac20581a51bc210ac30d404d810e0054026806680c3326c2808013004a00a419c852705122bb4510405180920014280865500a2004c725871a80a315dc8a1812100c2021c32a80050a02105c0f6852b00a201b20f6c087082e07b455c804d0ef629745be41218a02022c84e852515720f12030c6550cd240c40988501047a0184028c501026208f419e8685027201442e9828c80a300ac19e89b30e4101264198c9b000a0ab43658e7109da140400282ad0d9639c464d8273201e0af410b883300920d541a58e1d19a2144409084d68093004c0028051009e01243f0427394f60ab210bc355042d090e3c5850506e9085e00282ad0d9639c44198c9b0a021f3c403900f124e0af410b86550485085e1a584ed07b2)) (q (ReplayFast.packedGroup 6 0x201463b846b09be3042041c0e305b601941bf8083029a0d22041c0e30b8e203c2df8f8b089601f41a6890680e3038c01b804b101e0dfc0008f03173e01c40ca8ec5222e00aa038c135006e012c34680010496038c03285c70c1602dc30f80970c350196326880f0b7e0dfc62983dd09761fac3ce8b9f1e9a138c1bb8dad0cc606cc647404b803a038a01bc0650d1a038c2df864d0106012c23887b9127600da025c06501c616fc3268083000224ec23a803f0096364411e404b973e01c412c833d00961a142a68553029a2a32041c0e30b7e00340c1800104aa162413f4065826a038c05b806501060034000826b04ce092c30f80bd019a1a5434989570ce20fdc3d340cd8fbe1d645d58f31151502f65708aad108d020e07185bf00ca020c30589e512ae060412590871572325c3d8858317562b12041c6950fd21e143ef876f007e020c58580bd0165020e34a87e90f0a1f7c3b78759007e020c076810e81071f7c3cf875901c603941fb8d890496020a032c0e30182035433280650e5a16fc7938705060a0a8406686bf100a1abc109871d0a1a1a1408b81c90de23d346c4406581c6199406a80c1026a2d1c27a819d0d5e003407181350b7e3c9c382807d0472127c0388b9f00c9067607186650d7e0c14793413f8c5e42d440f4135928e038a040c3cb010103b65368ae71576205458940e3807e006205ecab114ca205457040b3a1c22ac2030c517002328ec0308577002101860018061017a086c01f80b312d902f6365865d0d7e0edc1d98399187a04fc2e2839b0b421f1a059c0610d96197435f83b307320e2461e8251041a00fc05982151bee05740f980bd21ca07da05ec15d03e6435c5668b9513e22bd421686d50db502ce32e8c3d012902ae40189ae80f71dac05982b318d5018600180ab00f613b42df864d007e1b2c5cc834b0c360f742ef823703ae02f4331819f01c6018410282151381018601f8061099d038e2df864d09760f743f5894f07dd02f60ef822c80f715dc32683bf0b7e193403d86191a761fac383879c80f702f410d8215113200fc07e8355219e27c42c48c9b00f502f640780948157203c055403f8aee00fa055c221012900fe05e80e304ba02ac01f8e4b15ca03b410880ed0d2a1f7c3ac81350f262e8c0f2824f033904d6076813483c31b2c7c184ef0afe3edc1d984e0826b07843c94127a0962a0a01fc0ab01c6097405e86cb06f60e646038401007e1afa055c2f1101e038c12e80bd0d1a1b2c093837b0732301c35f803f0e160dd434180ab012a194c3f580371e9e176c30d84e70959049e09382f10891049e07185bf05e207d412580830ec242da071c0e3057602f409a80e300021e8c7818c9715ca049a09ac001009f2e7c3738501047a013c4c98528824f2d8c05b84a881c71b2c0008a3b03fa001c11182f10b7e1934346839903e2301c3e780bd1e06049c1aa83ef03f20f1c16c8f410f1e04d425d81c30c361fd429680e283fb1b2c1cc86bf180e0dec05e803f0802193447641f58c161ec4226409788620484350809683e31b0426886be83db1b2c1e890ab07a507a61f389488303103437540bd8d96148487280bd0b123f6c0c080011826235c4a7418184ba06020f2c64710323c1a0f0cbab0f95077e11585ed0bd6373a0b3c17b02cd04b632a812d0082206a0eeceb320b63d0a0e6c6a11f5906fe2bf83d50ff106f61bf823e8173074417981650e6202e20dcc40b094d06de6f08a5d0b86177c3a985e0834b3a5468885e6809f013c75c41a389763d320d0c945000106764c5806f14c5066e8838e6f0bc9060e12b882b00010046365837b180e10041cc8521000e218c2c9819b1b9600420c0c52122850136026871482e7013439b40e1809a038202ec04d00b9058602686d882af01347894143809a1b4a05cc04d017104ee02686fc8267158c7918ed7030e10747fa412b8b621f44293410d8092289455d812b16260d3c1c6810d170d04ae0958b6d15761b1c37f84dd0c162e1c512868b04be0e445368655108a40244f08ae702520e2c0d6412b95761b1c8248b130dfe1374512860b170e097c1c8801714d904860908b8d0f82002a090c121001604cc1bd8225025504ce0998abb081e09744ab89e100af412c870833500ae2db2099cae7026600045aa8b830ace092c79887bf0ec2190c32287e91712289421382f5170d04ce479862e824304cc09d800b15ce00041258121108d04ee0998ae7001631542078b8712ae1a1c34787df0eb23cc41258443003104ce099812b11e60f2c00c41338256194c00588f318aa103c5c389570d0e1a3c3ef875902660dfc2c28f87000e16fc2218237010a0ca412582a3067e035c1978a32826731545c38687081e255c34787df13c204cc78788cb21c61e645c1828f0d9206fa099cc55170e1a1c20789570d1e1f7c3ac844304960d14825811d21122db2095c00104962eac55d41218d12048430a86eb003104863438ab6821f3cc48708a84821b21341ed40cd819a11e2059c76b056a0ae46cd40ab860e02aa057c49d1e1102ae31a90cc812701340e7810505be3c4c38887131e3a1cbc049831503fd029e219800a813f43140ee861a812f1e4c8708982810713f419f407d90ca000203dc1a303e607dc05781610122117a008c19d03360044121406b9daa130c289404d80d6) (ReplayFast.packedGroup 6 0x23400e800d04560dfc32a8f8701d202b41a98000811b003409a40018d3e119c3ca812d0caa12142768b47213213cc4208269046637bc07d8dc704962fcc13b8000806f0074074800d015a0dfc0ca8853006e07fc10286b90d6a43cc1ba837305160a54341832f0d02035c10a809b08c635a41c981c9161e419408e81a304960d0c2db8628806f06541bf8217019a00dc046867f07e2195410c88e30a36179210bc195042d08b6401811683d70e5c0f5845d089e0dd210ec0d301860324137409f91c6027a0a1c21d02861bca115c4c9043504ae71285451a79045673e8356821f045408787910255087e208846c82c73a1c714885f0d3a075c5fb821f1c3213041f18f472062140411581630a66042c2d787510d5a349a115c5a50b523912096c55d0ac204b2114c21309fe085405480252115002e20f800a844b0fe4005422389aa002a110c4370015087e21e800a843b0fec005421b8a7e11f201bc557006d085e2ac8036842b156c01b421388e200da108c475006d063e0c78036841b153401b420b88ee00da102c58f006d07fe2c6803683fb15e401b4195832a00da0fcc509006d07de1f687e28103203c04041d58d163b72057c3e5015d04660118118809b016c026407180e207520fad11f006d064632e82fa80fb1854276819d032201f20f4c1e9024e15bc09a41e983d200dc2b1812683d307d43c481e883eb04342b6812683d3047c2b4812683cb116421a800a83c7162401b407b80f62af408741df8cae3e1a0c9c4d9001501660c980368003000402c40ab800202aa0ebc00112d90556000815483a700042b241bf800219d20d9c00103a500b6000802c834700045cc41a18002205a0cfc00112490676000834a833700044954197800225520c8c0010bf1060e000867c830300043ea417f80023c320bec0011d4d05e600088dc82eb00044274167800224720a9c001164504d60008b66825b00045ae412b800225fa093c00113e10486000887a823f00045ca411780022bd208ac0011425043e00089f6821b00045bf4109800239ca076c125100502b600080ac81d300045cd40e780022b32072c00114fd038e3298409094d033e04588de819b167c01b400f8a0600da000c00f1936000205cc0e9017102f618c8a9081671a142658f2f16de0df4797829d1b59011e7ce80468153155401b40a584c600da051c6a905862f8c39387291d9e1e0c1a285e30759025e3cc86ab0f7e1df43ba881481070bdc01b4075809606ca033c12914c9015e24d801a808705d447040238ff215fc01186cd0b5d008e02184c50d9a078c2d280ff1b26137401140438f8206fa01fcbdf08b6002a00cc279006d003e0008083001e441c041800f008a006401f8259001601d4407850700ae1a34714861b0bb604243268097209a128c073804280af05d42934019807e020c0078e95008a006412c8381107604aa01fc0e3010608e42e18029001e193401f81f9082a189201fc0830476170c43a400fa062025c0418017097e00fc00c880f01061cec20585d5001e1a34280835300ad003e009800f002a106c03340979dca038c72580830d1a002c00b8097098e13b405285db014608e411d910706aa1e747938445208a1d242ff40a59c96038c04b84c709da1a34005852b06aa02a204bc01701c6392c041868d00160d5c04b84ed014a14ac054c8e1115d029632685bf0816106c0518025047208ec40481f88147106c12c4097802e038c72580830e76102c20d8259010619342df823904f207e2041c0e30b7e1504000407f9d66006a03ac6110035015e342823d119a0cf446b817e806f043403a8b8d019e2aec02b8121006e1844555407d86a6082a02bc10d157601f44f08b8d00ae412c4ab861100fe2db203ecabb02a62e3203ac03f171901be16f8fe30e6501666c589fc808f186c02c400181c6000401b80470892092c0378bab024e2642037c0010892092c5d5833309d63022023c047054a3c9c33180371f3239b40008d910b7e11240fa806e808f16fc326880f008e3e6403a84bb07e501d634680010c36182c2df803700fa01be12590e1016601bc4d14047806e00fc14e800106161a34326880f0b7e011c03e824b00ea182c19283531e9a1a5402287df0eb243841a280b302522da44b740758976181c2ef404780020a7432685bf0d1a112430d81a2800300dc01f868d0b7a038c32e8c3d0c9a270c382804701062c3c1f58001054a241c0d084bb0496182c2e3835321c23024197890b061e02a4298835e8003038c32e89c3161e020c00080370b7a19340238135007e1a34376832506a601d476582a7090e1224299817d03360f3a03ac013202e09142e48239090e14c488a886f00ee059a000c0e30cba15d42de8183023e020c01f803713860a2c34681350c9a011c3828c3d0b460d4c0528005043e00ac305832f022a045c604824b0002179409684a104660c443eb817900e9020e32e824c806705041ac822700662a82038c08b011a3eca032c09d1f72071a029c3390ffd012e051864f031a06440ca808906fe014c2da8c7709623ee43aa893320320e7c25e8681032d00ee327819101120dfc0d982a506de07a40154037826a00dc025837f01c600fc192880f00ca171c151807105b6400c0418191031a00ec0d982a506da3d34142403b8c9a00ec20c83490146))) (q (q (ReplayFast.packedGroup 6 0x15634f873b0816007c28083c511d6022c0bc8175042a119c02a81210caa0014446405382162e947a882e701a20e5409e841b1b12275c34085e520ca1ac47694015821614040b780530d6200140dc8015082a06bc5448d89174a0b9c0f78f0501a630bc2584015803e0184029810b0d5e326c00f80151dca06ec17381ef04a60314052847301350056029806302de042c35889b30bca00140b4811d1936007c7ec80b11066065c10f819d03d200540558d3d034e35aa031c0530d62326c00f87c480a705bc085873b083626cc0298f9a80c305b41aa40538a021cec20a841b02de042c205802b1366014c1738ee500c620cc03040638caa1c6a030c01f0e7610540b7841b0816042c4d9805305ce3b940b581c10056090412280b100c20354061832700f5018639d8415043e05bc20d840b021626cc02982e71dca02c40b581c1028e00ac120816900c2040c03181ed0649018e060801f193610540ce83f707460ec404185d70d4209ec0874061803e1cec20a816f0836102c08589b300a600ac12280610c9a404432f896080c3007c39d841502de106c08589b300a60b9c7728c9b033a065c0f481c1028e04740cd8f1f00c215c43f681d280c3140410a801f1936105404d405382d202fc0f38159214e005c45b401f803e014c091401f80a6000c26e86130b7a166c35686af0d9a40c460685df0bc2007c3a940538006014c26e86130b7a1ab43579031036e178408d86e680a71cec20585011dc640c485c876d1bca3ed43fd405196c601444d0898b1d5625ea028c9bb00a226044b782c91321014600d8eab131900c60df822c802b06742768c7880230a2c1588015022e059c35480ad052e0a6c00b8095021a0eec008808303f2063c054821101ad00462df83330562005427d823503ae00440c28ff50ee61ebc2a58463080600c431c4011877616fc1c2801100a223dc8808a03025e0cf43424051843a0cb459d802a80971934007404781d21a7c0ec80e6807716fc0598573029500de093846f021900c60d183530226018400d4027817e081c0c688d0803b000432784e8802b0004072400f801e0072008c51b222e1792007c00106fe3e1c003800f02ce065c63180110d6e1ae47938705054a417401b401186fe3e1c00385bf002228cc1b9837120320a9400a80850bca035c025809d0075004619c8011002b102420c88fe80230ce419d837f1f0e001c2df85e500a200441b7807480230dfc7c380070b7e1794042837500ca445c02984f4801f1a84007837f1f0e02dc00a80110d561d840188001000e118c340863f01161a0c1418339065e1fac30d81071d810046000837f1f0e001c00a846300220dcc013870480230dfc7c3811f06fe00040078f87016e00440238007054a417435087f10f5e06142a485710d8a18cc6418a331266198c80c837f1f0e003c07380b70d561d84641872111fe026408688f510620b4c0eb4047802a118c000837f1f0e3e640034015802a000400780110d420dfc7c380b7000e1fc43d7854b030a0dd41bb86810c76009e35b8c62802b000400780110d420dfc7c380b7000e1fc43d7854b030a011c01380150b96014c78187d30f36038c2f2819d07ee125409a4053854a022c4488f8b1b11011e007800100220dfc7c380b700c615c435087f10f5e152c0c2808b000e011c1b488cd0d820534029404786fe3e1c00780b70002004435087f10f5e152c0c283730712018c2b88c070d4203940a980b70f321df450f801a806f00c4000837f1f0e001c152901901160d9c31b86c507420da43428c59008e220c01b911700a7146c6c4404788d6035c032809d038e072447b8110806f3ab438e89d4806300041bf8f87000e436415290190cba100c0c88b0f006201f426d8da280630fac00385c5043a21fc1bf8c55120e10644028d8918220d82007c00106fe3e1c00380dd001e00c486c85c508061974587821d07d60f346748882806300040728001008e065c073837f1f0e000400380dd001e047c0e68ecf00fd003e1bf8d99032a003c10a80530d22082c46f401d832a020a008c4fb0219000632a8eb506a6021c1bf80370002004432a8f87001a04b400e80e90062030c069885d05ca0bb41458299014202340d18bad0269026e27680ba811b003432a87f30cce0d7458783e3019e3e32018c08706fe1954046803105d9023632a80370002021c046801d001a086c1bf80111f0e028404d84f301ae06341d088c5094e101405dc19d02563872018c37f0caa021c01b8001011a274c00e800d1f0e03a405683110e7200c406383890175031e096869f1d06054a05dc00d0caa1b043628151066e16f43f9835d0c4d00c639c803106fe0dbc0e3408d86fe3e1c80c839f05ca0c04362408786fe00dc32a8f87003a03a400680ad049604b434f8d8b01cd01861ed80e68023195405d80c70c56301c195400186fe19547c3801d01d200342b88577000236640308178800300040088571003a03a40468061a0f20432008c37f0caa3e1c00e8e7f0836102c35c80f111bd0006006801d06fe0004365839900c2004487981f10d7e0c8419b81eb0fe5000600080c901aa030c1dd4001803a03a40468467001a08ac1bf86551f0e04b434f80ad0002023c04380a1013603340ce84970f36005c0cc40cd86fe3e1c1dd9019073e226c212878a8003) (ReplayFast.packedGroup 6 0x4dc03d40a180960202028c081009603fc07b80c3005210bc01f80810bb603f404680568007000c05e402380060142000c0230001027e13280008137137400040998232000204bc001000621a204ac00301b60002048c00310d5023e3f28000811b2134000408b800613da044c003113d021e45180008093012400040859c9e0002041cd3b0001020637f800080ff000c82f407d8dde000203dc003070d01d634b800080db1b1c000406b8d9a0002032c0031615018e00189ba80c3000c195405980060e8a029c0031639012e3098000808f000c192403b80060d4201bc003149500ce34c80008063000474980c10c2609b2016c0011d26030c3098fbe804f1f04000401d837a03c2004c7fb00010016001800100362c2c55886c700462dd40fd81dd14ca001400e838907161b0435f88a315c215c4004801f0496367c3af87bb1d11007e000865506060cdc450829505c90076001800116160774532865506620eac3ad877f04961d9c18181d516f1006649787db04422ea2001c0030001005e0c98a7280233cf4276400f802e383a000c0150002009c008800f006201b400f4011822e043400c81270d46004486140198022009c08b8019016e003435180528033009c000816703c1000600c82b1000207a400881a1100638ec08b817d004e077c01681550622023c2a78046803300040d081e90022200c01d400f803a003a000c0190002007a00cc1170022043400c80e702a6009c00680e50d46025a00cc0b70abe0062008c011021a00cc03081a102ee039a019c03700c601840d081270d5200cc08b80590302020c0c28fe901cd00ce1ad8032806f018400f817f022e16fc01b804a80c70184093810d0d52068441b801f01ca05fc08b85bf0666012c27d818702661c8c3ab82c50361018612e815300c20ccc006810d01ca02b40fa80b5067e1d64767877d06c6018c15b90f680c70184199800d01ca02d419f87571e46397407340618c86003c08b40598d9244da025c1f9045100ce0f181f92276020a018c03103ae02dc0868033009604940138059022e3cd43af87a5031207d202cc04b015a08b2019c1d7021a04940198a7b0282089c0d98cb48067045c0eb810d024a02dc013833313b603b479a8dc30ebe0fdc3d28de909f201640bf88370065016632985bf0426362411484b105aa3e62013c0270aee0182013c0270d4601642ca8015016e0044029c7c91d9e014c072406180b2165401381bf00221a8c35587850fde3c8c0a9806101ca00140138333002201643518595037e212412586551af6039a030c0270666004402c86a30b2a06fc424881501cd01660b3862f023d014e5a8801a809f005405b4027804e00ee00f8116804f009c08b801501d20044000869f009d009e01386a1022e00540088651001e2a540f486ab0f0a049c0a9806b0219009e08b880f0b7e00ea008c1670212065c2df8011004e045c01dc0811e5e09d487683390416027a013c1970c863ad4199835b02a6014c1a087590efa009c0f981830755009e013833300a60d043ab8f23002204240cb81670c8600ec1c2835b0b7e1c740fc81e3010602a40c2818f185a082c7fa88e31ba5009e0088019024e0604013866d00ab061404140538022065c0848167023a014c01d81270252009a01dc3850075014e08481970b7e004402a8167002a04340d0812500a6075a02ac2110771014e107820311ee2704396403ba2022ffc0e58059031e270405087050aea082c015401180761d7c3d28015021a190c02a8197070a06240eb81090002045c1998ecf06c606142df8061023a00440e281c9041e080c7a7805280c33234086405580761d7c3d287290eae005408684fb026a065c084819f0d52190c09381a10266147c08b817d092608247c381548077005408681970212015436480cb024e00ec237811680ab065c030838500a9018600a810d032e04240938577030200ec847811680ab012c08b8333002a043427d81090d5208d419f834103ae092c08e8d8907ee00440c283630f421462008c109032e16fc32180cb038a1144101801100a7270431d404b80960004003404f83d2039c0d081d8804f0054086401f803e012c003801506fe04fa00fc0150342039409380e70662007c0a98031023e060405180268063059c317401f81ce005408681a102ee007a013c015021a04a40f48ed51c761a8434f81f903c6020c05480e9030a084c7f780910269007e0f18c06802f0aa484b4015a062392c39d8017003e009c00a8c9b0bb617740188053043e058c7bc81148063007c64d88330339005e00a8017097e009e00a801f02621cec205802702ce238a013c04f002b326c00f825b00620cbc00f802703d2005408e8055207e0d04767801f002e078c0cb86a1039a074a02ac031065e007c01381e9002a047400b903f032e11840fe4031802a326c4608f9a804f326c00f8ee514b2009c01884c709da06740294031803e326c1ab883309da06747114027803e02b4013883314b20474018405386aa388a013c01714d5005600f80151c96014c00b8ee5001e012c1738027000d014e00a810b00a604e439d840b00aa203c0c5802a80ab005402981391c96042c00f80e900c2170c4d9808900a9018600a80530e76102c09c850100c202243b44061803e03a400a80530272392c08585011cda)) (q (ReplayFast.packedGroup 6 0x2c00783310102012c046804f0036000c0298be114ee00143ac80110efa15c41d483ab0622165c0fd89eb001a13b400483d6800b000c040804b001e0cc4005801b00a62f8453b80051faa001c4f540118006020402580530ebe1eec2cc8e89032627ac0068b5e8017003c02780810096006c0018389010615c4029838b15de002c3af87bb0b323a240c989eb01322d7a005c0810096021c03e8d9f1d66092c53b814b06fa002a007c0810096000c5624009802a0022005c06d003d001e0368844800b00545bc40038016006c003800300c6003c040860b0cf6000c00389a2800700540368007001e093c0028129068a1d5c3b1800303aa0e24360817703c5003e01b8007131a00540038017000204a42b68a3914e607ec0bb80551fd1001e00d85e90102182c046800f049e000c345825f1d661d743ab873f0f861d8c013828703aa0e246c7807d0bb619646e682210be9000e1278081008e17a400180271b42176c0038f0300260062007ca3900da17a40468001008e006c12f8037004e36fc00e80111d92003c167401d84be1a2c198838b04c2346c0d68293030a1d9408e81f303861d640208d9f0496126a005c06d063900260058008802f00144c3401194820c6400d400f802e296a003cf6f0dce3c0c5cf8045000e00aa005c01d0066002c01687771cdd002e010801d0136002c00880b71b12010c02083e9007605c481f853b0a6e19042468ae90a1a07e421785e520ca1a8406986b10396003c039803d0045008600e809b1ede441c06181710066174c81f853b0e4210ba00ec00b0d5a01d400e8f6f0186008433981e50bbe170421740218d5e1ab403a81a5001600745b0851502e2175481f890308ad0076356807516c205c446085e08017002c01480a1002713346548084802301ac2d5400b80da026c0058081012e001c0098077007e02042ed8057013e0182005c081000e004c03b803f0bb6175c046806d0b8600a401088cd0896092414f8b0506ca1aca003c01101f601440038d83002203ec00a800b003a001c672802f006a004c03c815d018202fc028802506b60364117806f035638dc06f8d0d05de37ac11c807f1b6a353437c814e805f004407d800701de321a003c0bf00220094003800b0052004c01088cd0102030c10081f701090096012815b02e2002200ec02f0021001e0248011002603bc07c80d9045e001c0178079003a05740538d09190a338402d8039091e0414399814311b500766828c811c7237fc25b8cdd006a06ac0af8092800f00740248025017e014400880fb001600a40098021119a06d4040801501de03e406c80c3018208bc4e585db1366012c24180790062057422582490cd60a64003814500ba0164642804d1b6501766668df918de33ec0d5873300fe1be469b4059896e01646458c5718be30942f881cf01c101660268db91b1e32ec2f8906e809b0afc0758271131a019c66340498102005400880ef01f201441178d7f1aca31340538d791396176c01884831aa6356c13880ea803b00740408015002203bc07c805101b235fc6b28cf1189a017c05384b705e6076c6bc813b1396176c37984830e8e354a00ec025002a004c008800b0712014407d81b5003a051404080f901de012405380fb01b20224038803100b901266428ce11c0a06ac1d38062803b00a401080130039002e0408015002203bc07c805101b202fc060802900260164004802f012a08042fe807902ba05c4024800b009a017602e8c93184a34240348cfa80bb016c02e8dbf198e317c0328dd080bb074417c834700ba3214670870f044605ca02ec4b700b901366bf8d65196a33c46ad84b705e6076c082834702c1002e008801300f2057407780fb00a203641178ce500f633bc6ac8c4b1afa1cd408282f9006a055c005804c80f7004407780fb190e01be00880fb19ca004c03c815d006a06ac0e8801101f203ec117806f0906272c68682d7020a013438982250e5e05946fe406f80de3432024c0110012004c040807902e200a40608095040200bc05f8059002a03bc07d80510092272c2418c7f19aa35cc0378d0280e338f466e8e391bfe35e4640806980be019625b81ab017101267198e37014e38b2017c0430011004600a8010803337fc0248bec8023030c01480a1085e009401080131366019401f80110bca194c00084ec8023000401780a1010201940618029085e00fc03685d918c600940098145047203d43ca80211366014405f84ed002201ec0388213212e0de400c86bb0846052400d89a3131a01a44f5407b80ca030c01480a1085e00fc04085d900221e5400981a9011e083475c40658102176c03280a1018209b402b4065810200bc0618029014210bc08080f3007e176c2eb804706fa37ea024c2211c0900be05f80c100b2028402880250042004c4d9806d000201240418b050ae2022c269810101ea13b404e817b023a01ec05b81451f0600bc11e874309f2118c10985470f5a1eac76787b70b3209f2017c00109da01b4740811d09a619342f280af1f320a2c0fa85e507ee000405b80a3005e019400d8ae11562024437440a395d624145ba409d8c9a004c0108025136614bc43882330bca12743de408b80da030405f805901422c143268029018610bc028803f002a272c045800d013a011c081408b81161aca03dce431f06) (ReplayFast.packedGroup 0 0x27000202040258003171e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27304 : (runProg 6 (evenMask 217) (s27304,get4 s27304 0) p27304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h56 h64 h84 h90 h91 h107 h108 h110 h114 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27304 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3915 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R (R (R Z5112 u56 56) u84 84) u120 120),Z780,Z780⟩,⟨Z1730,(R (R Z6865 u44 44) u108 108),Z1730,Z1730⟩,⟨Z2652,Z7712,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4321 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R Z5418 u91 91),Z986,Z986⟩,⟨Z1923,(R (R Z7012 u44 44) u108 108),Z1923,Z1923⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4663 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R (R Z5605 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3385⟩,⟨⟨(R Z597 u108 108),(R Z4922 u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1541 126),Z5819,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2434 107),Z7472,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z804,(R Z5165 u84 84),Z804,Z804⟩,⟨(R Z1787 u43 43),Z6905,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2726,(R Z7757 u28 28),Z2726,Z2726⟩⟩,⟨⟨Z290,(R Z4361 u91 91),Z290,Z290⟩,⟨Z1062,(R Z5457 u91 91),Z1062,Z1062⟩,⟨Z1957,Z7061,Z1957,Z1957⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u26 Z452 26),Z4738,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1222,Z5648,Z1222,Z1222⟩,⟨(R (R Z2162 u44 44) u58 58),Z7308,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3445⟩,⟨⟨Z651,(R Z4962 u91 91),Z651,Z651⟩,⟨(R u127 Z1595 127),Z6431,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z7518 u44 44) u108 108),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R Z5232 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6934,Z1831,Z1831⟩,⟨(R Z2771 u125 125),(R (R Z7813 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4498,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1089,(R Z5492 u91 91),Z1089,Z1089⟩,⟨(R u71 Z2010 71),Z7099,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R Z489 u90 90),(R (R Z4823 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5702 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2304,(R (R Z7366 u44 44) u108 108),Z2304,Z2304⟩,Z3517⟩,⟨⟨Z692,Z4992,Z692,Z692⟩,⟨Z1643,Z6743,Z1643,Z1643⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7586,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z5270,Z928,Z928⟩,⟨(R Z1869 u108 108),(R Z6972 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2864⟩,⟨⟨(R u7 Z338 7),Z4560,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,(R (R Z5548 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2058,(R (R Z7154 u44 44) u108 108),Z2058,Z2058⟩,Z3328⟩,⟨⟨Z548,Z4885,Z548,Z548⟩,⟨(R Z1470 u30 30),Z5745,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),(R Z7434 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3570⟩,⟨⟨(R u71 Z736 71),(R (R Z5033 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z6808 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z7639 u44 44) u108 108),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,(R Z5123 u84 84),Z790,Z790⟩,⟨(R u114 Z1744 114),(R (R Z6879 u44 44) u108 108),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2665 u123 123),(R (R Z7723 u44 44) u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4327 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z996 u28 28),(R Z5427 u91 91),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1931,(R (R Z7031 u44 44) u108 108),Z1931,Z1931⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z405 1),Z4667,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),Z5613,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7274 u44 44) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3413⟩,⟨⟨Z620,Z4929,Z620,Z620⟩,⟨Z1553,(R (R Z5832 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7491 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,(R (R (R Z5175 u56 56) u84 84) u120 120),Z808,Z808⟩,⟨(R u107 Z1802 107),Z6919,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2744,(R (R (R Z7764 u28 28) u44 44) u108 108),Z2744,Z2744⟩⟩,⟨⟨Z294,Z4396,Z294,Z294⟩,⟨Z1072,(R Z5465 u91 91),Z1072,Z1072⟩,⟨Z1969,Z7070,Z1969,Z1969⟩,(R u62 Z3191 62)⟩,⟨⟨(R u26 Z459 26),Z4749,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1232 u120 120),Z5656,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7325,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3456⟩,⟨⟨Z657,Z4972,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6713,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2500,Z2500⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z5243,Z859,Z859⟩,⟨Z1845,Z6939,Z1845,Z1845⟩,⟨(R u62 Z2792 62),Z7826,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4504 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2018 71),(R Z7108 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z493,Z4836,Z493,Z493⟩,⟨(R Z1363 u28 28),Z5710,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,(R (R Z7379 u44 44) u108 108),Z2318,Z2318⟩,Z3525⟩,⟨⟨(R Z703 u110 110),Z5002,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1650,Z6761,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z7595 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3816⟩⟩,⟨⟨⟨Z155,(R Z4182 u84 84),Z155,Z155⟩,⟨(R Z966 u84 84),Z5285,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z6981,Z1894,Z1894⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z342 7),(R (R Z4580 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1126,Z5564,Z1126,Z1126⟩,⟨Z2071,Z7181,Z2071,Z2071⟩,Z3341⟩,⟨⟨Z573,(R (R Z4898 u56 56) u120 120),Z573,Z573⟩,⟨Z1484,Z5761,Z1484,Z1484⟩,⟨(R u62 Z2364 62),(R Z7446 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3577⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R (R Z6825 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z7669 u44 44) u108 108),Z2613,Z2613⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,(R (R (R Z5145 u56 56) u84 84) u120 120),Z796,Z796⟩,⟨(R u114 Z1752 114),Z6889,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2686,(R Z7742 u28 28),Z2686,Z2686⟩⟩,⟨⟨Z267,(R Z4332 u91 91),Z267,Z267⟩,⟨Z1044,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1044,Z1044⟩,⟨Z1940,(R Z7043 u28 28),Z1940,Z1940⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4701,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5628,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7293,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3424⟩,⟨⟨Z631,(R Z4952 u91 91),Z631,Z631⟩,⟨Z1565,(R (R Z5847 u56 56) u120 120),Z1565,Z1565⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7499,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6923,Z1818,Z1818⟩,⟨Z2757,Z7777,Z2757,Z2757⟩⟩,⟨⟨Z298,Z4414,Z298,Z298⟩,⟨Z1076,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1076,Z1076⟩,⟨(R Z1975 u110 110),Z7074,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨Z470,(R (R Z4781 u56 56) u120 120),Z470,Z470⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5669 u56 56) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2230 107),(R (R Z7339 u44 44) u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3472⟩,⟨⟨(R Z677 u30 30),Z4980,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1634,Z6732,Z1634,Z1634⟩,⟨(R Z2504 u110 110),Z7547,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4131 u84 84) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z878 26),(R (R Z5255 u56 56) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1856,(R Z6949 u28 28),Z1856,Z1856⟩,⟨(R u126 Z2807 126),(R (R Z7843 u44 44) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4524,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R (R Z5518 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z7132 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z515 u43 43),(R (R Z4856 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5725,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2336,Z7404,Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u7 Z713 7),Z5010,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,(R (R Z6789 u44 44) u108 108),Z1654,Z1654⟩,⟨(R u114 Z2589 114),(R (R Z7614 u44 44) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3830⟩⟩,⟨⟨⟨Z164,Z4224,Z164,Z164⟩,⟨Z971,Z5294,Z971,Z971⟩,⟨Z1905,(R Z6992 u28 28),Z1905,Z1905⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4639 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5581 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u120 120),(R (R Z7198 u44 44) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3357⟩,⟨⟨Z580,(R Z4908 u84 84),Z580,Z580⟩,⟨(R Z1495 u125 125),Z5769,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,Z7456,Z2401,Z2401⟩,Z3593⟩,⟨⟨(R u71 Z751 71),(R (R Z5054 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z6841 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7692 u28 28),Z2632,Z2632⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,(R Z5152 u84 84),Z800,Z800⟩,⟨(R u114 Z1757 114),Z6894,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2706 114),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z284,(R Z4356 u91 91),Z284,Z284⟩,⟨Z1054,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1054,Z1054⟩,⟨Z1949,Z7056,Z1949,Z1949⟩,(R (R (R Z3118 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z431 65),(R (R Z4722 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1193,(R (R Z5635 u56 56) u120 120),Z1193,Z1193⟩,⟨(R (R Z2157 u44 44) u58 58),Z7298,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3430⟩,⟨⟨Z646,(R Z4956 u91 91),Z646,Z646⟩,⟨(R u127 Z1583 127),(R (R Z5866 u56 56) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z7508 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R (R Z6928 u44 44) u108 108),Z1824,Z1824⟩,⟨(R Z2766 u125 125),(R (R Z7799 u44 44) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4458 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5484 u91 91),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z7084,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3247 127)⟩,⟨⟨Z481,(R Z4805 u91 91),Z481,Z481⟩,⟨(R u121 Z1279 121),(R (R Z5684 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7353 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3495⟩,⟨⟨Z683,Z4987,Z683,Z683⟩,⟨Z1639,Z6737,Z1639,Z1639⟩,⟨(R u57 Z2521 57),(R (R Z7563 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5264,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),Z6959,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2825,(R (R Z7849 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z334,Z4540,Z334,Z334⟩,⟨Z1114,(R (R Z5539 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2041,Z7146,Z2041,Z2041⟩,Z3322⟩,⟨⟨(R u107 Z526 107),Z4866,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5734,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7418,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R u7 Z720 7),(R (R Z5018 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,Z6797,Z1658,Z1658⟩,⟨(R u114 Z2599 114),Z7626,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3840⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4244 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z977,Z5305,Z977,Z977⟩,⟨Z1919,(R Z6996 u28 28),Z1919,Z1919⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),Z4643,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z7231,Z2083,Z2083⟩,Z3376⟩,⟨⟨Z593,(R Z4914 u84 84),Z593,Z593⟩,⟨(R Z1499 u125 125),(R (R Z5780 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2428 107),(R (R Z7464 u44 44) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3613⟩,⟨⟨Z771,(R (R Z5088 u84 84) u91 91),Z771,Z771⟩,⟨Z1713,(R Z6846 u28 28),Z1713,Z1713⟩,⟨Z2642,(R (R Z7701 u44 44) u108 108),Z2642,Z2642⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,(R Z5113 u84 84),Z785,Z785⟩,⟨(R Z1735 u50 50),(R (R Z6870 u44 44) u108 108),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2660 u123 123),Z7713,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4322 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,(R Z5421 u91 91),Z989,Z989⟩,⟨Z1924,Z7017,Z1924,Z1924⟩,(R u121 Z2963 121)⟩,⟨⟨Z386,(R (R Z4664 u56 56) u120 120),Z386,Z386⟩,⟨(R u71 Z1167 71),Z5606,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R (R Z7261 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386⟩,⟨⟨(R Z598 u108 108),Z4924,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1542 126),(R (R Z5820 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2435 127),(R (R Z7479 u44 44) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4030,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z805,(R Z5168 u84 84),Z805,Z805⟩,⟨(R Z1791 u43 43),Z6910,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2729,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2729,Z2729⟩⟩,⟨⟨Z291,(R Z4363 u91 91),Z291,Z291⟩,⟨Z1064,(R Z5460 u91 91),Z1064,Z1064⟩,⟨Z1962,(R (R Z7064 u44 44) u108 108),Z1962,Z1962⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z453,Z4746,Z453,Z453⟩,⟨(R Z1229 u84 84),(R (R Z5650 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,Z7309,Z2171,Z2171⟩,Z3451⟩,⟨⟨Z652,(R (R (R Z4963 u56 56) u91 91) u120 120),Z652,Z652⟩,⟨(R Z1600 u91 91),(R (R (R Z6555 u28 28) u44 44) u108 108),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2488,Z7520,Z2488,Z2488⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z5233,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z6936 u28 28),Z1834,Z1834⟩,⟨Z2772,(R (R Z7819 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4501 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1092,(R Z5499 u91 91),Z1092,Z1092⟩,⟨(R u71 Z2012 71),Z7100,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z490 u90 90),Z4824,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5703,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2308,Z7370,Z2308,Z2308⟩,Z3519⟩,⟨⟨(R Z700 u110 110),Z4994,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1644,(R (R Z6744 u44 44) u108 108),Z1644,Z1644⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7590 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z5273,Z938,Z938⟩,⟨Z1871,Z6973,Z1871,Z1871⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z339 7),Z4576,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1123,Z5559,Z1123,Z1123⟩,⟨Z2061,Z7158,Z2061,Z2061⟩,Z3333⟩,⟨⟨Z551,(R (R Z4886 u56 56) u120 120),Z551,Z551⟩,⟨(R Z1472 u30 30),(R (R Z5747 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),Z7437,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3572⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z6811,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R (R Z7648 u28 28) u44 44) u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z791,(R (R (R Z5124 u56 56) u84 84) u120 120),Z791,Z791⟩,⟨(R u114 Z1746 114),Z6884,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2666,(R (R Z7727 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4328 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1023,Z1023⟩,⟨Z1934,(R (R Z7033 u44 44) u108 108),Z1934,Z1934⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4698 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5614 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7275,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3415⟩,⟨⟨Z621,Z4933,Z621,Z621⟩,⟨Z1554,Z5833,Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z7492,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4050 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z809,(R (R (R Z5184 u56 56) u84 84) u120 120),Z809,Z809⟩,⟨(R u107 Z1805 107),Z6920,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2748,Z7769,Z2748,Z2748⟩⟩,⟨⟨Z295,(R (R Z4409 u56 56) u120 120),Z295,Z295⟩,⟨Z1073,(R Z5466 u91 91),Z1073,Z1073⟩,⟨(R Z1971 u110 110),Z7071,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u26 Z460 26),(R Z4764 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5659,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7332,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3458⟩,⟨⟨Z663,Z4975,Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6715,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7529 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4111 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5244 u56 56) u120 120),Z864,Z864⟩,⟨Z1847,Z6941,Z1847,Z1847⟩,⟨(R (R Z2795 u50 50) u56 56),(R (R Z7827 u44 44) u108 108),(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4505,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1101 u30 30),(R Z5504 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z7114 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z496,(R (R Z4846 u56 56) u120 120),Z496,Z496⟩,⟨(R Z1364 u28 28),Z5713,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,(R (R Z7384 u44 44) u108 108),Z2320,Z2320⟩,Z3530⟩,⟨⟨(R Z704 u110 110),Z5005,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1651,Z6764,Z1651,Z1651⟩,⟨(R u121 Z2550 121),Z7605,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩⟩,⟨⟨⟨Z161,(R Z4184 u84 84),Z161,Z161⟩,⟨(R (R Z967 u84 84) u91 91),Z5288,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1900,(R Z6982 u28 28),Z1900,Z1900⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z343 7),Z4582,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1127,(R (R Z5569 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2074,(R Z7192 u28 28),Z2074,Z2074⟩,Z3351⟩,⟨⟨Z574,Z4899,Z574,Z574⟩,⟨Z1485,Z5764,Z1485,Z1485⟩,⟨(R u62 Z2365 62),(R Z7448 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3579⟩,⟨⟨(R u71 Z746 71),(R (R Z5048 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z6829 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R (R Z7678 u44 44) u108 108),Z2619,Z2619⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z797,(R Z5146 u84 84),Z797,Z797⟩,⟨(R u114 Z1754 114),(R Z6891 u28 28),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2694 114),(R Z7743 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z268,(R Z4340 u91 91),Z268,Z268⟩,⟨Z1046,(R Z5446 u91 91),Z1046,Z1046⟩,⟨Z1943,(R (R Z7049 u44 44) u108 108),Z1943,Z1943⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4711 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1183,(R (R Z5629 u56 56) u120 120),Z1183,Z1183⟩,⟨Z2136,Z7294,Z2136,Z2136⟩,Z3425⟩,⟨⟨Z632,(R Z4953 u91 91),Z632,Z632⟩,⟨Z1574,Z5848,Z1574,Z1574⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7502 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z5210 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6924,Z1819,Z1819⟩,⟨Z2758,(R (R Z7778 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z309 7),Z4416,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R Z5471 u91 91),Z1077,Z1077⟩,⟨(R Z1976 u110 110),Z7075,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z473,(R Z4800 u91 91),Z473,Z473⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5670,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2233 107),Z7340,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3489⟩,⟨⟨(R Z678 u30 30),Z4983,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1635,Z6733,Z1635,Z1635⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z7548 u44 44) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4132 u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u50 50),Z5256,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1857,Z6950,Z1857,Z1857⟩,⟨(R u126 (R u114 Z2815 114) 126),(R (R Z7844 u44 44) u108 108),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4526,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1107,(R (R Z5529 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2030,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2030,Z2030⟩,Z3317⟩,⟨⟨(R Z518 u43 43),Z4857,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5728,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2339,(R (R Z7407 u44 44) u108 108),Z2339,Z2339⟩,Z3546⟩,⟨⟨(R u7 Z714 7),Z5013,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,Z6793,Z1655,Z1655⟩,⟨(R u114 Z2590 114),Z7616,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3833⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4226,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z973,(R (R Z5295 u56 56) u120 120),Z973,Z973⟩,⟨Z1909,(R Z6993 u28 28),Z1909,Z1909⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4640 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z5582,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),Z7203,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3372⟩,⟨⟨Z584,(R Z4910 u84 84),Z584,Z584⟩,⟨(R Z1496 u125 125),Z5770,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2405,(R (R Z7457 u44 44) u108 108),Z2405,Z2405⟩,Z3595⟩,⟨⟨Z758,(R Z5069 u84 84),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z6842 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2635,Z2635⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z801,(R Z5153 u84 84),Z801,Z801⟩,⟨(R u114 Z1758 114),Z6895,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7752 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R (R (R Z4358 u56 56) u91 91) u120 120),Z287,Z287⟩,⟨Z1056,(R Z5452 u91 91),Z1056,Z1056⟩,⟨Z1950,(R Z7058 u28 28),Z1950,Z1950⟩,(R (R (R Z3120 u108 108) u122 122) u123 123)⟩,⟨⟨Z436,(R (R Z4723 u56 56) u120 120),Z436,Z436⟩,⟨Z1194,Z5636,Z1194,Z1194⟩,⟨(R (R Z2159 u44 44) u58 58),Z7299,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3437⟩,⟨⟨Z647,(R Z4958 u91 91),Z647,Z647⟩,⟨(R u127 Z1588 127),(R (R Z5869 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7512 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z5220 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z6931,Z1825,Z1825⟩,⟨(R Z2767 u125 125),Z7800,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4459 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1083,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1083,Z1083⟩,⟨(R u7 Z1990 7),(R (R Z7091 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3257 127)⟩,⟨⟨Z484,(R Z4806 u91 91),Z484,Z484⟩,⟨(R u121 Z1280 121),Z5685,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7355 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3498⟩,⟨⟨Z684,(R (R Z4988 u56 56) u120 120),Z684,Z684⟩,⟨Z1640,(R Z6738 u28 28),Z1640,Z1640⟩,⟨(R u57 Z2522 57),(R Z7578 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,(R (R Z5265 u56 56) u120 120),Z919,Z919⟩,⟨(R Z1866 u108 108),(R Z6961 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u7 Z335 7),(R (R Z4542 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1116,Z5540,Z1116,Z1116⟩,⟨Z2043,Z7147,Z2043,Z2043⟩,Z3323⟩,⟨⟨(R Z540 u91 91),Z4878,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1447,(R (R Z5735 u56 56) u120 120),Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7419 u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z6802 u44 44) u108 108),Z1659,Z1659⟩,⟨(R u114 Z2602 114),(R (R Z7627 u44 44) u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3854⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4248,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z980,(R (R Z5307 u56 56) u120 120),Z980,Z980⟩,⟨Z1920,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1920,Z1920⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),Z4644,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5598,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z7244 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378⟩,⟨⟨(R Z594 u108 108),(R Z4917 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1530 126),(R (R Z5783 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2430 127),Z7468,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3614⟩,⟨⟨Z774,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z774,Z774⟩,⟨Z1714,(R Z6847 u28 28),Z1714,Z1714⟩,⟨Z2645,Z7705,Z2645,Z2645⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3947,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,(R Z5117 u84 84),Z787,Z787⟩,⟨(R u114 Z1741 114),(R (R Z6874 u44 44) u108 108),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2661 u123 123),(R (R Z7714 u44 44) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4323 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R Z5423 u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1925,(R (R Z7018 u44 44) u108 108),Z1925,Z1925⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4665,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5609,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R Z7268 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨(R u126 Z1546 126),Z5821,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2437 127),Z7489,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z806,(R (R (R Z5169 u56 56) u84 84) u120 120),Z806,Z806⟩,⟨(R u107 Z1793 107),(R (R Z6913 u44 44) u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2740,(R Z7760 u28 28),Z2740,Z2740⟩⟩,⟨⟨Z292,(R Z4364 u91 91),Z292,Z292⟩,⟨Z1067,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1067,Z1067⟩,⟨Z1963,Z7068,Z1963,Z1963⟩,(R u62 Z3181 62)⟩,⟨⟨(R u26 Z456 26),Z4747,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5653,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z7316 u44 44) u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3452⟩,⟨⟨Z653,Z4966,Z653,Z653⟩,⟨Z1606,Z6583,Z1606,Z1606⟩,⟨Z2489,(R Z7524 u28 28),Z2489,Z2489⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5237,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z6937,Z1837,Z1837⟩,⟨(R u62 Z2780 62),(R (R Z7823 u44 44) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4502 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1095,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2013 71),Z7102,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R Z491 u90 90),Z4834,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5705 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,Z7377,Z2310,Z2310⟩,Z3521⟩,⟨⟨(R Z701 u110 110),Z4995,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1646,(R Z6754 u28 28),Z1646,Z1646⟩,⟨(R u121 Z2544 121),(R Z7592 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R (R Z5274 u56 56) u120 120),Z940,Z940⟩,⟨Z1874,Z6976,Z1874,Z1874⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z4578 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1124,Z5562,Z1124,Z1124⟩,⟨Z2067,(R (R Z7163 u44 44) u108 108),Z2067,Z2067⟩,Z3337⟩,⟨⟨Z557,Z4887,Z557,Z557⟩,⟨Z1475,Z5748,Z1475,Z1475⟩,⟨(R u62 Z2360 62),(R (R Z7440 u44 44) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3574⟩,⟨⟨(R u71 Z740 71),Z5038,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R (R Z6814 u44 44) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7667,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3990 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,(R (R (R Z5135 u56 56) u84 84) u120 120),Z794,Z794⟩,⟨Z1749,Z6887,Z1749,Z1749⟩,⟨Z2674,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4330 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1030,(R Z5429 u91 91),Z1030,Z1030⟩,⟨Z1936,Z7037,Z1936,Z1936⟩,Z3071⟩,⟨⟨(R u65 Z418 65),(R (R Z4699 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5615,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7283 u44 44) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3417⟩,⟨⟨Z628,(R (R Z4934 u56 56) u120 120),Z628,Z628⟩,⟨Z1555,(R (R Z5835 u56 56) u120 120),Z1555,Z1555⟩,⟨(R u127 Z2441 127),Z7494,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4052 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,(R (R (R Z5187 u56 56) u84 84) u120 120),Z810,Z810⟩,⟨(R u107 Z1808 107),Z6921,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2749,(R (R Z7772 u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨Z296,(R (R Z4411 u56 56) u120 120),Z296,Z296⟩,⟨Z1074,(R Z5468 u91 91),Z1074,Z1074⟩,⟨(R Z1972 u110 110),(R Z7072 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨Z462,(R (R (R Z4765 u56 56) u84 84) u120 120),Z462,Z462⟩,⟨(R (R Z1234 u84 84) u120 120),Z5664,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),(R Z7333 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3470⟩,⟨⟨(R Z675 u30 30),(R (R Z4976 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6716,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7532,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4112 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z869 26),Z5247,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1848,(R (R Z6942 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u126 (R u114 Z2803 114) 126),(R (R Z7828 u44 44) u108 108),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4506,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R (R Z7124 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3302 126)⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨(R Z1365 u28 28),(R (R Z5714 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R (R Z7388 u44 44) u108 108),Z2332,Z2332⟩,Z3531⟩,⟨⟨(R u7 Z707 7),Z5008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R (R Z6775 u44 44) u108 108),Z1652,Z1652⟩,⟨(R u121 Z2551 121),(R (R Z7608 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3824⟩⟩,⟨⟨⟨Z162,(R Z4196 u91 91),Z162,Z162⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5289 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1902,Z6985,Z1902,Z1902⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z344 7),Z4624,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1128,Z5570,Z1128,Z1128⟩,⟨(R Z2077 u120 120),Z7195,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3352⟩,⟨⟨Z575,(R (R Z4901 u56 56) u120 120),Z575,Z575⟩,⟨Z1487,(R (R Z5765 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u62 Z2367 62),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3589⟩,⟨⟨(R u71 Z748 71),(R (R Z5051 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R Z6835 u44 44) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R Z7689 u28 28),Z2620,Z2620⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,(R Z5149 u84 84),Z798,Z798⟩,⟨(R u114 Z1755 114),Z6892,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2695 114),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z269,(R Z4343 u91 91),Z269,Z269⟩,⟨Z1051,(R Z5447 u91 91),Z1051,Z1051⟩,⟨Z1945,Z7054,Z1945,Z1945⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4712 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,Z5630,Z1184,Z1184⟩,⟨Z2143,Z7295,Z2143,Z2143⟩,Z3427⟩,⟨⟨Z635,(R Z4954 u91 91),Z635,Z635⟩,⟨(R Z1577 u63 63),(R (R Z5850 u56 56) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z7503,Z2454,Z2454⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4068,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5211 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z6925,Z1821,Z1821⟩,⟨Z2761,Z7780,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z310 7),Z4422,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R Z5481 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z7078 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z3245 127)⟩,⟨⟨Z477,(R Z4802 u91 91),Z477,Z477⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5680,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7346,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3491⟩,⟨⟨Z680,Z4984,Z680,Z680⟩,⟨Z1637,Z6734,Z1637,Z1637⟩,⟨Z2507,(R (R Z7557 u44 44) u108 108),Z2507,Z2507⟩,Z3756⟩⟩,⟨⟨⟨Z87,(R Z4142 u84 84),Z87,Z87⟩,⟨(R u114 Z897 114),Z5258,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1860,Z6952,Z1860,Z1860⟩,⟨(R u126 (R u114 Z2816 114) 126),(R (R Z7845 u44 44) u108 108),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4527,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z5530,Z1108,Z1108⟩,⟨Z2031,(R (R Z7141 u44 44) u108 108),Z2031,Z2031⟩,Z3319⟩,⟨⟨(R Z519 u43 43),Z4864,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5729 u56 56) u120 120),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7413 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,Z6795,Z1656,Z1656⟩,⟨(R u114 Z2596 114),(R (R Z7623 u44 44) u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3835⟩⟩,⟨⟨⟨Z189,Z4228,Z189,Z189⟩,⟨Z974,Z5296,Z974,Z974⟩,⟨Z1911,(R Z6994 u28 28),Z1911,Z1911⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z364 71),Z4641,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u120 120),Z7220,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3373⟩,⟨⟨Z586,(R Z4911 u84 84),Z586,Z586⟩,⟨(R Z1497 u125 125),(R (R Z5771 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7461,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3596⟩,⟨⟨Z761,(R (R (R Z5070 u56 56) u84 84) u120 120),Z761,Z761⟩,⟨Z1706,(R Z6843 u28 28),Z1706,Z1706⟩,⟨Z2638,(R Z7695 u28 28),Z2638,Z2638⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z802,(R (R (R Z5154 u56 56) u84 84) u120 120),Z802,Z802⟩,⟨Z1760,Z6896,Z1760,Z1760⟩,⟨Z2719,(R Z7754 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z288,(R (R (R Z4359 u56 56) u91 91) u120 120),Z288,Z288⟩,⟨Z1058,(R Z5454 u91 91),Z1058,Z1058⟩,⟨Z1951,Z7059,Z1951,Z1951⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨Z440,(R (R Z4724 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1205 u56 56),(R (R Z5644 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7300,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3441⟩,⟨⟨Z649,(R Z4959 u91 91),Z649,Z649⟩,⟨(R u127 Z1589 127),(R Z6131 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2478 u64 64),Z7513,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z5224,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z6932,Z1828,Z1828⟩,⟨(R Z2769 u125 125),(R (R Z7808 u44 44) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4462,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1086,(R Z5486 u91 91),Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z7096,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R Z487 u90 90),(R (R (R Z4810 u56 56) u91 91) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5690 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7357 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3505⟩,⟨⟨Z686,Z4989,Z686,Z686⟩,⟨Z1641,Z6740,Z1641,Z1641⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7581,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,Z5266,Z922,Z922⟩,⟨Z1867,Z6964,Z1867,Z1867⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z336 7),Z4548,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1118,Z5544,Z1118,Z1118⟩,⟨Z2048,(R (R Z7148 u44 44) u108 108),Z2048,Z2048⟩,Z3325⟩,⟨⟨Z546,Z4879,Z546,Z546⟩,⟨Z1461,Z5736,Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R Z7424 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3568⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6804,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2605 114),(R Z7633 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3858⟩⟩,⟨⟨⟨Z194,(R Z4316 u91 91),Z194,Z194⟩,⟨Z982,Z5308,Z982,Z982⟩,⟨Z1921,(R Z7000 u28 28),Z1921,Z1921⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4660,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5601,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z7250 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3382⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1535 126),Z5784,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2432 107),Z7469,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3615⟩,⟨⟨Z777,(R (R Z5100 u84 84) u91 91),Z777,Z777⟩,⟨Z1717,(R (R Z6852 u44 44) u108 108),Z1717,Z1717⟩,⟨Z2646,Z7707,Z2646,Z2646⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3974,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,(R Z5120 u84 84),Z788,Z788⟩,⟨Z1743,(R (R Z6878 u44 44) u108 108),Z1743,Z1743⟩,⟨(R Z2663 u123 123),Z7716,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4325 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z994 u28 28),(R Z5424 u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1928,(R (R Z7027 u44 44) u108 108),Z1928,Z1928⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5610,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7273,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨(R Z1547 u90 90),(R (R Z5829 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u107 Z2438 107),Z7490,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4038 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z807,(R Z5170 u84 84),Z807,Z807⟩,⟨(R u107 Z1799 107),Z6918,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2741,(R Z7761 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z293,Z4392,Z293,Z293⟩,⟨Z1070,(R Z5462 u91 91),Z1070,Z1070⟩,⟨Z1966,Z7069,Z1966,Z1966⟩,(R u62 Z3182 62)⟩,⟨⟨(R u26 Z457 26),(R (R Z4748 u56 56) u120 120),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5655,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7322 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3454⟩,⟨⟨Z654,Z4971,Z654,Z654⟩,⟨Z1614,(R (R Z6675 u44 44) u108 108),Z1614,Z1614⟩,⟨Z2490,(R Z7526 u28 28),Z2490,Z2490⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5240,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u44 44),Z6938,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2781 62),Z7825,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4503 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1097 u30 30),(R Z5501 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z7103 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z492 u90 90),(R (R Z4835 u56 56) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1358,Z5709,Z1358,Z1358⟩,⟨Z2316,Z7378,Z2316,Z2316⟩,Z3524⟩,⟨⟨(R Z702 u110 110),(R (R Z4999 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1649,(R (R Z6760 u44 44) u108 108),Z1649,Z1649⟩,⟨(R u121 Z2547 121),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),Z5275,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1879,(R (R Z6978 u44 44) u108 108),Z1879,Z1879⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z4579 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1125,(R (R Z5563 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2069,(R Z7178 u28 28),Z2069,Z2069⟩,Z3339⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4895 u56 56) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1481,(R (R Z5750 u56 56) u120 120),Z1481,Z1481⟩,⟨(R u62 Z2362 62),(R Z7444 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3575⟩,⟨⟨(R u71 Z742 71),(R (R Z5039 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6816,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7668,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3992 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,(R Z5141 u84 84),Z795,Z795⟩,⟨(R u114 Z1750 114),Z6888,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2675,(R Z7741 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z247,(R Z4331 u91 91),Z247,Z247⟩,⟨Z1032,(R Z5433 u91 91),Z1032,Z1032⟩,⟨Z1937,Z7038,Z1937,Z1937⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4700 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,Z5625,Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R (R Z7287 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422⟩,⟨⟨Z629,Z4935,Z629,Z629⟩,⟨Z1564,(R (R Z5844 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u127 Z2443 127),(R (R Z7497 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4054,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R Z5188 u84 84),Z811,Z811⟩,⟨Z1814,(R Z6922 u28 28),Z1814,Z1814⟩,⟨Z2751,Z7776,Z2751,Z2751⟩⟩,⟨⟨Z297,(R (R Z4412 u56 56) u120 120),Z297,Z297⟩,⟨Z1075,(R Z5469 u91 91),Z1075,Z1075⟩,⟨(R Z1974 u110 110),Z7073,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨Z467,Z4780,Z467,Z467⟩,⟨Z1235,Z5667,Z1235,Z1235⟩,⟨(R u107 Z2228 107),Z7338,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3471⟩,⟨⟨(R Z676 u30 30),Z4977,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1633,(R (R Z6727 u44 44) u108 108),Z1633,Z1633⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7535 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z875 26),Z5254,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1850,Z6947,Z1850,Z1850⟩,⟨(R u126 Z2806 126),(R (R Z7837 u44 44) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4507,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1104,Z5511,Z1104,Z1104⟩,⟨(R u71 Z2022 71),(R Z7128 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3303 126)⟩,⟨⟨Z514,Z4855,Z514,Z514⟩,⟨Z1439,Z5715,Z1439,Z1439⟩,⟨Z2334,Z7399,Z2334,Z2334⟩,Z3533⟩,⟨⟨(R u7 Z710 7),(R (R Z5009 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,(R Z6783 u28 28),Z1653,Z1653⟩,⟨(R u114 Z2587 114),Z7613,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3825⟩⟩,⟨⟨⟨Z163,Z4200,Z163,Z163⟩,⟨(R Z969 u91 91),Z5290,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1903,(R (R Z6988 u44 44) u108 108),Z1903,Z1903⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z4638 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2078,Z7197,Z2078,Z2078⟩,Z3353⟩,⟨⟨Z578,(R (R Z4906 u84 84) u91 91),Z578,Z578⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R u62 Z2368 62),Z7454,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3591⟩,⟨⟨(R u71 Z749 71),Z5052,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6837,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z7691 u28 28),Z2623,Z2623⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z799,(R Z5150 u84 84),Z799,Z799⟩,⟨Z1756,Z6893,Z1756,Z1756⟩,⟨Z2700,(R Z7749 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z270,(R Z4344 u91 91),Z270,Z270⟩,⟨Z1053,(R Z5450 u91 91),Z1053,Z1053⟩,⟨Z1948,Z7055,Z1948,Z1948⟩,Z3115⟩,⟨⟨(R u65 Z430 65),Z4716,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1187,Z5634,Z1187,Z1187⟩,⟨Z2154,(R Z7297 u28 28),Z2154,Z2154⟩,Z3428⟩,⟨⟨Z644,(R Z4955 u91 91),Z644,Z644⟩,⟨Z1582,(R (R Z5863 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2463,Z7506,Z2463,Z2463⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4071,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z5218 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z6926,Z1822,Z1822⟩,⟨Z2764,(R (R Z7787 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z313 7),Z4440,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1080,(R Z5483 u91 91),Z1080,Z1080⟩,⟨(R u7 Z1984 7),Z7082,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z3246 127)⟩,⟨⟨Z479,(R Z4803 u91 91),Z479,Z479⟩,⟨(R u57 Z1248 57),Z5683,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z7349 u44 44) u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3493⟩,⟨⟨Z681,Z4986,Z681,Z681⟩,⟨Z1638,Z6735,Z1638,Z1638⟩,⟨(R u57 Z2518 57),(R (R Z7561 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩⟩,⟨⟨⟨Z88,(R Z4148 u84 84),Z88,Z88⟩,⟨(R u114 Z909 114),Z5261,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1863,(R (R Z6955 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u126 Z2818 126),Z7848,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4528,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1113,Z5538,Z1113,Z1113⟩,⟨Z2035,Z7145,Z2035,Z2035⟩,Z3321⟩,⟨⟨(R u107 Z523 107),(R (R Z4865 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5730,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7416,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3563⟩,⟨⟨(R u7 Z719 7),Z5017,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,(R Z6796 u28 28),Z1657,Z1657⟩,⟨(R u114 Z2598 114),Z7625,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3837⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4243 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z976,(R (R Z5304 u56 56) u120 120),Z976,Z976⟩,⟨Z1914,(R Z6995 u28 28),Z1914,Z1914⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z365 71),Z4642,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5594,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u120 120),(R (R Z7223 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3375⟩,⟨⟨Z589,(R Z4913 u84 84),Z589,Z589⟩,⟨(R Z1498 u125 125),Z5772,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7463,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3611⟩,⟨⟨Z770,(R Z5071 u84 84),Z770,Z770⟩,⟨Z1712,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1712,Z1712⟩,⟨Z2640,Z7698,Z2640,Z2640⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4020,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z803,(R Z5155 u84 84),Z803,Z803⟩,⟨Z1766,(R (R Z6897 u44 44) u108 108),Z1766,Z1766⟩,⟨Z2725,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2725,Z2725⟩⟩,⟨⟨Z289,(R (R (R Z4360 u56 56) u91 91) u120 120),Z289,Z289⟩,⟨Z1060,(R Z5456 u91 91),Z1060,Z1060⟩,⟨Z1954,Z7060,Z1954,Z1954⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u26 Z450 26),(R Z4736 u91 91),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1210,(R (R Z5647 u56 56) u120 120),Z1210,Z1210⟩,⟨(R Z2161 u58 58),(R (R Z7303 u44 44) u108 108),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3443⟩,⟨⟨Z650,(R Z4961 u91 91),Z650,Z650⟩,⟨(R u127 Z1594 127),Z6215,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7515,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z5231,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z6933,Z1830,Z1830⟩,⟨(R Z2770 u125 125),(R (R Z7812 u44 44) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z7097 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z488,Z4822,Z488,Z488⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5699 u56 56) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2295,Z2295⟩,Z3512⟩,⟨⟨Z689,Z4991,Z689,Z689⟩,⟨Z1642,Z6741,Z1642,Z1642⟩,⟨(R u121 (R u114 Z2538 114) 121),(R (R Z7584 u44 44) u108 108),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4164 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z5269,Z926,Z926⟩,⟨(R Z1868 u108 108),(R (R Z6967 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2863⟩,⟨⟨(R u7 Z337 7),Z4558,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1119,Z5547,Z1119,Z1119⟩,⟨Z2057,Z7153,Z2057,Z2057⟩,Z3326⟩,⟨⟨Z547,Z4881,Z547,Z547⟩,⟨(R Z1469 u30 30),(R (R Z5744 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2354 62),Z7427,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3569⟩,⟨⟨(R u71 Z733 71),Z5032,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z6807,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7636,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4320 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R (R Z5310 u56 56) u120 120),Z983,Z983⟩,⟨Z1922,(R (R Z7005 u44 44) u108 108),Z1922,Z1922⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4662 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5604,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z7252 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3384⟩,⟨⟨(R Z596 u108 108),(R Z4919 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1536 126),(R (R Z5786 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R (R Z7470 u44 44) u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3616⟩,⟨⟨Z779,(R Z5111 u84 84),Z779,Z779⟩,⟨Z1723,(R (R Z6859 u44 44) u108 108),Z1723,Z1723⟩,⟨Z2651,(R (R Z7708 u44 44) u108 108),Z2651,Z2651⟩,Z3895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27304 ok27304)
