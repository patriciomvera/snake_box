import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391835) (lf 96768163708966) (lf 155653)) (node (lf 8265006124671624741008) (lf 1117019160485757030) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14295834821) (lf 8634085127377715462188) (lf 14295834821) (lf 14295834821)) (node (lf 15235326117) (lf 1071944680097038368) (lf 15235326117) (lf 15235326117))) (node (node (lf 1155211) (lf 83571943735320) (lf 114361960628286) (lf 1155211)) (node (lf 6862972516324592599178) (lf 8634031073187070640152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 8855337977568157040698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 93467615510536) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 123154631229480) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 8855473069064303984668) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 8634085138372831739968) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147447) (lf 122055186694156) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 1008911878976176192) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 981902372551442472) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 8855401042256591503444) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 6125057710773940551712) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3457383) (lf 7453277332776530870314) (lf 1204363)) (node (lf 24741763391493) (lf 837753097467265048) (lf 24741763391493) (lf 24741763391493)) (node (lf 118211393151171) (lf 8633941017687197483062) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777123) (lf 11812167728) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7527046280383705464964) (lf 1035911486239457304) (lf 122059750096976) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 774704900767809564) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 8634040099078023069754) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 114358336749576) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650343447) (lf 1080958477897957420) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 1116987273641295912) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 8265096218100487585864) (lf 6107619411) (lf 6107619411)) (node (lf 25502367860) (lf 91269531746326) (lf 25502367860) (lf 25502367860))) (node (node (lf 14832378013) (lf 1008916276754251848) (lf 14832378013) (lf 14832378013)) (node (lf 12953575599) (lf 7379517379178834346028) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195735) (lf 9150666041026793046100) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326251) (lf 96767761055776) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 855785096081817648) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 8633850929201975492632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 9150503894947532996662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016103) (lf 76974940848136) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695903) (lf 918820095219302428) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8633913981795782049820) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 9150666026733141884986) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107185) (lf 6051225687487578062860) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7896026205551489900678) (lf 1008906381418037302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 1080966172666970152) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804051) (lf 8855446071655795523656) (lf 14832804051) (lf 14832804051)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 963886877818667092) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 8043645201829859950636) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 9150666044325327929434) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 1044949473497317408) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3375485) (lf 130853695766576) (lf 1122313)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 9150620988537844842550) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407546245291) (lf 828750301493461000) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456909) (lf 100064886702120) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 8855355975473992138780) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 7896161332227578953792) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 828755799320117260) (lf 974931) (lf 974931))) (node (node (lf 12416393353) (lf 981886982677020730) (lf 12416393353) (lf 12416393353)) (node (lf 136901614297241) (lf 1035937872303685672) (lf 136901614297241) (lf 136901614297241)) (node (lf 999917328870719638) (lf 8855401037858544992332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 6494001596149522546714) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910169) (lf 1008926172358901850) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 8265060173910305767468) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 10067288086) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 127555698196516) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 12349390886) (lf 286739)) (node (lf 2886000675) (lf 1117021359509012586) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8855491092258906521644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906414757) (lf 792724802137096230) (lf 15906414757) (lf 15906414757))) (node (node (lf 1155085) (lf 819738704125280280) (lf 114362363281476) (lf 1155085)) (node (lf 8633913991695749628042) (lf 8634058094784834912280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 8486421110491804434490) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8191147077034557440008) (lf 1957999) (lf 1957999))) (node (node (lf 1286291) (lf 131950724382760) (lf 1286291) (lf 1286291)) (node (lf 1080961229026328720) (lf 9150666010240467468316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085524113) (lf 8855491103254022799424) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 1080969472745799744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 1008926169741606952) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853197) (lf 8634058127770183745620) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 1044925284241145888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3457387) (lf 909828291207708714) (lf 1597587)) (node (lf 11611185315) (lf 963853888912687128) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 7822320307239519846454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1507445) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 1080947482513244184) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 900805692213231644) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 8486484160886587736122) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 15570370568) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447049751) (lf 837769595577647158) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466533) (lf 1008906378532012072) (lf 1466533) (lf 1466533)) (node (lf 14295916691) (lf 9150539933640156676168) (lf 14295916691) (lf 14295916691)) (node (lf 1949918) (lf 828759098526138390) (lf 1949918) (lf 1949918))) (node (node (lf 2214846487) (lf 1080973870792310856) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 7379535393577343860780) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 8855473100950141190230) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522861) (lf 855785095008075808) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3506547) (lf 936849889374634032) (lf 1351813)) (node (lf 127005875364007) (lf 9150404799263056248856) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 9150539923744552026166) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 7674521149379438624776) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 981870489734168604) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 7822284264148849655836) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8043681241621995257920) (lf 7449862223) (lf 7449862223)) (node (lf 132507057856721) (lf 84671790792716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261025489527685128) (lf 1053942377423388726) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015642841239) (lf 954868679756480552) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 9150620998433449492552) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 122055857782806) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 1035944471588290644) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 9150449846254446313516) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457250336) (lf 9150639026026098540640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408193) (lf 6272640672762163413028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 936856486981271620) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 8486403077401597247512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 7379562422871689527354) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 6493992579054663139336) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940553) (lf 105562444922920) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 8855392004271011168284) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 8634031095177303195712) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007667) (lf 828759097855049740) (lf 1007667) (lf 1007667))) (node (node (lf 32437673631771) (lf 1080966174210916410) (lf 32437673631771) (lf 32437673631771)) (node (lf 136902151184537) (lf 954875276826345512) (lf 136902151184537) (lf 136902151184537)) (node (lf 12765696389844703002650) (lf 8855419052257054507084) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277079) (lf 93468823470106) (lf 3277079) (lf 3277079))) (node (node (lf 123705863938201) (lf 1080983764853276683) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235375299) (lf 7896161321232462676012) (lf 15235375299) (lf 15235375299)) (node (lf 1859779) (lf 101165405528090) (lf 1859779) (lf 1859779)) (node (lf 3457357) (lf 114360215797796) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7453376409769309945894) (lf 1138821)) (node (lf 15235063971) (lf 702645107438092312) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 7379535399074901999670) (lf 56630687948871) (lf 56630687948871)) (node (lf 129757540286628) (lf 792727000757698602) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 81000834017446539126980612) (lf 900803497418096664) (lf 111063962566726) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8634085116382599184408) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8043735281518988918842) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 127555697967112) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1253509) (lf 819749699509993516) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 918828887084204072) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 7896125307828606435400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 25233924212) (lf 87970996813846) (lf 25233924212) (lf 25233924212))) (node (node (lf 156132798865434) (lf 918844284206678088) (lf 156132798865434) (lf 156132798865434)) (node (lf 35738356211743) (lf 1053965465221333032) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 8634085149367948017748) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 91270202834976) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 127555698245674) (lf 2483101701)) (node (lf 11611185285) (lf 1053925882802274328) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 8486403093894271664182) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 13959602256) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 85771235426332) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 1080949679992406044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 8486511182484352008250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 6051207673089068548108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 918834388602028086) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 1116992771199516712) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 8634040106774604464200) (lf 14698569923) (lf 14698569923)) (node (lf 15973728446) (lf 855785094336987158) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228112411) (lf 1117002668079775816) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 8264979109117012951084) (lf 1581121) (lf 1581121)) (node (lf 14967070935) (lf 9150666042126304673878) (lf 14967070935) (lf 14967070935)) (node (lf 3408183) (lf 127555698163744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3408249) (lf 107763951239216) (lf 73735)) (node (lf 1035927981531652230) (lf 7379562404179991855128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747652) (lf 9150548930943806783542) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 6125012661583527231496) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731785) (lf 1053928084040663068) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 9150449837458353291292) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 8855337980866691924032) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919587536) (lf 90169349013516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261025489527685128) (lf 1080963975456096310) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 828762948696850582) (lf 1053947873035026472) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12618104422856248672278) (lf 8043735291414593568844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 6272613645666841002010) (lf 3178765) (lf 3178765))) (node (node (lf 35736342732825) (lf 981902375571374166) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115221553312) (lf 8043681230626878980140) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025113761) (lf 9150666050922397696102) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 6494019616045590200356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900799099506311300) (lf 83571943604235) (lf 13557497930) (lf 900799099506311300)) (node (lf 129204361732267) (lf 7822338305145354944536) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439491) (lf 8855301948771138011194) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062978719843958954) (lf 6272640657369000624136) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7674638256168252833928) (lf 112159514787880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446929) (lf 8634058096983858167836) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573325) (lf 8486466149786613104704) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 882806691430170636) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 900825487650652224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1080976068271767592) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 9150593979034708475980) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522841) (lf 855785094605422618) (lf 3522841) (lf 3522841))) (node (node (lf 106113677861009) (lf 1035951068658057312) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412128261) (lf 8855392013067104190508) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007331) (lf 792721503602212896) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 7010528451209908797478) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 114360350015526) (lf 1138823)) (node (lf 12013887651) (lf 8855139800492854706200) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 8855274924974350483510) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400242012121219142) (lf 855780694075883568) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552835717) (lf 963853892201398296) (lf 15570878534) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 9150620972045170425880) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793849541) (lf 8855392020763685584954) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090799) (lf 7674737322161552801800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1745029) (lf 900814492534374444) (lf 1745029) (lf 1745029)) (node (lf 1466515) (lf 1008900880973791272) (lf 1466515) (lf 1466515)) (node (lf 8855446076609772716176) (lf 8633995070778330677320) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712007864) (lf 90170020102166) (lf 16712007864) (lf 16712007864))) (node (node (lf 121506840682651) (lf 981894675969933319) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405487) (lf 1080992560946429992) (lf 106115691405487) (lf 106115691405487)) (node (lf 8265136760400524181660) (lf 8855473099850629562452) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195179) (lf 93469226123296) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 114360618450986) (lf 4630814725)) (node (lf 30239724216359) (lf 7379472332187444281368) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 1044962122311188646) (lf 5682227753418909384712) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1302663) (lf 837755301926486044) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 8633895967397272535068) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8855473085556978401338) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792661942320) (lf 7453160222693544607756) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782210711) (lf 963870384875814966) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 981886979388424232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531287650685304900) (lf 8634058121173113978952) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3318163) (lf 1071957876451164182) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1080976070084001868) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 9150422824656682041388) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967038159) (lf 8855473103149164445786) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 108862389141536) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3506553) (lf 114361021104176) (lf 1122439)) (node (lf 26940786663433) (lf 8633941001194523066392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 8634085132875273601078) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13355992209000575549514) (lf 6051252706886319079432) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5436088337) (lf 1116978478823964700) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8265042150715703230492) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8265060184905422045248) (lf 14966972615) (lf 14966972615)) (node (lf 974965) (lf 7453232280287582666764) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 864793392365174842) (lf 12416393367) (lf 12416393367)) (node (lf 12416639129) (lf 954873077803057192) (lf 12416639129) (lf 12416639129)) (node (lf 122060220809414) (lf 9150539935839179931724) (lf 122060220809414) (lf 122060220809414)) (node (lf 3162383) (lf 87971265249306) (lf 3162383) (lf 3162383))) (node (node (lf 87046200935750735069642768) (lf 1080981567642140758) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 8855337969871575646252) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 792710508083281932) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211591) (lf 828759099465662500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 123154362793995) (lf 1900728) (lf 106507)) (node (lf 102816082649251) (lf 8855355973274968883224) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 8043681238323460374586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726093) (lf 8191102041038283653128) (lf 15906726093) (lf 15906726093))) (node (node (lf 1466515) (lf 117657073008680) (lf 1466515) (lf 1466515)) (node (lf 132503030849709) (lf 8634085118581622439964) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 8265123235300205346880) (lf 132506252353743) (lf 132506252353743)) (node (lf 991349) (lf 107761535320076) (lf 991349) (lf 991349))) (node (node (lf 102814874558611) (lf 963875882433953856) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104749883086422042) (lf 1008922871206674472) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 120410684874907) (lf 9150639015030982262860) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 7674755346455666966554) (lf 3440925) (lf 3440925))) (node (node (lf 7084274890716363292816) (lf 1117015862219309152) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13758931139) (lf 8265123224305089069100) (lf 13758931139) (lf 13758931139)) (node (lf 15638225093) (lf 936836691275677728) (lf 15638225093) (lf 15638225093)) (node (lf 3359063) (lf 1044928583178731558) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 8191147093527231856678) (lf 286725)) (node (lf 8265006124671490523280) (lf 1117019160754192486) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13490495621) (lf 8855446056262632734764) (lf 13490495621) (lf 13490495621)) (node (lf 15906709701) (lf 1071944680499691552) (lf 15906709701) (lf 15906709701))) (node (node (lf 1269899) (lf 83572212170776) (lf 108864805060676) (lf 1269899)) (node (lf 8633859947400709554314) (lf 8855392002071987912728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9150485882748046737466) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 828759097586614280) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 126452897726504) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 9150620974244193681436) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085556881) (lf 8855446067257749012544) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 15570403340) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 1035933476472012864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 1053959967663112232) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 9150548947436481200212) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 6272631663363885400096) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3359083) (lf 7674638261661448142890) (lf 1335435)) (node (lf 10773096719422698307588) (lf 864774695634141208) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023044291) (lf 8855301946572114755638) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 127555160940592) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046286980976582794) (lf 1053925882802143239) (lf 15570960464) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 819740897712603164) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 8855401027962940342330) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943847) (lf 8191291192222633558024) (lf 16040943847) (lf 16040943847))) (node (node (lf 47830836387863) (lf 1116987274648551468) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 864791188308672552) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 8486457146985404858440) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 8191102048734865047574) (lf 1941725) (lf 1941725))) (node (node (lf 14832345229) (lf 1035937874518523976) (lf 14832345229) (lf 14832345229)) (node (lf 12953575583) (lf 7822239236948668891180) (lf 12953575583) (lf 12953575583)) (node (lf 15101321435) (lf 8855419057754612645974) (lf 15101321435) (lf 15101321435)) (node (lf 3375405) (lf 8191147090228696973344) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155205) (lf 3391859) (lf 882806693846089776) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 9150359763266782461976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 8265096208204882935862) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 5682272789415183171592) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695919) (lf 954848891969896476) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 9150422815860589019164) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 7527172407557188288576) (lf 7449731147) (lf 7449731147)) (node (lf 132507192074449) (lf 6125012663782550487052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 1116994970222805032) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 9150593976835685220424) (lf 14295916741) (lf 14295916741)) (node (lf 3547567) (lf 7674755344256643710998) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 1008922871206674439) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 8265006130714777223212) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818512) (lf 8634112177562782056544) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277119) (lf 122056528871456) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 12752191550) (lf 40134926082057)) (node (lf 58827831877675) (lf 7896107267041817853976) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829040083011) (lf 8855491097756464660534) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411962059) (lf 87970057289736) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940557) (lf 102263641554984) (lf 14026940557) (lf 14026940557)) (node (lf 26941055115281) (lf 9150503880653881835548) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412361) (lf 8043735284817523802176) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899))) (node (node (lf 101715631349897) (lf 1008908580172857402) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 1053952271081603112) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 9150548943038434689100) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 91269800181786) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954585) (lf 1008926169741606923) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161600707) (lf 8486421102795223040044) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 10067337238) (lf 6913024035) (lf 6913024035)) (node (lf 3408201) (lf 107763145932836) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 127555698212902) (lf 548899)) (node (lf 11208532131) (lf 1117021359777448042) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 9150638997438796218412) (lf 56630151028807) (lf 56630151028807)) (node (lf 129757943185604) (lf 101166210834470) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 42334217805837) (lf 837753102634795032) (lf 1044949475913236548) (lf 42334217805837)) (node (lf 1417261) (lf 8855419023669752184856) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8633995063081749282874) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 1044931879700398088) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295474323) (lf 136348502523944) (lf 14295474323) (lf 14295474323)) (node (lf 8855301943827497320592) (lf 819749693805658152) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178546321) (lf 9150639008433912496192) (lf 132505178546321) (lf 132505178546321)) (node (lf 206716307161204) (lf 1044919786011836438) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539877081226) (lf 1080969473014235200) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 1053962166686400552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853149) (lf 8855419056655101018196) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 6272640670563140157472) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3244399) (lf 936849888971980842) (lf 1597603)) (node (lf 1351843) (lf 981868287690604568) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 7896107283534492270646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1507451) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 954848888546983964) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 8634058113476532584506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 130851011411976) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 864791193073483830) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515685) (lf 1035927976698888232) (lf 1515685) (lf 1515685)) (node (lf 14698602707) (lf 8043744296414825070664) (lf 14698602707) (lf 14698602707)) (node (lf 1949886) (lf 7674638250666331865110) (lf 1949886) (lf 1949886))) (node (node (lf 4228128799) (lf 1080973869248479243) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 7527109346167288709164) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 9150621006130030886998) (lf 15101321423) (lf 15101321423)) (node (lf 3211569) (lf 891813892027105312) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1613957) (lf 3539315) (lf 12349472816) (lf 1613957)) (node (lf 819750800901554310) (lf 7379535382582227583000) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 8486466144289054965814) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081641) (lf 82472499068936) (lf 16712081641) (lf 16712081641))) (node (node (lf 2214731789) (lf 981870490002604060) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8486367050803601473564) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 8265042170506912530496) (lf 14027448523) (lf 14027448523)) (node (lf 132507057856689) (lf 87970325725196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261025489527685128) (lf 1053942375476805643) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015642742935) (lf 981890277923356712) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 8855491107652069310536) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 15570485270) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1080980467862077524) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 7527172396562072010796) (lf 106115624272048) (lf 106115624272048)) (node (lf 193520556703776) (lf 9150666047623862812768) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 13154844740) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 8633977029991542095896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 7822284280641524072506) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071986469458690250) (lf 828752500516749320) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879587985) (lf 109960223064104) (lf 11879587985) (lf 11879587985)) (node (lf 35737416572945) (lf 9150539909450900865052) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 8855392024062220468288) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 96766418878476) (lf 811091) (lf 811091))) (node (node (lf 32437539397651) (lf 1080966174479351866) (lf 32437539397651) (lf 32437539397651)) (node (lf 1116998273120780440) (lf 981896874993221672) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12765696389844702937114) (lf 9150566957436944203852) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293463) (lf 1044928582373425178) (lf 3293463) (lf 3293463))) (node (node (lf 106113677893777) (lf 1080983766665396314) (lf 106113677893777) (lf 106113677893777)) (node (lf 8338874188302428700867) (lf 8043735273822407524396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 891797396467007514) (lf 1859747) (lf 1859747)) (node (lf 3490125) (lf 15570599972) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 108862791794726) (lf 1204357)) (node (lf 11476983971) (lf 7379400274593406222360) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 7822257256844736544822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757942939812) (lf 101166479269930) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 95117487743109) (lf 918817895927611416) (lf 114362497499206) (lf 95117487743109)) (node (lf 26941055082509) (lf 8855446045267516456984) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 8265096210403906191418) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 104462731952136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1745049) (lf 837764098019508268) (lf 1745049) (lf 1745049)) (node (lf 1499315) (lf 954857684640038952) (lf 1499315) (lf 1499315)) (node (lf 8855378520966094717072) (lf 8043699260418551283784) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2040040) (lf 1044923084546768918) (lf 2040040) (lf 2040040))) (node (node (lf 156132597514252) (lf 918844284475113544) (lf 156132597514252) (lf 156132597514252)) (node (lf 34638576148527) (lf 1080987063388209192) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 8855446078252865290324) (lf 14832804045) (lf 14832804045)) (node (lf 3408169) (lf 1044926383752790048) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 107763548586026) (lf 4630585349)) (node (lf 1351813) (lf 1080947480969150488) (lf 1351813) (lf 1351813)) (node (lf 44535120453701) (lf 8633977046484216512566) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 13959651408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 774704907143184412) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 1116978477548240924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 8634085135074296856634) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723713616) (lf 6272568601973985820684) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 100615985504407) (lf 918834388870463542) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 864793387331960872) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 9150548940839411433544) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 936849887629803542) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 963882479503720524) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 8486340038001930223660) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 8634085152666482901082) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424567) (lf 104464342564896) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3424633) (lf 108863462883376) (lf 188423)) (node (lf 8486322024707295297670) (lf 7527136356769936703512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 8634058111277509328950) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117024664621465800) (lf 6272586614173472079880) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288473609) (lf 1080949681536499740) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 7527172387765978988572) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 9150485886046581620800) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919587504) (lf 1044925282898968588) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 153933775577096) (lf 1116992772206690358) (lf 153933775577096) (lf 153933775577096)) (node (lf 855785096552431766) (lf 1080969471201902632) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631495) (lf 8265096220299510841420) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 6493974574551758274586) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 1008923973335646294) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 8265042159511796252716) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 9150666053121420951658) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 7010528450110397169700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900803497552822404) (lf 9060024331) (lf 127556906319946) (lf 900803497552822404)) (node (lf 102815948431523) (lf 8043699234030272217112) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509461699) (lf 9150449853951027707962) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071985919098699946) (lf 828753600028393480) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 116557292929064) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 8855419025868775440412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178595533) (lf 8634040102376557953088) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 909828289194442764) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 918839886160166976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 1117004865827602472) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 8634112166567665778764) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 936849887898239002) (lf 3277083) (lf 3277083))) (node (node (lf 123705863905425) (lf 1053965467167572064) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953832472922519257092) (lf 9150539918246993887276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15772442819) (lf 101165808132128) (lf 15772442819) (lf 15772442819)) (node (lf 3473749) (lf 7453250308979743342630) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 122056931524646) (lf 1204359)) (node (lf 15235113123) (lf 9150287705672744402968) (lf 15235113123) (lf 15235113123)) (node (lf 118211393167559) (lf 9150422830154240180278) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400242012121219110) (lf 909823889604427824) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552966797) (lf 981868290710913048) (lf 130855172161606) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 8855491081263790243864) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 9150539925943575281722) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 108860778528776) (lf 16175194343) (lf 16175194343))) (node (node (lf 954848893111255172) (lf 900814492802809900) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12550856883) (lf 1035922479140667432) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 8855355999663247949896) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 6272640665065582018582) (lf 1007723) (lf 1007723))) (node (node (lf 10537361549) (lf 981894678989979720) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405471) (lf 1117021358502264872) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 9150621005030519259220) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 828759099197227040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 1044949474168406058) (lf 9463472261)) (node (lf 56628003282983) (lf 7527046284777389129752) (lf 56628003282983) (lf 56628003282983)) (node (lf 1477224663142154308) (lf 8486421108292781178934) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071984270166769830) (lf 6051162634893771505672) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1433735) (lf 864776899690758172) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 9150404801462079504412) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 9150620990736868098106) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 7674521151578461880332) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6715326495144419672198) (lf 981884783385329718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 1008908577555300392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 186924762046546) (lf 8855419050058031251528) (lf 186924762046546) (lf 186924762046546)) (node (lf 3350935) (lf 7453367393773962166294) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1117004866834595916) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 7379562415175108132908) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967038111) (lf 9150621008329054142554) (lf 14967038111) (lf 14967038111)) (node (lf 3440955) (lf 111061412429856) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1044949474571059248) (lf 1237127)) (node (lf 26940786647049) (lf 8855301930079440338968) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249731208) (lf 9150593966940080570422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13355992209000575549482) (lf 6125039683181291503624) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 5436219409) (lf 94567060045864) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 8633977032190565351452) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 8633995066380284166208) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 91268860657676) (lf 958563) (lf 958563))) (node (node (lf 101715631349911) (lf 900822189115768890) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 963880277192015912) (lf 16711622839) (lf 16711622839)) (node (lf 122060220809366) (lf 8043744298613848326220) (lf 122060220809366) (lf 122060220809366)) (node (lf 3211535) (lf 6272631660065350516762) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919787536) (lf 1117010364392734806) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 9150485875051465343020) (lf 13624713411) (lf 13624713411)) (node (lf 123709957996704) (lf 747680009367633942) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227975) (lf 96768029491236) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 126452897726475) (lf 15973417070) (lf 221195)) (node (lf 129204361715875) (lf 9150503878454858579992) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634004080183119200394) (lf 8265042167208377647162) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 1044926382142177288) (lf 15906726061) (lf 15906726061))) (node (node (lf 1728659) (lf 119855827861544) (lf 1728659) (lf 1728659)) (node (lf 132504104607919) (lf 8855446047466539712540) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556937) (lf 8634058116775067467840) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 108861046964236) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 981890280943468608) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1053958868151468072) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 9150666036628746534988) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 1044949473094664218) (lf 3490077) (lf 3490077))) (node (node (lf 8264866511433774596240) (lf 1053968765702455398) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295802051) (lf 8634058105779951190060) (lf 14295802051) (lf 14295802051)) (node (lf 15638225061) (lf 936836691678330912) (lf 15638225061) (lf 15638225061)) (node (lf 3424599) (lf 8781415882289246978086) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 1044931881713664038) (lf 548869)) (node (lf 2617548835) (lf 1080992562489983082) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 9150593961442522431532) (lf 14295867589) (lf 14295867589)) (node (lf 15906709669) (lf 792723702222815268) (lf 15906709669) (lf 15906709669))) (node (node (lf 1400971) (lf 774702707851493400) (lf 1044943978355015748) (lf 1400971)) (node (lf 8633913991695816810634) (lf 9150539907251877609496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 7822338323837052616762) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 7674638242969750470664) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 128651921014824) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 8855491083462813499420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178579089) (lf 9150593972437638709312) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 6051225692985136201750) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 1035933476740448320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 1080981565829988392) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305051) (lf 8265123246295321624660) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 6493992592248802672672) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3391851) (lf 96768432144426) (lf 1597579)) (node (lf 10773096719422698307588) (lf 900803493189976088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023109831) (lf 9150449851752004452406) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643239) (lf 127555160989744) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046286980775231620) (lf 1053925884748972056) (lf 15571075166) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 837755296490520604) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 9150548933142830039098) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943823) (lf 1044949471886704648) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832447000599) (lf 1116987274916986924) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416606373) (lf 900819985864507432) (lf 12416606373) (lf 12416606373)) (node (lf 14698586323) (lf 8634031099575349706824) (lf 14698586323) (lf 14698586323)) (node (lf 1933532) (lf 6494019608349008805910) (lf 1933532) (lf 1933532))) (node (node (lf 990879889489084556) (lf 1053952273028038728) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325111) (lf 8633895976193365557292) (lf 12819325111) (lf 12819325111)) (node (lf 123710025162959) (lf 9150566962934502342742) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391789) (lf 1044931881311010848) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 891813893100847152) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 7379517368183718068248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 8634031089679745056822) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 5903633718300100444168) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 7379562406379015110684) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 7822320312737077985344) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074417) (lf 6272586616372495335436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 1035927979182309430) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 900825483422728232) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 8634112164368642523208) (lf 14832804037) (lf 14832804037)) (node (lf 3383707) (lf 111060741341206) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 1008922873824018516) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 8633941012189639344172) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 9150621011627589025888) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 15570567200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 127556101013566) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 8043681219631762702360) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 9150639002936354357302) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 1044923083607244808) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715081) (lf 102263909990440) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 8486457122796149047324) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 8265096213702441074752) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007715) (lf 93467883945996) (lf 1007715) (lf 1007715))) (node (node (lf 828750302635278472) (lf 1008908580441292858) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 1080973869248479272) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 8265123241897275113548) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 6494019610548032061466) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454623) (lf 1080983764853276679) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 8633995055385167888428) (lf 15235342531) (lf 15235342531)) (node (lf 1892579) (lf 747682208390889498) (lf 1892579) (lf 1892579)) (node (lf 3457353) (lf 108862657576996) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 7453367402570055188518) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1117024658043895920) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 9150666019036560490540) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757943185572) (lf 936839989810561062) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 80999653353768227677749252) (lf 837753102903230488) (lf 122058944790596) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 9150566928849641881624) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 8855355991966666555450) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929839) (lf 855785093397463048) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1745043) (lf 136348770959400) (lf 1745043) (lf 1745043)) (node (lf 1080969475564880016) (lf 837764092583575592) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132506252353681) (lf 9150666030031676768320) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161204) (lf 6493974572352735019030) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1080983764853276712) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 9150566961834990714964) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 6494001599448057430048) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 12349423658) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1008889885857480728) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489772093574) (lf 8043681236124437119030) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526599) (lf 13288562758) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 1116976279800709144) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1008892084880736284) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8855419042361449857082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855513644349823500462) (lf 1044957168468213768) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517438318590189256710) (lf 864791193341919286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12349489316) (lf 1053942375476805672) (lf 12349489316) (lf 12349489316)) (node (lf 14430134467) (lf 8265105225299742343240) (lf 14430134467) (lf 14430134467)) (node (lf 1818814) (lf 96767089967126) (lf 1818814) (lf 1818814))) (node (node (lf 6375612447) (lf 1080973871060746312) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 7822257251347178405932) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 8855491115348650704982) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 909828290536620064) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 127555698294832) (lf 13221798021)) (node (lf 1035923583015338118) (lf 8633913979596758794264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 8634040096878999814198) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 1044917586049024008) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288473613) (lf 1008892087498440732) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8633941003393546321948) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 8486403099391829803072) (lf 14027448519) (lf 14027448519)) (node (lf 132507057660081) (lf 1044923083875680268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 153933775577110) (lf 1053942377691824182) (lf 153933775577110) (lf 153933775577110)) (node (lf 855785096552530086) (lf 1008911876090232872) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426780905495) (lf 9150639012831959007304) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 130851950936086) (lf 3260681) (lf 3260681))) (node (node (lf 18144022470681) (lf 1117009264881107028) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624272032) (lf 7822320301741961707564) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025212113) (lf 8855491124144743727206) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473729) (lf 91270471270436) (lf 3473729) (lf 3473729)))) (node (node (node (lf 684626317392527492) (lf 3539325) (lf 13289062470) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 8855337958876459368472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206375243971) (lf 8043645209526441345082) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690218) (lf 90169080578056) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027071633) (lf 109960491499560) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446953) (lf 8855401011470265925660) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750363153) (lf 9150539929242110165056) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 1044931879968833548) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 1116994971229945914) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1008918473160097832) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 8634085144969901506636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424537) (lf 96767358402586) (lf 3424537) (lf 3424537))) (node (node (lf 123705863938193) (lf 1117012563415990362) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 747685507328426016) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 130852890460196) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 111061815083046) (lf 1335429)) (node (lf 12013854883) (lf 8486204919017992585240) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 8043618185729653817398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 101166881873968) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 918817896196046872) (lf 1044949476047454278) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 9150593950447406153752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323595) (lf 8486457139288823463994) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194347) (lf 107761266884616) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286277) (lf 864785695515344940) (lf 1286277) (lf 1286277)) (node (lf 1532083) (lf 963864884028997672) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966672) (lf 8265060189303468556360) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712007864) (lf 6272631657866327261206) (lf 16712007864) (lf 16712007864))) (node (node (lf 156132798865420) (lf 954873081225707592) (lf 156132798865420) (lf 156132798865420)) (node (lf 11732412989545260630046) (lf 1117015860944044072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832803997) (lf 9150593983432754987092) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 6494019613846566944800) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 108863060230186) (lf 2483134469)) (node (lf 1368103) (lf 1116976278524985368) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8855337975369133785142) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166999238) (lf 1900667) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1433739) (lf 819740903148535836) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 8633850931400998748188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 9150593969139103825978) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317723713584) (lf 6493929530858903093260) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 118209782161559) (lf 954863185621057590) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579116744491030) (lf 900822184887795752) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8043744303020015894674) (lf 8265123239698251857992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 12349259798) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 1008918475777507404) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 8633913990591875072044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 8855446081551400173658) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 107762877497376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3449251) (lf 7674755358550294872112) (lf 319495)) (node (lf 26940786663461) (lf 7822284261949826400280) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 8855419040162426601526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61030076604459) (lf 7010456377123196321800) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 1080949681804935196) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 7822320292945868685340) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7822338327135587500096) (lf 14966972619) (lf 14966972619)) (node (lf 1085498367919390896) (lf 6272640659568023879692) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805780631) (lf 1116992772475125814) (lf 10805780631) (lf 10805780631)) (node (lf 855784546461073558) (lf 1116998268757737512) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 8634031101774372962380) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 828750302701420570) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 1035945571099918422) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8486403088396713525292) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095056) (lf 936823497136144392) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178821) (lf 93469494558756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900803498022609030) (lf 109960223064075) (lf 13960151120) (lf 900803498022609030)) (node (lf 129204227498147) (lf 8265060162915189489688) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 7527172404258653405242) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177963) (lf 7674593206973476683784) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237139) (lf 116557561364520) (lf 1237139) (lf 1237139)) (node (lf 91882494649641645491159056) (lf 9150566931048665137180) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085573321) (lf 8855401031261475225664) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 936849886958714892) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 918839886428602432) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957909034) (lf 963886874261880872) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066907) (lf 8855473095452583051340) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 12349292570) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454617) (lf 1080987064931844192) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853827) (lf 8855401020266358947884) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442787) (lf 101165808181280) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 7674611237864660615206) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 15570616358) (lf 1335431)) (node (lf 8338730055520019054755) (lf 774702701744554008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 7379562420672666271798) (lf 127007486189767) (lf 127007486189767)) (node (lf 13208400238163494748198) (lf 936845487368699952) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6346382602072256233604) (lf 981868290979348504) (lf 114362765934666) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 9150638986443679940632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849485) (lf 8043744288718243676218) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192058063) (lf 1044943974328483848) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 963864887317676076) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1053936877918584872) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 9150503904843137646664) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 828753600967917590) (lf 1007707) (lf 1007707))) (node (node (lf 14832345243) (lf 981894675969933323) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 1117024657037197352) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 8855491114249139077204) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 7305703374689027883040) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122437) (lf 3506545) (lf 122057199960106) (lf 1122437)) (node (lf 56628540153895) (lf 7822194189957278826520) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477224663142137864) (lf 8633995060882726027318) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1071983720075411622) (lf 6272523563778688778248) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 900805696441352220) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 7379535384781250838556) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 8855491099955487916090) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107241) (lf 82472767504396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7895918115861830975622) (lf 981884783653765174) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503480342) (lf 1035930175722176552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 186924762046532) (lf 9150566955237920948296) (lf 186924762046532) (lf 186924762046532)) (node (lf 3449251) (lf 7674728322658879438870) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 1117004867103031372) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 7527136367765052981292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 8855491117547673960538) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473723) (lf 1044946174962384928) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3187075) (lf 122057602613296) (lf 1368199)) (node (lf 1333091880732508196) (lf 9150449835259330035736) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 8634112154473037873206) (lf 1663051) (lf 1663051)) (node (lf 13355992209000575352874) (lf 6272613635771236352008) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 9731940489) (lf 94567328481320) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 8855337961075482624028) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8855355995265201438784) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 1044926382410612748) (lf 1007735) (lf 1007735))) (node (node (lf 10805780617) (lf 900822189384204346) (lf 10805780617) (lf 10805780617)) (node (lf 106115288719513) (lf 981894675969933352) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211594469526) (lf 8265105227498765598796) (lf 118211594469526) (lf 118211594469526)) (node (lf 3244303) (lf 7010501423015074758682) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 1117010364661170262) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 7822338316140471222316) (lf 14161584323) (lf 14161584323)) (node (lf 123709823778976) (lf 101165137092630) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260743) (lf 1044931881579446308) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 702645113813434392) (lf 130857454469230) (lf 352267)) (node (lf 129205167055019) (lf 8043735262827291246616) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456714) (lf 8486403096093294919738) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974509) (lf 6494019600652427411464) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 119856096297000) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 9150593952646429409308) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579145) (lf 8855419045659984740416) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 981890281211904064) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1080980466318344232) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 8265105231896812109908) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 122056126218266) (lf 3522845) (lf 3522845))) (node (node (lf 8265006124671624773784) (lf 1080990363466727526) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111747322053) (lf 8855419034664868462636) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906660549) (lf 10738376736) (lf 15906660549) (lf 15906660549)) (node (lf 3490135) (lf 828759099599880230) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 909828290939273254) (lf 155659)) (node (lf 2885984291) (lf 1080992562758418538) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 9150620983040286703660) (lf 13758931077) (lf 13758931077)) (node (lf 15637979301) (lf 792724801734443046) (lf 15637979301) (lf 15637979301))) (node (node (lf 1663115) (lf 774702708119928856) (lf 111063828348996) (lf 1663115)) (node (lf 8633913990596238000266) (lf 9150548914451132366872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 8043699252721969889338) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 96766150443016) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253523) (lf 131950455947304) (lf 1253523) (lf 1253523)) (node (lf 1080969475564880044) (lf 9150638988642703196188) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353737) (lf 9150620994035402981440) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986667575) (lf 6125012669280108625942) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539944263818) (lf 1053947875249963072) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 1117010363385823272) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853205) (lf 8486484175180238897236) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 90170691190816) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3441003) (lf 1044931881982099498) (lf 1335443)) (node (lf 11611185315) (lf 954846689523728408) (lf 11611185315) (lf 11611185315)) (node (lf 7896134315035445444742) (lf 7527172402059630149686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 114361558327376) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 1053925885017407512) (lf 15973810286) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 864776894657396764) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 8265123232001670463546) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 122054918258696) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832446984211) (lf 837769595309211702) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515699) (lf 981884780365135912) (lf 1515699) (lf 1515699)) (node (lf 14295916739) (lf 8855392028460266979400) (lf 14295916739) (lf 14295916739)) (node (lf 16040845503) (lf 93468555034646) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214846491) (lf 1053952273296474184) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 9150404810258172526636) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 9150593984532266614870) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 8781442900588476366880) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 909828291610361904) (lf 13221601413)) (node (lf 127005875298467) (lf 8633895965198249279512) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147913) (lf 8855392018564662329398) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 6272568599774962565128) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 963856091224653852) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 7896107289032050409536) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 828747003226963980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619768329) (lf 1053942375476805639) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 918839882200645672) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960574963908) (lf 8855473093253559795784) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178761) (lf 114359276273686) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 1008922871206674443) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 8855301941074556616748) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 8855491120846208843872) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375425) (lf 130852622024736) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 909834889216999492) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 8265042148516679974936) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 6272631650169745866760) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456905) (lf 105562176487464) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8634031075386093895708) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 8486457142587358347328) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007699) (lf 1044928581433901068) (lf 1007699) (lf 1007699))) (node (node (lf 1269787) (lf 1053944576715079738) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1117002666804314152) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844703002698) (lf 8634058123372137234508) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227927) (lf 828755800259641370) (lf 3227927) (lf 3227927))) (node (node (lf 106113677893785) (lf 1080983766396960858) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 1925347) (lf 765696606900404250) (lf 1925347) (lf 1925347)) (node (lf 3195211) (lf 111061680865316) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 107763280150566) (lf 1106053)) (node (lf 12013838499) (lf 1117024658312331376) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 7084387493895012302902) (lf 56630687883331) (lf 56630687883331)) (node (lf 127558517031076) (lf 11141079078) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 81000833945388945089052676) (lf 864774700399067160) (lf 15570862148) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8486511163792654336024) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 9150503897146556252218) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110620845065368920025317422) (lf 12349145096) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286297) (lf 819749699241558060) (lf 1286297) (lf 1286297)) (node (lf 1080969475564863632) (lf 900814488306286632) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609906966728) (lf 7822338331533634011208) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 206716307161204) (lf 828750302432985110) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1117012562409111592) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 8486511196778003169364) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3309935) (lf 999900283755282474) (lf 872488965)) (node (lf 1417381) (lf 1035911484024356888) (lf 1417381) (lf 1417381)) (node (lf 8486466157489704943750) (lf 8265042165009354391606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 13556998218) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 85770966990876) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 1053928081825529884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 9150566947541339553850) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 5682272791614206427148) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279848181766) (lf 900819990092513334) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 1080963973643681832) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 8486466154184659615816) (lf 14430134419) (lf 14430134419)) (node (lf 15973728446) (lf 1044931880639922198) (lf 15973728446) (lf 15973728446))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 8043618180232095678508) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099727) (lf 9150639020528540401750) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 12349341728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3375481) (lf 104465416306736) (lf 1105927)) (node (lf 1035927981061849222) (lf 9150422813661565763608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 8855401025763917086774) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 6051225685288554807304) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435957261) (lf 1035913685262712860) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8855301932278463594524) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 8633977051981774651456) (lf 14966989007) (lf 14966989007)) (node (lf 132506789224625) (lf 6272631652368769122316) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 153933305790472) (lf 1080963975187660854) (lf 153933305790472) (lf 153933305790472)) (node (lf 855785096552530070) (lf 1035933474257109032) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12618104422856248672326) (lf 9150666034429723279432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293449) (lf 6125039693076896153626) (lf 3293449) (lf 3293449))) (node (node (lf 53328528793625) (lf 1117009265149542484) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624206496) (lf 7896107278036934131756) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025212065) (lf 9150639029324633423974) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506497) (lf 1044926384021225508) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 936859785516154954) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 8633941019886220738618) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458493610) (lf 1044925282630533128) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027202705) (lf 112159246352424) (lf 14027202705) (lf 14027202705)) (node (lf 62125695639569) (lf 9150548916650155622428) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858317001) (lf 8043744292016778559552) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 855785093665898508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 1116994971498381370) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 1053954470104891432) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610379350219) (lf 8855446073854818779212) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490073) (lf 1044931880908357658) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454621) (lf 1117012563684425818) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 8634031084182186917932) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 792721503199559712) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 6494019617145101828134) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1044946175365038118) (lf 1597573)) (node (lf 15235080355) (lf 8633778871607937433624) (lf 15235080355) (lf 15235080355)) (node (lf 118210990497987) (lf 8633913996089433210934) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808136231) (lf 101166881923120) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 954846692946640920) (lf 122059079008326) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 8634112137980363456536) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 8634031091878768312378) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090831) (lf 1044942874816839688) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1745053) (lf 864785695783780396) (lf 1745053) (lf 1745053)) (node (lf 1466531) (lf 981879282806915112) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906933904) (lf 8486421118188385828936) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2039992) (lf 6493992586751244533782) (lf 2039992) (lf 2039992))) (node (node (lf 10805813403) (lf 963880280480464968) (lf 10805813403) (lf 10805813403)) (node (lf 106115691405495) (lf 1117019159478976552) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 8634112170965712289876) (lf 14832738461) (lf 14832738461)) (node (lf 3522857) (lf 828755800662294560) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 111062083518506) (lf 4630618117)) (node (lf 30239321546787) (lf 6715389545532692463640) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 15972917358) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695883) (lf 819740903416971292) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 9150359765465805717532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 8634112156672061128762) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 7231799293808627335180) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782145171) (lf 954863185889493046) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 954865381221548072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 8486484168583169130568) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 127555698081814) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 1080976069815566412) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 8855274919476792344620) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 9150593986731289870426) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 1044942876427452448) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3473785) (lf 111062486171696) (lf 581639)) (node (lf 22542605918217) (lf 8043645190834743672856) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 9150566945342316298294) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 58830516477995) (lf 84671522357256) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 1116978478555529244) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8043681221830785957916) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 8043699256020504772672) (lf 16040714443) (lf 16040714443)) (node (lf 1085497268139327664) (lf 6494001588452941152268) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893321) (lf 864793392096739386) (lf 10268893321) (lf 10268893321)) (node (lf 12953526455) (lf 918844280247222312) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 8855392030659290234956) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 7010483408616565243930) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 1080981567373705302) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 8633977040986658373676) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095008) (lf 675616917771436044) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162439) (lf 1044928583044513828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 117656804573195) (lf 14899675230) (lf 1138699)) (node (lf 129205167038635) (lf 8633995044390051610648) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 7896107285733515526202) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 91268592222216) (lf 1941739) (lf 1941739))) (node (node (lf 1269907) (lf 117656804573224) (lf 1269907) (lf 1269907)) (node (lf 106114751783085) (lf 8486511165991677591580) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595529) (lf 9150548936441364922432) (lf 132505178595529) (lf 132505178595529)) (node (lf 15168323762) (lf 12349177868) (lf 15168323762) (lf 15168323762))) (node (node (lf 120407194837147) (lf 954868683179196480) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909018) (lf 981901273039798312) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 9150621000632472748108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 108861986488346) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454609) (lf 1117015861950873696) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495683) (lf 9150548925446248644652) (lf 13490495683) (lf 13490495683)) (node (lf 15906709731) (lf 891800695404544032) (lf 15906709731) (lf 15906709731)) (node (lf 3539285) (lf 93469628776486) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 7231916403891613597738) (lf 1597575)) (node (lf 1351717) (lf 819738698689347608) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 7822284278442500816950) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400242012120989734) (lf 11812118576) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7526974222789667537028) (lf 1008889888475185176) (lf 15570911306) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 9150666008041444212760) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 8486466146488078221370) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194319) (lf 111059801817096) (lf 16175194319) (lf 16175194319))) (node (node (lf 30238247673875) (lf 1008900883591462956) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 1080958476085461032) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 7896161336625625464904) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 7674593214670058078230) (lf 1007675) (lf 1007675))) (node (node (lf 10805813389) (lf 981894679258415176) (lf 10805813389) (lf 10805813389)) (node (lf 12953575607) (lf 6863008545114027376684) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393488019486) (lf 9150639019429028773972) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309867) (lf 7453277327278972731424) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 15570649130) (lf 11074084997)) (node (lf 56628540137507) (lf 8043555118842196099096) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614661) (lf 8855355989767643299894) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 6493884492663606050824) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433759) (lf 900805696709787676) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8043618171436002656284) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 9150639005135377612858) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107217) (lf 1044917586317459468) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026202252887867526) (lf 1008906381149601846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 1053944574500093992) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330785989) (lf 8634085142770878251080) (lf 121510330785989) (lf 121510330785989)) (node (lf 3482023) (lf 107762206408726) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 963886877550231636) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 7822284272944942678060) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 9150639022727563657306) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 114359947362336) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3219847) (lf 15570698288) (lf 1630343)) (node (lf 1333091880732491784) (lf 7527172385566955733016) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 50033081294923) (lf 8855473083357955145782) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355992207350703931434) (lf 6493974564656153624584) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 10805715085) (lf 100064618266664) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9150485866255372320796) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 9150503900445091135552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 6494019602851450667020) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 12416458905) (lf 12416458905)) (node (lf 136902151184567) (lf 1008916274136809512) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060220711062) (lf 8634040108973627719756) (lf 122060220711062) (lf 122060220711062)) (node (lf 3260687) (lf 6272640667264605274138) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 1008926169741606919) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 8043699245025388494892) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 909809595953266710) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 12349374500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 702645114081869848) (lf 108864402407486) (lf 614411)) (node (lf 129205167022243) (lf 8265096191712208519192) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058123378647646346) (lf 8633977048683239768122) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177933) (lf 7010528434717234380808) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 123154362794024) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 8634112140179386712092) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724066449) (lf 9150566950839874437184) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147479) (lf 1044949472155140108) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194820755) (lf 1008911878707740736) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 1117009263874179112) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 8634040113371674230868) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 15570518042) (lf 3178785) (lf 3178785))) (node (node (lf 8265006124671624773776) (lf 1080990363735162982) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758963909) (lf 9150566939844758159404) (lf 13758963909) (lf 13758963909)) (node (lf 15906660517) (lf 10738425888) (lf 15906660517) (lf 15906660517)) (node (lf 3359067) (lf 7453277330577507614758) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e402d81552329477e2f9802c8f4f20ec3d351dd894e43aa3b9c6830e491d7e06f8081013e027486481fa885f1a1c158417380f605ca1cac75f072909b602f842e82e705cc3b9826ca3b719ec15951bd8d2a1cba3b9d1bd0ee501b601e806ca3b3020c0e191d2a3af107c2ae50d3810a434a8eac059007e01c239dc487019e1cea8e9c0ef23a3133c0624d5b8a96356a39cc739012101b60ab806ca34b1f5c3a3473380a201fc39991a48fcf20fc3e987d1077d1f663ec885f0fcd473e04282cb018911f6043847c86030c0406251a181d607ea053c0a7234204b2240c0870901473602e82cd018900261998008a333466424051a5896e01441eb84370825466600f80c4a31b463405347638ec6029a8c9c051028e04b23acc759014d46268c482428ebf1d7c053484390ca210c37747c38d9e0c323d6c05104ae00c4032478f8e961eb23b5c359069d0026028876b10121e3c12080090006464a3b5c0510e9e1dac8d2475f8ebe20b43e14735801a029c8cc8734a3971b1487851c981ea46a28e3c6c506191ce639c80a68eb71d6c05351c585a21b428e1d1bb077d09a61b88268a38314842ce8568a2ff01748bf51bf85c20efa3dcc8650f7146f6416879c8fc30cac15a479f86ae0d3a3abc79f10121d5a153c08101c20a9c3f051bb90a61f2a8dcc2cd04951c3638691b78e42214443288628f2b20ec3ca51b586c6291a387c6f90a3e1c3a3a0c7410fe945fe166917ea36714642e2480190ca20023e3c2ed076d1ede3db886f0f8d214e42a88528ec31d8405347ef90ca1fba8d8c3b70e8b1d143db51af83de0f3a8d6c3d12307037c8c151ab89a203128d4c05b038a0d0c09d479984d6029c8cc87988f1b21343c6474b909a1d2a8d3c86f0f6d1f7601e87dca1ab1bbc39090d510811f86022809c8f1701f402a8209234e09ac3c587df90be1e623c4c1ef07a11cee0d3818f014e023c39cc75910ba1d42399c7e1014e1cec3b140058f121e3c39987390e8e1f7c002475d8eba029a002c00500d11f6e42687daa34f082412151a580ca000409550ff807e43fa3a9c08d05e61d4c42f87aaa34746840534767909a1d9a8d0c767109a1d72002c0050825460e040819f23051d9642e8764a30b014c01880d1028e019405391850e8d467e4168772a33b0d041965191a3221e228cdc05900d91f5e42e87d6a333217c3ad477f8efe07628c6d18d0ec1061e0418186a32f02b4182519581ea04ea8c9c12b00ca1d948c8c85d0e8d461e0429186a31f063c459510f810e443a8c6c24123171ce43c7482590ca20928c4c78f014e1ce43b0518785aa0a128c2c85d0eb1460e021809ca303017416c917f8416092a039c05900e545f602e82d90416093241cc6b50e7f1cfc41c444b8082112a0c5c08303151ed634d872a87fb0ff42c985468e871d0c3da517b842a085c37b5179824a08f479051778c921c4a387c53b0fea1c3c3a0c74110b145d60e985c48f8f1f1c1dc5173826a0d428b8c6fd0e1545be0b68190a297452c3db473d90a61cf43e583b68a9f1c0c206854ea2bf1c842e3915f10c545b61ad8716a2d70d7c38b5169902a1d043e783b8a227444c01647458e8a1f1a8b3c6fb0a3a20443f8853aa2cb0ee419c91638f8e1ebe43787aea2c31fbc8afc865101d45762c48724a2b7049419c5159847a0cda422c8450ddd455e28286d4a2ab1de43f8c8550fe1454e07683d08edf1d043b7515180c6392a8a7c807102e1efa8a6c7ed0fff21bc3ff514b90de213a8a4c6450e25451e0758304a28b194438951438e7a1ecc19c51418fda1fe643787f8a27f0e141c38321050544f618182fb018944ee2cb809503da069289cc21b05ae0a0a89bc707024a154289ac2d5050144ce1698282a26319e42c4846f095544be385912d8b86146642988551021143e28780b10a3144ae30591298e46151a893c6fb0a3a14e2892c01300521022107c20f041a0e22891c38507124486042820d05aa0a0a88fc39d070943b61f090eca23b021c26983e10901446e05880c103f51f7602c80e502ba01ba3b4c7dd105a1da288cc6230ded445e18a832ca22b02dc05e802ca227083c10886f6a223017c2698426a21f1354240510d81f614d2885c58f09614426378855aa20f0f741ef83290ded058e072805902c601b2882c155220703d408d51018b1e12d2101c0ab017207fa0fec203015a07f287fc059089e01c287ec6870e4943ee2e890f9899e145a87bc30d017e07fa87ac05901ce01c2879c059089a01c2878c0eb078e0c32877c107044e00b2876c08709a611e2875c5d30e4943a62e68724a1cf06f40fd85cf0e49438e04383db21c54396266805f087e0f64214444b80b203a42258070a1c712442658478a1c314b429786f521ba0cb286fc721076e218c43287c8a1bb08cc115802ca1b71a1c86cc5970e49435e38e84650ace1c843ff90d590de2182869c2d7050943461098280a19f1c74232865ca19b0a5c865c7210f4e20ec43450c98d0e431e2c78724a18b1c74232856ca18713d428480c4a1831be437f870ea17f0d8438b50bd820a061285dc6f10c7218d416d824a8e231be438850b98df21c0438750b78a4e14a401650b585ce1aea859c71f06220e3c1ba50b184260b4c12950af8e3a16742908566a15b0b9c14b50ab847a0972385c6f90e1542a627384eb1ae1) (ReplayFast.packedGroup 6 0x10a297ac0ed04014bce33e86d6a5e3212c39f86baa5df038c05052ed87b61022975c6f30c214ba63fa8866a5cf0d9c38b52e586c61c5a971c64d0c154b8643088230cb94b7e09a8560a5bb141c2ee52db909620a432f52d98de21834305804d07ba102296bc4050c214b5609a834ea5a709dc1c452d18fe21eea967c5e70cd54b360f783cca5971624237857aa593162c96252c7826a156a962c17d0af94b0e28c870aa58317ac01652bf8fea216438552bd90064aee3f8853aa573214438552b7901e20443f792b590a614ec370870aa56717ac2f4802ca563208c43052af8a4a15ea956c6890e514aae2c28724a553163c8c9430185f20c02953c1cb0bad4a9635080c4a5471bfc950c70b253f46ec1dc41df83da077c062529d85ba1ab294dc6770e494a66356929785ba1cb294ac4d10ba94a4e1c683b8a5230bfc1e74775a34e1dd2947c2770cd94a3639086dd0e154a2e18a8382a5130bfc36a5287841a0a0a942c315073a1cb4395838305ae1374356528385be072c1e7528186f21eec429870aa4ff135c356527d8a3e15b293dc07f09861d6293cc08101be031293bc5890b01210630d8821108149d6023809ea20311f424083db2201469620991a500a147460de80ed23a149ce2f6866aa4e3033424480370e7149be829926d886a4142935c2cf07821f0a934c03b013d499e16886c709a21ab2932c0830b56168c062801b0309498e0df80fd0305498634384b2a4bf15d485e525d81ce43ce02090f2a4b7056409d52598a5616142d0857aa4af03dc0db81970305481e33b9206a4ab0c240618512a4a717d48ef52518c5a1bda927c6c7061949362ca8724a497169c2ea433f867e49261f283e30ded491e2c784aaa48b0f7c2045243899a10a2920c81f1006159a91fc69f0e5148f602f80c4a4770c4c19647c381de1f0a91cc441085148de2e88200a46b169c3965233838e04ea918c6790ce148be8b183b6a45b19e486c522b8d4a1ca2914c0e723ed489e2f3860aa44b19d4911c6950cdd47de01e91f6a4430b4436283088d9b1b34392521f81d6144428986cd21d548760e483aea437164c39252198cfe1c9290bc39b0189474e16781c923a5485633f90d8a427046c07c832ca42317b4338520f8a460ff2906c6970189482e07a8142a3c7071402d91e2a4130d2437b52078bce19c2902c7ff101a170a901c4cd084d21368ff884ca4031334288484d81be21328ffc6c90e491d7e0dd875e855b0ab439251fd81c6068c252809ea3f70ddc8fcd1a710c11dfe3ac877e8ddf1f0437751f782c2466a8fac3d904d947ce18a8388a3e30ebc16e872890d70d0c43551ef87aa104a8f6c1c523d703d409d51e98fa21c828f3c5070dad477627e86d6a32719e439251898d0643628c2c7fd108d43de07184a3014143be07681fa90df1c84436c7d107710f7e1ef83dd0ded1d7e0af875e90d746a40a080ff071221a61d782dd10cb169c394415d81ca057401e919a90c7219c40a85c290bf0af412a8753819a00d4149875290bb03b428847eb8fd6219a42ac3ef0a71213628b91dd0a251d7e021819f0ebd1d4e03c87528e7301e439c484580aa4622399c4bf0e65001602b8004907706a48c24831822243ba134c07d04d120be07590f68f1706a48c9406985821e2a028c05100d10196028806480cf0144033465d8e36197232fc71b0cbd196e38d865a8cb31c6c32c456b8e3a15aa2b3c71d0acd090602a8240812301e4048426b80fa09aa0b8c07b02e1104e02b8412811b01e4046441580ae1052122c0550489090e02a8242825b014c096412f80a604ba095c0530255023e03c808e905b13a4246453d8df614f229dc6fb0a75119e03f846686eb1c7c1ba456d8e3a15b22b4c71d0ad10de638f837886ef1c7c1bb45398df614e2036c05b00d9207e42a8844902f215440f47fb90aa1fea3d9c8550f651db642a876c8fa7219443147a590ca1e923bbc8650eed0036426800c8f0b21343c2475990ba1d623e8c7d30fa11f063e987c08f531f4c3d447978fa61e5a3bec7d30ef91dc63e98770902b205c40a4807902e201a3fec8170ff91fd640b87f48fd7205c3f5477b902e1dea414c83b1051208641d88208fd320ec3f447e590761f9239bc86f0e6d208e4378822903721bc40d47c58f8a20c2405c7c510152026404882e8f0f20243c34781905a1e023c1c85f0f051c86436872090cf21ac390486390c61c82430c8610e41212e43487209093219c39046ef90961bba423c8490ddd210642386ee8e6f2104377400d8e6e00328f2c0dd0076466a8dcc05d2371470638e91c0a273021489c5133810a44ca89ac085226943ee07690fa88f3021c23c40a581020292050c0810141092e02e824a88f7021c23d447f810e11fa129c05d04a5093e02e824e849b0174126425180ba0942144c08505110a060428280850702141414285810a0a12868c08521a10a1e04282868853017c214413b80b604ea0a0c05b0281050e02d814280df0164037407580b201d204fc081013d0276040809c81470204051413f80b604fa09ec05b027901c602c8070a17b020c85e4185810606120c1c0830305062604181888857017c215442d80be10b2213c05f084d47260ac91c8a2230f8488850f5807e43d287fc0e921fd42c602e90b0a3c70b748d551e180b606e40ad813aa32b)) (q (ReplayFast.packedGroup 6 0x231405a802304960d8c48680a9010200440428083115a466c4a08ec11eba3c147ad8e4f051e0f041e181471ea5250604380850106481c50582631ca6095c7af48cb918a255405a80a9010e0044042802301060cac125890d06c6481c8cd8a0b119624b61318f5e918b24944628363124a255405a80a9010200440428023010622b419582af078e466c125890d11963d3c72881471e0d232e1998e4304ae3c12462c0a901020044042808306c622b44628685056523161e083c71e12466c7ab81471ca91b660598021027625041b180b326da4dac462892d0042050c9c3871f0e2e23644aa89ef062205b41bb87c111961b6439048cba6da24b49b588c5016600840a1871711b225541889387119627ba764c02f00c926162cd8568928324b4462936b26da0084059813b028602d41d781591281259632587128c43188437b49418e2e2364041938713de05b47b8492d918a4db401080b3027624b49738955071e263a496d36d016600840a1813b118a26144b2936b1d9205b41c68087010a4b944aa8311246a1cac49689411ef224946f382632717481c50552b190961cfc3594de78e3e021404183791bce47e27bcca0f13f202dc05480870106450c50587250d0e26f428a846509d23de28a1c67b0e4925063448955062202d4040808500461ed434a82531406282c2f089411ed224947bfc68105653da613183790cb63d4641487bc9283021404186c105fe3d42496c0b30042231409d92e526da25541c6898512ca4dac764816d016a021401180830e4624b49cc89410f6a094c5018f51921a3d4411e8f5e928302cc010813b071a4e644a048399072212a7a8c0b50152249418482632446282a764c8b711b20e3c97288ba930b00840599387028525964f7893d071e1c5c1b4897c918b4dac9b68021016604ec0a19143071a4e4c7bf88c5130a05b49c3938512c92616059802102860e3405a80a9010202140419235130a0c2c0ff8f6d1ed23b247ac828f0766245a4c2c0b300420e3409d8941816a02a4184892c918b02cc0109143071a04ec9c288c4925b0f2c0ad83ce918b3dfc9b680b30042050c9b588c522864e4c1c687230df21c7c0549387246a1cac3da922312ca07fc4a0868902da24b41c78987130a4ac448b492d810a020c488892d129a07541318f509eff02044628723010a0acc9ca938b016600840a1936d26d6450c9c9838d270e1cac4b286c502da020c7bf539b81020acc054830ca72b23148a1838d0e46021404082b3016a02a49ca53998e4602140409397845e0ad29cac30d004202cc9c2813aa7274e4445b532fa65e1c2a9c8c701271f1be49c6c71f0e194bfe32192fea5631784131925ba562196a8a1d36b26da047492d9143116d4e2e3918081010a0bfc159538990961cfc35b5387810e020c7775223810e0214911538582b246541e653838e3e4d629c0c3b70f964dfe4298710919704744655373871a1cb29b0c7b90f61450e188870106721c2c3a1885a919705b41bb91430f752316059802102864dd49b5936d027605648ca9373071a232c08986f90e3e23149b28936918b0c449b088c526fb147c29d937b8fea216485c53618df21c7c8fdc16d23f5232e9b088caa6f3169c2eb53778a2e12c24b2d195004202cc09d815926d6050c49e88cb12ca25f29b9c021016604ec0ac937326d94dd60438083130314ac2c0494193020e3c4a05373810a020c7ba902d06e2418a9b8c38f10dd4dbe3a0853aa6db496c45c936b804202cc087813aa4b7496c8ca9360a6d302d40548308a6cf1cfc42553658a3e4aee95d8848a6c74ba429c53618102020c7ba8ef7031e3eba9afc6950da9496e01080b324b53bbe29585b10b052596040935f1dde0e3c4b24eef9dde063c7d44965a46a25940ea8faea6bf020c7aa8f7103aa0e3c91a8964a6bb0b4c109824c8a7f03ac9ad820b23720b3418283090cfa18fc2f2860b078a0c4c39286f7069e14fc0d09104a6b70b343ec535984c621848d383748433086410d86f6a6af1bdc10d83888fb3082c12644678fb2119a9aac3dd0a46190c204535381de145291cc3d924714d4607583c706094d3e075934d837603129a5c0eb037a03129a4d06b087241d29a3c4db08594d16165829f26870834140534180524c7485b811aa67f429c80e861721314cc602d9330a67b14ac962533ba64a03140418388a47b48f41b553398df24cde8db90b8a66b0b9c86f532f8d6a4cb639f8856a47b4cb418a932f265a06ec10081f90b221c5c1c4808302f2478491e53338ce619e423c523d874e169c39485d50abe134491e532f837608040fc8591010a169c39485d523c64cbc998c05f0abd4cbe0dd8201264a169c2af833d89b61ca219ac3350dc60cf2996c1bb075e21a40578200a6570b3c18253298df6437a993c81510cd4c9604282d501894c8e16c824aa643169c2ad40a780a6029a98fc04d00594c762f786f6a6371844341868501494c6626c842ca5ef134c97b51a38352468c097531786fe44d298ac2cd06114c4e95b85c2861f0aac07080a0860f0c3c0578306a6230684392530f872e0c6c1c1530d87a2474c2ee530b8a3a14ea984c5910bad4c1e2c68724a60b16342a353038a5615f2980c0f70305064e8aa8192a5ff0ffc30552fd8de2182a1fec52507f94bee2928546a5f319d439252f787c2) (q (ReplayFast.packedGroup 6 0x31489d8ca3063636b42b189d913ae0e0c1c2826102ce44046b090c5219e4ad64148804a203031428192b50506025c3439100a56b009c1238355069a056409e513b9b5a435c6b0910b0d0e2fd45768f68a217140c6d6856315da3da45fa8097220344048854aed82ce05b489d8aeca44704f41aa521190ca1a2462f8c550d464964631845d0cb11af639586bd0e2547de34d8728a283148c37b5041807a01ca7fcc5910bb13f261cf872c9f171c8c7c1c1a500860282767c46f09653b1e2f29140809b1834305804d25d920b6045884b0fd2123a3f5c7eb1059384e34585e10cb137a6343809b0565379e1fb84030059377602380a49253021c0429210922724cc0b948e5810e021490347bd847a402a0b9c7bd1f0625bc03b89290e021b64472838d0e161c0437c80850106214442787af0fa61c74374871b1c2637746f48337058208240d780f302e523963de8de712d601dc49489130db202d4054802311c93aee200845691cb2394172824b0612393e7948ffd066641026f3c7bd1f0625bc37c8929217221443e98a038e363d6c4b3493d83ea0f323dec0770e2e1ef44658f8b1cfe01dc49288d91406163c6f3893d13dd379e49288cb11b20c440b692a91d9e282a501c081010626f404588091c9e27ba3dece7f1f0601dc7c583110f7a379c72889ef124a280c4de80810106022c727c16d1d8d379e2c98de72326282a6f3c92504c639444f78de702da280e08b88d88f7b39fc7c189251f160c4438f8077139e1bec3de8e4f1d76212c4148fc91416098c9c1838d2056280c39586890cb6177c3418a0f13f202dc0548ff925fe145a8a0c6430c153fe60438081010a12bc7fc83ff09d626c2815c7050bc243527e4c087010a19e433885df0bda43543828a029d7739fc7c187bd1f16273c7278925010e02149038a0b0a76098c18887f30fda20a48d38ebb11c20dd275dc68904c640ac32d4e4f810e020c28d851f24ee27ba3dece7f1f0601dc05b80a91f92393c28a864d1cfe3e0c4928f8b1c9e02dc05485151eb6282c13189bd139e1bec188871f23ee1ef475d82df21993aee33e86d28f7b098c38f80770d121b1c8a0829b011623641e5838d0e4e0dd475d87bd13de20a486751f780ee19f410f8ffb8c1a1bcc1964e4f80ee39fc7c189251f9227e404380851ff6283c903864d1c9e282a8a0c6fb219540ae2f0869b14053fee4de8087010a13a49c58ff984c640aa7e4c9bd139e27e405b80a9004a00447e489b09e7b1ab43944ebb810e020c2c5857e9d6f3cf475d84851d6d3cf624384891e793fd61eb87349fe31b0c28b486389d2218a7f7c3ef26c53f4699385c49f93144420484e507de41a27c5ce7f12aa3e0e03b87169c73163c71c4f6b8a464c827afc1f507a13d76344872e9eb719d491148478fea211a78dc26320593c2633e87249d83165c2584e7f8e3e397637c87d310a21c42729c5ed0d4619ca727c2632061391e9c189118d1223861c6872a918b4dbc38547e18fde14ea03bc365118a01dc47087e12722244271cc67f1d8125862cd92b70b89251641a86b5126f1a2439549338102021434293968fc3020404286850fc123f6040808505fe3dfa470c365118a24a403b89131c9e1c047848e5112c222de38e8ec280ef0d944628077116e24a2465c0810106450245bc6f9010e021485c88510fa61c6c90389669013161449e473b8d22058e404876080ef0d9446286d901020214041893711c2251403b88b11e1239442c988fd11e205b40458ec480ef0cac03b80b50046092c14580a9002202140418f5b1f921cec7e882591cce3f5c0b180710c9a24ca39dc083010a3d6c05a802304960f049a88f5c80ef02d4011824b051602a4043808100ee02141108e39119622dc78d8e711fe63b54029825b1ff23fbc91083c126a20c243678ffb1fe23e2c7fa84c305921cea45bc0b50102021412b8f831c8e38f41e093511cfe3974199818f116d232e0548011119538e614580b501520204008808501063b147af829304ae3d947b58e5306121934038494591c20d9446282630e46021c0428e390cde1a8c9c787010dfa251271cc71f1c71456e2c281fa9f07095c12a8e7c926702147e8893311620b9446a4f5d9eba24cc45b4ecf84c6379a760c0870102140425848e186ca231449b88e10e4938e699c894c927b021c04185a30afd24ce04080851d9e063c7c148e19e12394405491f700460cac05a824b0102020c9c888b711c224f40b686831266022c71c8ec09d871be43864e399d86095c71c51418b2207bc0d24fd38b361cb249bc71f022e24dc7bcc6f910ce21243fa92b4926f1be499b89369ee3119432c4f5d9fa63c541998fc89eaf11942b34f538b3a3d22728c0870106161c7284f05871a48d2721c70722b5231636c896f118a390c46c816d13de3c142c38f089e0b25bc36c88c51c8623640b689ef12aa021c04193750afe16044ee859b0a3614944e78f051e9f1c1c0928551228214ea784c02100220d8c08d4e438656390c2ca858b139e27bc72ac6fb1caa3c1e28f853a9e0b0d8c4564e558e3e4ba2721c9551c86249438f8081010606940f38117139e1bec72a937526ca27ba72ac8ad010202144ee81251d7a3c641488f269ca314942c04e4f8656390e040808501060abc15a83c712831c8c0d248cb86c6466a462c32b1196) (ReplayFast.packedGroup 6 0x95c12c8fdb15da0c328c2c35b13d527f617683be86c31904325918506c213ac4a7823d13f9471e4bc82ed13ad2bb68a4914515d94616320864f15d936b64fe82ed1305049e38b8367024d172612a82571d0d08fe02f80591d56185c74d4127987e049c38b85c900ba0d6c6d6823f2032407402e888101761f0c800825b22cb0cac7e6423f910202ec0558c5f04b24524186905f047e41626d6c88900be017402d80591c963a8473b833318be3a4c11f87270c75172605c8c3f0156080438b805b00b20d6c7f885c91c963a847318e8b1b5a0ccc1958e9322760954743926b1d51172605c80ab04023fc42e48e8b04ae0cac89d45c99fe2017c02d8f11065644ec12b88ff160217242ae89d5101e146c3f088f2a277016c02c90a19e3239b40a38f869fe3017402d80591cee3d2679081471f2130fe1b2871693ab017c02d84118a461572207c9c9047a24d21b0c93f047a27c211fc0bd015645243248516824f1c5c1b2805b1e92428475180b90156049c1008fc3028e017480d80bb22762202093c05f212e017480d805b1e9242844ea8ea30e2e02ec0278361227621cc46f8129024e3fc43948713187e1924224905d1206423415e80d3047e104420780330e693fc602f909713aa3fc48a488eb081a240a89dc259214a1f0c82e510b927e27c411e88fe98bf220462f8888a203164c8c94ea380b23a9a4eac05d2036016c02f855f11ee1c5c39689d51d461c4c39480bb015609648e3905c9d47016c02f855f078223dc744c25920b92756389872d0e52016c02f855f0e2e016475189d90d8649ac32489d71d1223dc4ea82ed047a25e41af89389fe302f4055851721413fbe05e80ab0a2245747ecc0bd0156145c33f85109ed736b411e8e8b91fe075c4734dcd84aa3a2a6d6c93f03ae24aa6d1c9a11122075c4b84d7580be017434d863a98bf08f44504c4f893e1c9261fc0bb0156493a3adc75b1cc9308e1ce83ce9833162c3924bf580ba016c1d2831b06a92c0644088f7024a237a579c25904ae3f62576c92f047a268a502c685045e27fe975832c93d7017402d831306a127a602f805d13cf179431c49e58e0646142a749d9817a02ac7f849b980ba016c1cf8352800b0014121496b835e06c48b24969a2c60ee24a8c6f10dea0872422c28906360e123efc03b01ba01ba3d0d11508511e4626d84288ec317b4339475b9f4a09647c9468f893615d61ed84788ac715d40c54463a2f6092a230c053036a1d821f8c3c307050bbe1f486f685d3055409e42e381ba01c20b1c0570c2e01a603f86550412058c422824300d21e4417487c50d1d058e0b1826b0f421f7c3e2875b05de1a3a0b1c2e505c6058c347426783ae099694f8710801b1bf438086e10df2158c91a88650b4e0e3416e800d04ca099c1a483f1197225ac4b48c1918e2326435483ad018a05ac640846308c23232231c6e10dba3fba1f8c5630df21c0437e923510ca00342d3826504ce0d241d28c4705ba25441d4894f18be1aa40628c23071a1b841f88c3f08c3140c2ec81cb077214ec3f887ca87e3219457686890dba1b7c880886110464842133c6890b1e161413383a515da30fc8808c5484cf1a2465c8c8d195a1a8c8808cbc84cb3f241ce8c1882d7175499890c2801b0db42b1923510ca0b742d386fd0e0227640068aed075a09944ff89fd1b9a1a94133816b1601099e2b192350dfa09944ec8db9071a1b8c36e86f923f509962b192350e021bf4432800d15da0eb44ec836d071a1b8c36e86f90d4636f413291fb1609099691a886505ba1aa43518a05140e169c0b5c59103be313c2ec400d93b20db42b1923510ca0b7434485a70dfa1c0437c800d18be25444a78c550d52440461f858f02d606ec2eb416b8b1e0ebc062816983ee140c2ec400d93b2158c91a886505ba1a241c686fd0dc61b8436e86df0df20eb44dc858d0b1e16446d189e715e62fd43548d7513ca27ac4f48d69018a031c390886110ce1f0441187f506ea0ddc32c826704ca05a40b5846308c21d7400683f10a7135d62c7859115e61b8c36e91fa97eb36e48808d749373158c43285a7252a158c91a86e30df21b741c6935913b221943448bf5124227ac88090fd13712fd62b192350b4e219416e89d9075a2fd42ea8563246a219416e86f90d12279c06285a71b5303b42eb49e7936e44044f34c4f818a077c0718c4e9b47362c8808d56989f069407b818a95e72bcc8808ae097eb17542819331018927661b6856310ca169c2c293750a5627649814aed98be1a8c63149d9a4b2135c91a886505ba169c9bc855b2662077c93143498b4e219491a93791ed617548ca83490a4615642a3925121c9158e37e86ff0e02313c6d485631b46168c3968729071a0e9434486a3194636b42c286f90dc61b7436f872110c21f0441183770cb2059c22e857e8ac71bf437f8da90e02313c37186e10dba1be42b1838d07560eb41d28ca317ea166c2d5872713b217b439088610f821ffc1ba856704c2117433949d993b2275c0628aed19452fd64ec89d70e521a2435486a317ea03126b0c1df1ff12fd66d686e30dba1b7c9ac8bf522023584343910aa2031b7436f8465109620a432c4aed9b5a435c6b08aed06ee1efe3df88070ad1158e37f86df0dc21b8c38086fd1b5227644eb8c4f0df21cb4395859b0b5a16ac34486ab0d46)))) (q (q (ReplayFast.packedGroup 6 0x17c84c8431212610e43c69082800f017c84c803900b6017c7a0823f13b217447dc814701a20174809906d000e076c3d687aa83b7016c02f8f410ba23ee40d4814701a2017480980bd017602e4055804f003e1d1c3a6878103b2076c0c683b10f86414c15e83b320fe1c9c2d1926521363ddc93d818f21223bec24b8478a12f1c94751c0bd0156128433e85129ce343f4184454d805e1532627c2e71109276602f90968f570cac7f24039847e017c02c80391d3601642188ea11d5210cc74a878d88161e0e30187248817007c00785450b1e102201cc0591d1e08fc751803908151ce63c187aa881702ac21880bd0a26173402c91ff1d51090e3408724807308fc7518c4f0071032e15e820505261ce4048840b0eaa1e3412140398656140424185d10b9a10c405d80ab00be016c02c804f003a3a6c7258e631cda3a540d480391d521c9424a86870cf2129c74f83090506390425f8e871ce2032c4ec87389ce3017402c82bd057639c2627c4a1047e43a475149d9851e0a4c733491d93ae25e4173891c91df1a8c39547e5803e003c24f854508111536147873889db02ec055830c892b02f405586c9092a144a11fd1fb000e049c4fb805f00ba08fc2768437229227644f888ef13aa274c37f870b10ae1cfc2fc863d0d121a6c35989f489db0164754823f23f6001c09389f700b6016472584ed13b227c44ea89d30a9a1c2c1f6805f00ba215c3f285f9087a18f434d89f509ce10144da49d9881a27544e944ed886202f4055805922c23a542c984330a223a8211fd1fb000e10c405e80ab00ba01642768e7713b23a542198ea11d5208fc28b49d9800e049c4fb89c507da1c4442887ef0a7908fe4ec863f047e27c2276c00723f610c400f800f086e4524204868309da313c85144ed817a02ac02e86072422145c80c84ed1fd1484602e9210a29310d421b8431017a02ac02e908f2112403c28b86cf229249b2927c0b90156017c0af81fb040206340cf83b110be3bea908c9b711fd47ee00391a300be016474d906d234b0cac2768fe4a347017c02e9012a293096447f44ed84ae23fa03cc18f00f1001e2df800709da4524276918d80b23a3a8a4c059065639b2003c4ed000e21ca73dc5e50c193736378855c8f17373473d408f8036003c86c811a800f02f4055843109da452428b86cf000e049c3c5805d00b239dc7438255011d461646b81d51319458605e80b900b2151c29185250b7a3a9a3c5c431017a02ac28885930f15452600380591d4144b632985e50c211d4605d80ab0d961a141844749817a02ac8ff851689db001c3a484ed000e10c409380bd015601743a8851720320cac7f4825712151d4e02e9019057a095c02d8f47017202ac0a281471f7e07ec100818d033e0ec43a98efc8ea31d442768007024e0174195890b136f26dc12b825b20321b3c80049b79f9a3fa412c86cf1fb523be21880bd0156428c6ba85168ea31d4444fc05f21311d4621a908f086202f405580070ea2428a3c5cfd90e491d462888fd9189d1d26896871089db001c21880bd0156017c8369075086a14447ec8c4f20d506ce4ea89da82573cd40a38fae811f242c98988f2800f017c0d9800720d901e603c802f011e1d543a8874b0ece1d6403282390255001e003914924a213ac27281b300be426421c90830e9202f405c85bd0b1213b23a4c05f00ba404c3038fe504ae23ba003d14909ca13ac0038145249e02e405581fb034213b639286830cfa26da271c46f0cd5001e8a484390366138c27284ed024e001c4558893113e1c4442887ef0e911d9644b811710f91d2629e921b112d0b1619982c52345001e2a4805f02be42648418fb900b6017c7a081a900ba404c00e86071fca095c01887ad040a1d1c3a487650f061e2c0978225000e03cc199828b10763ddc83f82c1262e40d28a4c1b32277016402f8e9a9f671a1c04d84b4836713ac09384330366283438888510fde3ecc29e89ca9f6713ac0d984e5136e10cc21b8059080a3a5243dc3c3040121ce02c8ea8836710dc02c8ea9086610dc02c81b31d291cee05c801b21b206120d9c6070c7e10dc27184ed09d6049c02c92511cda016402e8e7700b6392c0d98727047e21ec500873b0e2206a48d941b380ba016473b820500b6392c0278e930e5606cc19982c50d8a3a1c12a887323191cee02e80591cee013c755823f058e1cea7b5c5870e49002e8b0853c8007002c00191a49d1719f43054dad85fe0f4244fc89f2422139433f8892881f103c4794aed86ca1c52328c6850e49049e61f812686c3095c12c913b078e3f6a093c36125ce049c27080bb017202ac02f805b00b208048c28aed1102237c4758ff11d1611643288f111f860c3448383331f421ac47d987271f8d2bb68c280b925ce02ac1008dad06c21c5c3898f6b11223fc41958aec9ed702ec055805b0ca219241868f6b1fe2096479681471f413dae05580bb061a01744478c5f23f622a26d6c36125ce02ec05c80ab00ba016473b87170e260d941008e631b461944324830d1d0e0d6c62f8f6b1b5a3a2a1b0d2e7024e1c5c389836506b602e4055820100ba016492c8e771cc645241b08e8aa4b3017c02e8437249e404c8a4d2112292317a928c05f00b23a9c21b9096a49f017c02d84371e82051c7dc5211913e13ac45451fb85da4002576c0bb0156) (ReplayFast.packedGroup 6 0x1cce06a8732881713842054199836e06623acc67b0eb1024601a8090847f08fc84c4ecf8b123b3a0f4c1e926114776167934e9e9f14747a742c38cfe4772134c2c304d1462e2c5918a8fcb06dc3f247ad859a1eb22bbc1c30aed3ece2cb8fb2a3970b448e542e983720ba290fc0e7262948462c5933ca3fb19dc9674105838604123aac6250ea9280e38f8a0285c700ec17151fb8386497a8d2c04323f944e63329138a1a30b4c868518da292463405051a388fa11ec01583e7258a0a1a8c6c015002e0a0c061847a8007185c001518b82fa15fa8b0c72302fa456e2be86f50711452605780b1050600ac23d513b89ba0b5c062513389d2170a878c2df079d3fe60f78ff8a12f190438950918416092a846d0cb0531421618d834ca1030e743955073873e1caa818c2cd04a13fbe105824e9fc749249214fd98bce19dc3064f77a66619b277dc6bb265a1c42751c0d3000539c637a83509c8b0f0c91e4c4f862a0e12002c0e30145000e001800493b314ac2d8855893a716c498149c9a0e641f432a9030936703bc07585da881710dc20545638bca18d20edcea903b64262082c1050ac5227e06e926890f714942be487783864c02439c6f707be21362f8802c9077189c3c8480b842644ca3f2c19721791eb631482508f5703f48d4478d8cf217cc236866a833306648ad81848f0b03ac0fc8201060a0c343b9c59104851d6613b82b08eab1bc439ad17b059a09320d7c047013901ee03d80f3035e1cd23a9c07500e602c400b84268ea31454229474d8eaa1e1411247498d06431a3a3c51f0a711d063f7880f0b951cee99385ca8aef15dc0c2459f8a6a1bda2a6c5a70abd13061df84a78b96125e40a87ce892b016c79a446185ce0efa205d08508724252162c7250d960c22120c589096106b6351863c82574cb4359409185260242068c05b00b206b40da8e44807300e43b140cb84c642ca047c7410e2101e602f805b0de2158201cc80b0b3d002637a8560800f001c01c80090862017c02c8e8f20da1f9421a906a800f00e400480070b364cc421880bd0156017c02e801b001e01e42c2858f0b221634289811b06ce0d6404780cb23ee103c4e4840d2025032e003859b2662002403c85850b1e16342c88431003e003c204801b02360d9c1ac808f0656017402c851d0a761fd442c90c11376242c1f78e95201e095c7f1408f937e27444ed89391366147c85c83ef0e8214e203cc0090e4610c401c80bd015614447f7873b092612942cb8593093e120c27080070b364cc402d80590196023c0a2836706c601e4068854b1c9610d479f40d193a626fc46389db12f24adc0ea85ca80f3017c02e805b00b2013c74d8f4120263ee477d90911eee06d406884c101e601e201cc009000e166c02f82c50072032c095913b2346424c7dc85c1234904ae2cd80390196166c998805d00b6102c21b90191e8e0cac2a58fe904ae23da065c0b9015606840af81fa8073006c00785db0b2216340af811a8013001c2cd933100ba016c02c803900120b14065913b098a3a1c7508e4b1cee036c15e854b10ee0cac2308e6d2316081412a824106663a4c2ea80b90156102c0af887a81970b14065805f2346166c02d909320a63d0425d8259057a0cac7f285d5249e3ee42e088791075032e162859b2662017402d843720323d1c82c832b014e3fa42ea8752801300e40038431017a02ac02d804f025615342538009086a125424b8f2d1e7e3d2c06982591d460cac8ff90eb1e32144c78880310906128c0d680cb1d79125e0038009086200e40958435092a152c218859b2662425c24b926c892b017484b900e8013017c02e901300be016c7a08039025610c402f8009212e49ba004c007036a00e409584a7086202f405d80ab00be013c00e82bd0012051c7dc90eb1d46426484191ff109a125428992611df6424433c84c1050649c4147903480130af4095825901a6001c0da80390a9a129c2cd80090862017c83f85d70e4a057c1e1888f0e8e1b2484c4747817a02ac2898687189e22a2253c4310e92129a053c4c5009e06d42a588770003034c12c82bd0eb2029c3a3800100c9129e2cd933100ba016c44f905f203a129c7a5454d8256017c01c80070b364cc402e805b20da3cd4804904b094f152c24bc25911ed04ae21880bd015621cc8ff87730a2500e6003805900723a3c1628431017a02ac02f90790d9e145c83682c50b364cc4218805b00b210d479a906b0a963a8c875816502562262162c05f231a41b421b9074807300e4003423f886a423a01cc59b0862017c39280390bae3f6411f84ed0d9642640ed840a847f10c47ec83c1047e0b14205c59b2662016c02c8e631d42392c2e0854b13a50b16262859b2662017402d804f086e3efc80c8f47210203440a3854b10ee0b1211fc05f0ea242620edc437214500e639280bd017602e4055815f078e08042ea921f0d9a1a1c1854007886202ec11f8039000e10dc21a840b03b6125c83a85dd1e1243c224bc431086e10d42059097017a02ec055908f0d9e39c4289440b881642342e6908883b700e4003823f03b610d421880bd017602ac02e805b009e00743928ea3211a3cfc847900f24da17448ff849501a60af47da8513210e06a424186870cf2129c25f82831df2153481941db886a10dc85187832111001e11f8039000e)) (q (ReplayFast.packedGroup 6 0x530e23284e920a947a638e811727c6355c5f88ceb28be043c2328a83060e2df40eb82e1237e386c8f454b38c9e1c4a9f1c6fb0e3a4d929c4c52d082e0faa66bd32d0d752f7e9f186f696d70b9c9c44a7396d62f7c53994c119ad35be17382e516952a2e5fe8b8d1516530467e4c038df635bc6818b9318060b8443090df0ffe0e34a599484a40b48142b354b99c3652e470e54c183ae4fd69fa8720a97f135423e54bd8a3e4dbaa5dc52d0ded52e6265847ca96f13a4a5ac2e51df552ce0b38c4ea9630e3462754af862a0d9419691230c0a067439254ad85ce20e2a4fc64b293d52ae3ff8568907b205441e54a989d2139469354a78b364dca9d8c5210b3a44da5f1c71b10c2208c3e9883517c611942748e13216a4bc41768b1a97c7529c5e593b117c5529e17390b50d6a13ac3458d16a7631a2c9d854a585ce1ad2a51c3ed26c55286201860e9067206c4194be197c20b945b6549f980235b46e38b9105ca193c97884e71a7d527617382e5169944fe1ce913ea937135423d548387120e1416a9482a9330fbc89354978bca49f2971c67d25c5525634f84f70da1524e31a947f85b6092aa06c5e50c1d4ea638e942502ce219c40394870b364f2a93ec41f0c690e5e600851f284a5034a11816702ea05e4a3f826124fa15a41cb8dc70b36340417393a905321a2424386b6a79f19f49e754918b361ca2a47c67d0c25523628f83ef09ca119429c848d891a1fa43f9548b87de1d1aa44d42502ea05e41cb54878a3e15a2a35cd7128d636dc8628dc8a29b11948a654858a3e4312a41d2ed05064c3e00a802b08110e5e987880b063650347e49073072e51fc2dc855505ae51e435654818e3a1c6c6d9547f874a0c6c9e5872b0d3e44e42de85550ded51f63709362a8f751bc891860ca8f3179437b54538bd617a4a2952118b6248426c4c71d0e36362288ed11d0ab151de17292f0a8eb0b9414b5473811e14e2a38d1950ab551be37985eb281551b617083b6a8d736dc28f8d94a6ef020404380a9016e4ddaa34c51d26c522460038890a8cf428c7e285c12149519601385352869518e041802328155186232909ca8bf11f49fdc4d527f551762f0868b0cb5516e2e1880d0ad551662cd9392a8af13a483a5455810602141c35453864600b40bc940aa8a302c42de432386420c8c016544f8bd60872a26c201034944fe1c38085227d512e06180b106114ee688e847d27721582a24c39d0799511e86291c11ac5511638e871b1b7d510e38e871b18a54a3642d928ca77f4efc259544185960a0a89fc39d227e0e1ca1fc2d70e55503618d83a5281a0d52a1ec38322721bdaa1dc6f5074a0d3aa1cc405286f0f6c23d5435864217ac37b54338b3a4814857543189d2139469d47198c821c62a17c1eb079d50b653b84e915350e5e1cb831b06aa42141ae813ca85717ac2f287a0a853148c2a3542789b6109a9cfc683273d509618d83a50709508e18d83a507054ffe38e93fea8431f4c3e483bea83f1a2435a541d8dfa1c0462e541b8d061842984d3090e15506640194178ff644daa0ac7fb1005504e09d8560a82317c437b540f8086038404e415380c6054aa06c80b0705501e3789406a8170e241c282d50505502633f921aa80f091c31e54058cfa179431f860aa5db4bb414152898d024a2239ec73d0e15500e28f94018a3a36929f0d3e108f94bb62f592eca7ff147c9b153fd81be02728b0c72322c2468c9fdc4d70e514fe61d4872ca583184c3068407258147168e286d6a7ef075c39d53f58fa246fa9f9c0bf03f14d8e37d9362a58f14ac96353f18fee1dc40a953ef824a1fdc3b8814ca7db107c2ac53eb83a246fa9f4d3e108f50bbe1f382eea7c3030c05893e0a7cf03bc18253e586360e5c1c253e38a3614ea9f0c305262d4f7e865829aa7bb1844306864d08114f6e022809ea7b3075443753d785be0ac29eac0e3013d4f4e1c6872e8e831d0429e53d1871a0eda9e7c5e50c7e183298bc4cb262d4f36265847aa7970e9439652e9a5d214f2269c3e109a611ea9e4c451008211629e3c1b703760e1a9e2c00713414f0e8aa930a8217021c85b854707b6042c01653c18b3a3f429dfc481099612d29dec1d5142d4b0e96185c4a4af495c2eb53bb89d6172a8a7c007135d25c60038970934b001c4d24379a29e0de29dcc0c102754ede37f870ca76b0b2c14453b3892e0efa9b7d36f0e214ec627586b289ff13fc06253af8a5a00b28e1d1c30e154eb64118832a7570fa424053a9874a1cc29d3c4e10d654e962f2863ca7474ad42b653a18de215629cfc3ff1d8d4e761a79399837e03f40c2539787da18429cac0ed0a2d4e4e1ce872ca72313ac39d538b906a1aca938c5e124e14db6077830ca6d704948a8535983aa2c1a9a8d10d0ded4d3e0168323269314bc37b514d8a3e49f48a68538a67b1fdc3e883b6a66746ec3855327a6923a3a406c7ff10194c5e26b86d4a57f4afc29e5315a4160592989d1e90775146628c8710a61314642e552ff881a1862413d2bf2615197e40f88270cbd4bb61068610a5b7138436a486d90da1fda967c3ff0c214a7e94f90b8a58b13f432683ff08a949ee0db80c4a4e31c6c96d526d8f7242ca934c1d50e754996165830ca4bf001c45e4995800e265292cc1d5032149460ea8d0ca49f1c6c97041638576058a91ec1c324c9) (q (ReplayFast.packedGroup 6 0x1e9440a8299011206944c2c1cb0b89204e1838cd519d62efc60f8a5519c213a452981251e550e568c4808f02fa51bc18a8c4f227e1bdc28d8117072a0e3440989851b8e340460082e7267a14ea409d1891025270e2c5857f234646348a480c12899204e08b8315011e05f41ca898528de05f489f8315021e162c37b87250a36204c29d859b0fde203c2e185c51386075ca1649c39a1213a466d4985811e05f418a871b0df651bc4e248138b1605f48b0857e811f462404747a98e7e1f32346c0c10a21023e0478f09022e0c540ce83948cbb1474a3944a7881a42621cbc2e121550e5633e94830c9a51ea0d5c6892921023e08b8315094e023c0d5913f073a059c945880b287e0a0c015821b032e0f3c18480b10e561ab49c986f728ca166c2a9851b0c72190c1ca865d0ad10e565fc8d651b6a2e2469a84e7296906ae0479481094e1be408b81ab1b6636446b68ec30fa621843908701106a1ffc3d4839718b106ae0479481094e045c1b6839517da270c4e38d9319ca06ac5bc4395811e5204253836d10262fe44f189df1b6a33e45c481ab8df21f4c41a87c905ce3b0c8df92f10d6a437c38081ab097a03643468394900b14b486e408f894e0c5408b8985227e0e740b3928b04c250fc141821b032e0f3c16f872b0d124e4c37b859b0a36023c52b8569100a28fc39f86b51b39295e6c58beb16ee52dc6a84a3f9006201442988290e161b7c32d408f811e2f7a4c2c4a70df2045c4c28a5714e236245f78d55147e33a2538ca711ace33ec2748937171529c638e86f9062a0454a31933710ce4ea44a487f528a62f7a52bc6f9022e36f46ce871d266e4ea46314a3f85ce28ee27492f0938b219c3fa8bde930b1c6c72e84a6926f0bb477d4813a97a129a32ed37f1005129e08b84a70cba44fc1ce8a7102ce4a2c6e48db71ae251ac1308805105224dc867465d894e520408b88130cba364437d949f0e251976a4081170cba2e245fc8d851aca36d467c82e50df6437c390838d0f524a2c39582610d120a645b58487249d204ea408dcb180a365468286fb05ce1f4c43087c90ffe51ac0b393d1189d1976a408315022a518c08b945f060e197440989c517da354c672945314a6119437b8e1b21be146c1c68fd321ad204e08b865d0df6147c4098cd917c2218486f87ff071a313c39681671309204e23281170cba0c1c4098bc316320bb4a59850f17a6139c82a481388ca045c32e8307293a28ec409843109ce143c82a4a3b8a3e1bec3e990d70f92166c9b983b6902752cc665465d9806364a253c65d102636fc6b38bfb1b7a043c53884e915122e2c67d81d7094e46fa409c65d062a0454a3181171026043c89f839d14e24a2c6b589ed1b82202c27494531476065c1e782cb06120a0c058802b0e561ab432193930dee51942a9863894772a345c7850f00e62f8c69e48138e36197408b88131ad62ffc6c68dc119fe13a437d8bca9027045c08783071476204c5f58d5116ee29f45a38ce29027043c37d8a730df6045c0878a3b09d2204c52b8bcb147d204e08b810f147613a45458bc110262c5a545c117021e28ec2748307022a35bc6ea94b31696143c0398b69199128ee54586fb1b15197632e8a3b073a29c45cd8dd3181635e417284e90e564e4c344859b0d6e3a1641e85c294771c7408b8a3b1ba6367c6bc8d0b09d237540878a9c9bab1bec9fb4a3b8e3a045408b810f060e28ec6ea8bef1aaa2dec5408ce9168f294c27481d7298237bc5a38e1c9bab1c7437d8dd509d22f945b78cdb298229da6eac6fb0e3a37545208bcb14b137561838dd5178a2c74409c1d705da172c40988190e7e1f4435b89110779375637d871d27ee2d4417294b316a2143c0398ccf16d3018c7424a3b9b3a30246848a9b17321beca60465d862a0454a31811714765224087913f073a059c9458261101629c432e8b691ab229ec4dd8c410a3e514c6ea91e90dee1cac9c982d709ba154c35686430c7147a66b194470b3a50626eaca7b16e6143c0398d1d09d62f8e0318ea096d344fc0b3846509d25164a2d465d9af6119432e8da1256a521232ec9370cb929c6a578aec9477045c8f48a3b14e22efc5ee945f021e119451e83071626075c1768f9f29862d1e076820101821452538ca3b23d2045c5a3871d28be043c5388a55060e294c23284e91c362dac48890de968f28ec8f4871d022a045c5a38ced1ab20b9c23284e919da2dfc18394b929812d1ea2f83072966294c0a2850f00e6530c6878b6900c613ac6ea94c494a70b9c1728b4894772d1c5298a3b021e290a51dc10f14765234a598a3894a72d1c8f48a5317c6043c53d54c784c24a2a5f1cbe3021e29725f1c4e90df61c745e5c2e725e1294ea2f94b3060e043c37d850f212e2f2c5f18a5297975234a6182e714a12d1e8f48315022a518c5a38bcb17922f9c49181d709d2514c2e5880f0fde2f7a5e5cbcb16e61bec38e84e927ee2d525e5c6fb0e3a0c5408a946305ca53041838cdf131a11942749453286633dc37b852d08fe415a5a3c11528be2d1c5e58b11291a52cc5874bcba9660c1c0a2850f00e6531c5e58bbd00c613ac1768e84a98f5234a6182ed17752d1e183945f022a52cc0a286fb0e3a143c03994c5298e2d5c5a384eb27ed531e37d871d291a13a49fb8b44a98b1c7417294c32982330c03184eb1d09) (ReplayFast.packedGroup 6 0x54e61e5934b85a24d2aa9bc3a307420312a9ac5a30bb154ce2688728aa6307542e2552f856e0ad417b828880830104039552d8cda434431e552baa120c22a26c08301025132a94c081010e12ca11fc23f1d51549e09b8dccaa4b41dc2a5906ca95f52bc9a4413182620d42a91c38f076d037606e80a0aa4317a41fd860aaa3f184c30685e9081153de2f08d06809b19f42f3804d29ed54762658510845317ac114860ca4e3119493854f58bd653d2a8dcfeb1d52095c80e5519856a0adc17c8288aa2f082c8b95513834a0424a89531d86264c72a8ac6992a121b5214bc263052d4c0e2d09302aa27020c01655119c3e5302a7bd4db29ed53d633e94f4a9ff40b4825828f1ded3b9633e861100963b92a26c0a901665132a7cc08729fd3f560e483849dcb19f4a7c93dc9da33b448128eeb05223f6a768ced1051a0a4c7724ed19da20a3c7ea550f815202d41825447815602ec18252e18e3e098c970417b82f6511aa86c2cb0509542e29586f6aa07030ca81550985960b44336550785960a02a82c32b20f11a36056868c837f06fc09e5197817e465aa81c0b1060954060df80fd0275493e28886d49d4f07040c54e899d4e3a2480d4da59b4a493c6d75015a02a3a7c12c9056a9ff0f6c01654fd87b64c5c23c54fb88fe17a4a7cc3db0c2153de8fe867d0bce532ca7ac01500564f72a79c2ff056d53c617f82b1079e53be16a8288a9db0f9c23c54eb80b6071408093af028553a61a8834d038a04f2a73c6f10c215396a6c8805a6922012a71ce8f2096096480454e1826a45cc1a794df85b20932a6ec4d90851536e2f3867d23fa19c410694caa9b30c4c37b54d788d612aaa29c58b0a6605eca29949b0b01514e2c594530afa11ec0bd9114a80336d4a008d8ca9ab05dc2be54b58dae52d436954d382124372a68d4af0ded533ea6186f69f97208c32d4e8387b2530a735c67d050e532c8fe4af39d0639ac5798fcaa99b0d4408086f6a99719c434c8280a99318342f485eb298b042401654c3862e0c6401654af863a52ba87bc04721ed52e60608428a90b14aca294e83a90a3a0aa5ac4d10a2152be18f802ca957133c2884e4d9c9a152c74e549f800e23aaa4ec2db049901a6163806880030154000548983ae1cce27285ca836341d4838900920c641b4747907b1eea0b1c30b81b10e65521612d82551ce5520e1c7929ea09b3a4482682592015520611782b69d83026c760547b8dea0d32a37d06328d7412c1d98fae9d073ff45798e82a8cb012c204831307bd327628e8c9ca8c703e407d86f6a8b73ca41998ffca8b3165c93054538b1615ea07fc0ff0ab94b2627292c89c3b387497854478a6615f290bc2d10619456e2f3867b04ee19b490b817d0b16456c3938386a42f462490b542d89d650c468952c987de422290bc5e70cf609dc336867109ae11e41ed822f0c210e661cc9216a3174b248c594198a6211ea919c55d24661562663ccc7183a049452853c988b24f248cd5415984229640928cf29233001c48c53b982fa16029d4c4a10bb93fb66328daf024a2a727f3cfd51fce19547f653738baa17742d581dea67b0f64215533789f2143499d52ff873a0e0a95ac50708b1493e2328d62970314745c051e9824a3cd28d1c41f08ad46661c6929e97f32fe4196518d8e364ce2677c51f0a3a33ba8b0c5a723ed07a62d381e9246945262d192c8a1331a2c97f4e45873a48d20f6c1ef0b2217720f4c5910e2e07a42eb81ed1c89421ea558860a0ab023c795c5910e49376e1b283cc82eb0ea40ba83849b7b0e9c350c6a10e5536d628f85211b0536ce1d3943f0705366628184f10189364e95a90c49b170fb422b4d858df24eda6c0d4bf277135f689e83d08ad7196495a856a9adf1bdc426c5ef1099359ea08802c9acb05f41c24d558f4a1f226a9c52d2639354634d91f70da6474c3684cfb8e2221643b7814c99f31b9c9b74ce58e363de266ac5b90e51332e37f8826983f1fe44274c038e1621443f7853b0dce3de25fcc10f06d529ce2908a730ad12fae3968be994fe16f25f1c4d90e512f86043919897970bb47964bc389d21cea5d1c2ed0d692e269ab940a96ef1c7438d8bfa8fcf1f9c35d4151824a018c0a885cb0ee220625b5c2e7216a1ea63d483b6928b0b9c99a87d3071a25125b4c5530c792d1e1768c0895171784382868b150708f430d4a7f8e5629f626e872c94e750542a8441b8b72106c2af44ff89ae0bbc24044ef89de13fa538d2b50cb1295e015853494ab106c3564a3f874e1cac16b928a947b16742e249e38a421674a0c91c093bf492413649c7847a40024e2c71d13871bec95d481387da4b8a1cac3ef2112421c2438ef8866b00aca32414985b6118a047c3951026045c18a808f02fa043c53f838904c2313c1c68bed0b16509489f89d31e12310c6728d7d1b26049417383b70f921f2c3d2876d0f660a6414b8335011206940e58b7904ae0522409c315011e05f4891810f222e509489f836b072a045c047858b1e1205f44e9913f284a0c54891810f189e445c8e4838905aa202c130940b003a0e3408a9463060e46244e1859b212e277c40989c7138a1c6c6ce49dfa5de47440d249c7860e204c4e28bf1150636646238d8116fa049411e8ddb298127164e28bdd147a2e8c5f48b1309d204941768f2a938b294c1db87c90f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x31342538c21057220dc41f87fb0fa213c427c859b0b46314c290854f18ba1aac3958b2d071a1f1a27cd2970e5113c60918c3d0a02318c4a4894d1b3216b42538c210e5a0e3415c883f0fa213840b783b916d607445d28ab90d0e3caa15cc4f9094e308415c816f024630f42808c630a0613c42c784e10d7a25344a487170e26175c93585a30b5a42d462980c5264a2e941d38de9182e061c55c81d102da3d6227cc4a71842048c61e84fb186604ac626850118c6140c27884e10d7a25344a4872b0e5a1a242d680c50d56317421686b9081a3ee41d9907e894f05bc0918c3d09f630cc0958c4d0a0613c40a2894d129254dc395872d0b5a03143558c5d085a2cb403a840d00c63a6a15cc123187a04ac626850118c6140c278858f09c21af44a6894918ca430442b873f0d760b7c15c9537079d0ae66328c4d2182215c39f9107184104ae0918c3d0b1e1af49bc412389c205bc0a2894d252a048c91a85a710ca0b7415c8c330256318c35684a718ca1c5c38986270abe156429791a8894f219434486b3106a20dc3f7885329161c2c1a486e110aa3112095c94d252a048c4329235071a169c0b789490a1a47dc36186bf2a6e30843898c65254207447958ab882474a5462681230a0e30cc27c86c30d36317421684a68247048c6318c4d09c21a243bf94b318ca1c3462e812b22e11c36355870c8eff313494a848309c2144c05786ad18c61a243bf909718c91dfe359932d21811c364a689492966430c63285ad0df21bfc39683a9271a305a15cc5090a0e48d42d382b889f3048c6198865189a13e463286f90d7a553c86044f98e5217348ff8712824713e4a59816f028a219439485ad02824a5424186bd024618546268c330a2610b420680e91f723a6c0a38f4082471ca40b7814510ca16b40a08483252a168c23e8c53129a252439591d3189a252c4a38c5d22ee30cc2898b2d018e03a403191511d563a1c74f8123057e117c3b187c50d2513e64328c4d18ca1be437f870b10a2552c394416f8e1a4a5427c8a4702de0d9c63242f18d561caa0b7c70d236a30840b782f10b3648d462685a318a614843bf8c630dfe138459682ed100f335c385477fa46a313428387b5186631742a78c1f22e10bc60b79235189a1bfc35e85d70b0a55220b7d1b518421c3435e894d126e551463286f92aa205bc2eb85850b1e510c28993b7189a219415cc2dd23c61ab420f855e82df46d4610955118c60e34aa28c650df224dc38684e10b7e25344a589471292166c2d185a70b5a314ca218c4d018a148415c83a7182e05bc61e8b6b174a1a1c874416f90ce1c8486f88070fa20bc42b48567077205b40b7845f0efd5546aa28c650df21c3435e85070a0230cc61e87112a9f21443f7948b2a96175aa45c5850b1a314ca458c44aa97168ca2187d2aa8b551427c4937948e13e4386850d18c613841b38c65126e2cb2a37c2ed21bd46d68da84f98e1a1af44a6894909f251bca9fd23510ca0e8c1d084d1018a03bc1e85267a4ce1cbaa37c71718ca313437f86bd09f251249c78c16a52b16aca9944f9948e1c5c632870d0d7a2524610929509f2143428390790d861b3c432946f28d61c44394885b165a16b43e8946d262a4c945d290ff05c60abaa9ed1f70d361ed431f91d30da535466a887b4a52b1c5c63286f9252a20d441b88530e161b743e9529598421c342708c632a961aea883cc63216a43f45d2470d8d7a1774523953f0b1a311494a8865189a161462985210e1a30cca9e87ed0ffe163c61e859115721af42ed859b0b5a16ac2b4931508fa05b444f8c17072a445c883840980961022386d29510ca31342c28c530a42164455c858d188a1af44a689490bb6166c2d685ab262a01ac06281070a7606143f687ff0e1a15a2a9fca47252a2194626858528860d9c6c28c64a52b4a549738c64a52b4a5491a8c4d0d7a17742c2858d18a631143f0c5210fc254faaa6c4851f7d54fe37f92b8aa7b163c29c83ef18794a5635e87270bb546ae0dd82dd0baa03b48d546bd8d7a54f455c46bd8d7a1cb439482dd2a7e25344a4929503bd552e1768b2caa7b1af439681bb0e520b74a9e953f129a2524aa58a4703e64a54062554b831a0514aa581f8aa7b1af4a9e872c8e1b05b460b83a7189d1af635e8c650b4e1c32aa4d4431d85507637c87d28d7b1c5c35e83651841251639582d71b660e1c08181848d7b1c5c2d38c4d0b46314c29094430b5a166c35e8c6303960ec44a28ab906ce07e459680eb05da0efc3e488010ad2059c0b68c17189e0e3470f90de928b045c35e8c630b46510c62286fb283a25143428ba4aa8b0d9c523541daa7e1c9235ed53f2a8a3114a0e85a30b4e314c62695490f6a3174381870f18ca1af43925549aa8a3114a0e85a3288616ac37d81cb129a2524aa4541daa7e25344a4954ca54350749505545aa7e25344a495452a9b1ca4396923f05ba06ec062954b81da1752aa2d54512ca3192aa4c38d2a8e21bc610554783ee54daaa2d53f06921c3662686ff0df2168ca21870caa8746fc59655418e3e1f4a952c69f254954fe2e7872d2a7e54f61e1953caa7f163462286fb0b0a510c0e58c212a7e0e34437553f8b9e1cb2a9ec39d182e1c7c4a4894d03ee54dc2d587290d5254f28aac51f0a7645548b7553d8e2e3194a0e8ec2aa7754dc395872d079a) (ReplayFast.packedGroup 6 0x186aab6c8fd02e555ae3c782f4848b081412b8244aad307bc2eb47d7a37645c23eac7d70fa9559e2519274a74716e491f50cf8a161b5a375c1f30bb915ae2b58465219e1bac9d1456b88ca15aa541c7051505559684590310da541968058f3706664192a9cc36514fd50f60de939294ff0e7453f872d2a721caa1c0c38123f650f2a9cd53928914f5e1c790b3076e09849eb5563839216f2ab0c38f2abf1c7c86f40ff81fe48caaaec7ef2615556e31e955986821caaaabc58324c6158210ac2d92302092c10a832caaab06fc31e555385b2118aaa8d4630059553e38e87d2aa970d341a881c5299a450409e5549873a0f2aaa2d2772a7f21dc2bd491192220eda8bdc5b11cdd0d1e37b863d22f60d1aa9ec6a30c690d1e16c8347049554d602180a4aa2f0b641a08462a9c30c5c19654af8d0a08bc73d548b8d0a18329a5c593080a151a802d4af00593f5634d863f0cfa54f43684fcf89ba4d2a737c6a30e5123362dd872c8f17070c7ea47398d4618da21dc43b0fc61d1a179c23d11990aee15d878b1cdd0aee15d825904ae3f7215dcfcf04b64012111c0d30576081c018828d04b60bcc39c8222a90b1bfc2ce912e81bb16142c88184807700ec06e545989120a445f254438b1a012c2a34f578a423d5a2bbc67b04ee0e1c1c186f3020615dc33854378d06184a923c501248d000e263800294fb29f435653d185ae0a229e2c705047a08ea9dcc4cd085946c6859838f236136a6a9b872c8e9b36a42ea4091806a0a4c3a68090a76f0964790538d9d1e051c79a534186560f424f0c9e11cd94cb679681471d0d4c5e8bd824ca6070864140457589aa15d297dc21922694ba6393863ca5af0f5c25f841280cf00bc0334d1b8116346a962c7010dfe30aa950c0ad0182144a94bc10102854a56265943686ef0c441bb528f8386060a57bc1c702812b2e53d8d63024a310250acaf7142a075c56542d38bca190430641bf84260b4c12540fd81fa06fa037c141027e02b4009806ea36b1d549ad861093eb19dc4fa511d8d020ac2885c5850b4615f2883c159220b03d409f508b85b60942840c1c5028141fe16f86baa0c3161c4e9502b83ea169ca9f85daa02f04d40b24fa3820e00b27cec3591f3936661ac83132a2e36627cec313021e39341cf811300920d3c88283cc9eb3141c22d4f2f8ee21fda786c7290b623b7626a84789d9f1bd42ad4eada62e1a5c3354ea38c66115a726c35724753896887911c9b330d64a704d758b62521239dc71f03a61cea66bcb6116c61a2c5b24c63857a3a8a62ec27d04de023a629c1b7030531362a98218987b45ec12748dd810a020415788dc983f03942ee4ba3850a0a0410d866a93ef3e8c7ce854b1e1927d62f3866c86bb0d744dc49f38d2a1b4a4f8c6950cd921ee2c3887a8fc71fbc3f149e1828e3c624dad0090666418a4d0c59b0b8925fe02f805b1e22152c7dc496b8bda251a4b1c05f00b6157c49c494d800e265a49bc16d2381247e121808e91ff253c2748930919b0c4419b487987da1384229463b886a422a30cc05f00b614ac2d88560807323fc31d803913ee001c8a289a0855b1bf4761423b86220e3c19b4039800e268431d864d126e27c437e92b9000e268449b89f10c7602ac0078825007208ec34082ff127e0b0c3448695136a27cc2f0865b0cb2098423282b105662784156858b013d08ee01c863b000e268449b80bd0156017c02e8059003e003c48f867d258a26d4050885522163b7404588cd0e4a162c4f08479202e11944f980d18d2a47f201cc6f9017602ac4bf8039060a247c1708e250fa500e649b89f10dfa1c2c42d87d110ae20844bf863b10f2017c02e805b00b2013c4a686890d2a27cc2f0861b0c32442c11d831306aa0e3439383b707720bac12c81cb1d5a034472684c50071253631d8681126e27c437e870b10b61f444bf86d305be4f44395493f8d020bfc36949378c76001c4d088e18c8e35d2435c2ed1e5d18ee31d886b0c864f12435c9e90c7718ec4fb80072966268231dc9f513e218ec34486fd0e16215c39f886b174625fa435c63b13e21bf4385885710421a2442a910b0c361b9442986f9109118ee49b886b0c7627c437e870b109e1ebc839893f2216238419b83112102258a4a5c56f0e49251e33d928e8c77001c4d0805d00be190c31d486b80ba017c9d2886a926f27dca48812690d727d44bf89f1015602ec18682ed00ba4004176805f20a6185c830485586ae26e23e3c4011d8d1dfe319949c8e1b026ca2c46bf8b164ee2066c68325ad024606680908d7b19e476746b98b0a4c0a0bdc58b02f508a634282288ad3161c97d42e981ea0ba21a4c58d0691153e015934089f31c6c81541a7834e25aa257c1c510d512b62578723095913c637d92e8894f0bf417b80c485731614a9a41238572048a0b7c04b224a046a091c12302de1af44a689490bba176c2c2858d0b22163c2cd85a70b5a16ac6298c45157230f462680c50a4214ec3f687f70ffe1df42b4856702ce05b460b84a7184207447df84870329129e1ce83cf05fa44fa15cc12302de1af405f84f90b46314c253872705a217742c88945182e0f3c15c8c20894f13e42d18c53018602bc091816f0d7a25344a4872b2a6e0e9c6108c170bba0ae62c68591188a2ae4095c1d122a9048e0918c3d09f614046198c630256)) (q (ReplayFast.packedGroup 6 0xc1c5e555f5a5ce28e2af9cc3f17751dd60b681d1071e45bc3ba8376ab3b15043924d938bce1bda294c6770a4e14a486e85432b3919662328d930cb157c60b68376abdf0e7c29f4bd3abae1cb224bc6890d621ca41de849717a5539618994e4a94f1c7c98994a71fa1458e8b18336abdb366491d55eb83aa1f9a963c5b1258d57a633b959cab471cac336838d2b45210e38f83111085579e2d8852b2595579641b88171505578e6cc8e4c9faf550440e4f9f828e3902360c6c10e490a8e2f38f9f0d06567435e820d008a0a8c7eb55e1aa6e233495255df8c52422aaeec5ab2bb71aa439455d987fe50daaebc3cd07963f3c3954e8380be3a0a79dc1830312070c2bd4f259d6e3cea78ac0891d623c541498f24abab492421355d3802a009c08d55d185b248729f9c0af27e5573e013802b25824c3aae6c1150212213225ac4b50b12120425655cb8d2a41caae4c3630659571e326860cab8b47c439655c3838a0b641d755c1a20e05648e488cd027556fe63d81d718d13b7e265847880ff01fc76f55bd837607fc05783aeab7702a405981feaa7f098ca2e53af81f64eba7a8c4cd0abd0dd632d8f5106e9359e189931d1acd2606a9f8980ab734accadbc22f1f4d3ede07b81849d9b3b342448fb6a7ab010c9ea41b781ee06dc0c2543181be50b6021809e9f1b49242154f858a6614c486e4d6983fa3eba3a2d42d286235a21ddc38f21661d141dd4f8189ce1f9a271c67909c5397e0158281050e0b5c3c64d5188de4892322c6451aa1396e2fa8f9e9cb3396472d8e5f04ae3e3272dc25b04aa396a72ccf851cb209647c04f8b8d023e2aadac03f00e556ce959860eab6319ec13b82b4ab5f13a435940dd81ba1c92ad6c3e908fd39e633f90c69ceb39e42e08e74ab571a5439555a9871e074494f520d8d020bfc36b46998d324832ad3c707104d52862f28643294156960248e4cab4709841ba426583a20992aafc2e12abd56861ac923aa2e70c4c1ac9172ab3f107c4f347a98f521ad229fc3131c9a0d5c1e583cd069a012429f4ee783e6176a769cc0d180a13a45f347558eaa3bb4769828d1dcd566e37a834eab2702fc126558f85fe0f2a9efd08908723a6a5e9c59b0b4e2f4c0eb85c4a69b07546ff9268a39b03bc87c51b5a71a3eba813c52326953f7604593de9f4f1a143084f9f88de48c27cac1d105ce3e7c7d386551f293f5e04e80af01c644c41414ec18d0e3b026adc6f306990a5e34585e1052d03e619680f90086068c04f859302351d7616e934c8557038404086c505a2473415583a30619035e06b875c8f5b15946ad47558eaa409c1488fdc8eab0a4c1478fd685570b34070805d01021d543d686290d8a089491082ab2b263f2406085b714fa19c434791b4a42f19e493951ef815e092a3c3c57103091d3e289959b21f9091631f935a844b1b1490b403184ae0814018958f044a1e1c3a74051848a00c4028475d857e1d7225cc4b9086647baacec5e70c2148e6313923910761ab41f286770c2111061ec8440ab37144c2c78516ab330e1414455978c5e1bdaacac6650ded501e2219202863b0c74a039410ab270b4495280c5061a13747e442c9897a0b243ae44138c2e104a3b4c2190511199e2f686670c6d04be3b4812e882b152c20a426d89b609b28c8c1c50285130e924842880d3130c0344051a3220142ac8c05901ce031298fc3df263d071e0e3813c80eb113c03a558f81aa0142099c133069d4a562489294ab1b190cac5c68522591106220883a9f1719fc7c55589818a4a9491f84cf0da94226ac48e95086e4222ac4c433086a3a82ac2c71b2b09561e196804902353c5e18893829d6b096c7f54eb19d620a441468eb49d633ac41478f16827304e42ad54d58b165352ac2c71d0e3e32aa805c5ab247d3f867f0900b04ae3a42ac1c38903820e0a0f1c1e30bb54af62e9885c955b078c2eb4a11955a28425a6c51f257a159a556caad03ae074c5534aad969a07445564a11945a288c0ea8a108207040c0c1558181d201d2a84c6752a121a6436953b383ae4ecc2e24e97886e10cc74b557f81ce01d221fc917087d3f2e0ea916e922f19f42f2869b1f9618d221fc5e50d3610fc31a48bb9176245a4b3c71f0e36259aa10c4e90b95452e131897d85ce46c24bac6832841256685c914b216522ee45d898712fa25d44ac8ee384c63b8aa14c67d260d3b8e0438081010a020c0458ee31d8a11940b68966a843164c2029528a6cb1004a1451f3801a3b0a811c357073e0d3a810ce510032020401280210022008c08d858b2a25407e38e944d0b2a273c7fac6fb26c929c62328a710acd10fe05494050cfa1b44369843f2402127c3664fcb816e009434d88650da2141c21349298cf624a23b0c087010a1d823d1c6f30c690a5e14b82631f961e8a7d4d1a721653dfe04080851efd3cc67d481471e613b7e25f8ff49cd31c7c0ea94209c7f1a0c9bb83ff2a51112e0438081010a0b941318edf20421224243901f0896408a71ece67122538ee71e8e691c760a3471f4e69851e0a447344e7d816a02cc0b983ae9ccf021404191f29c7b38f473382931cf954f62f6953caafb14ac2c152c18d064b02abdc6830c1555562f29554aaf31c6c3e9528f805214c493b928f0af555de13b87592aeb0ad4ab9c0e1013d55c62d8872890731be441c556f846a) (q (ReplayFast.packedGroup 6 0x1dac228877f088a158c0418e672c92112c458828f131624241708920851f1ac41478fc091633e94776818f1edd112e45988d111aa22c445c844b118111467638723280a4e7c2288c6309a2596a3d6d05320a2417482b90591eda12143d64691897a0afc35886909f831ac47e04fbd8aba373437a8efe9d9b3b347de56599ef6401617082ed1819036606780d91d953c4e17682e715413c2e2328b4c9dff52ec8024eb7a0b6055c82d820b1d6e3afe7f794df0ed53adeb2c820b2c964c7482d803f00b2043c0ae8c63088a10647d180830102021c2568eb71d7e3c4c77f8f0aacb3592c98e965920b601ac31982db08a24244268876b02ba3b1c9cf87232cb7145439385d6acb3592c10594052caf537cb2ad49d0e554c7698e820b0c86537c7f7905b0ed70c4c3b54ce38a42338ab29c0871d725512b28c24b23020bc2b27c6f72c9b14cc298802ca63b055c82d4f43a0f61ac48254f2598ce34341c78cc09d730f9c98e4eb79d6e3c947a18eb8a0b700fc8cd80af0fb203a4b25905b0c5218cc228505ba0b600fc8cd80af18c61f627a1c48b1e85416e01f919b015e1f64054820b0c62106482d564b889a54128c7c20b0c6a17bcaa24f7b973a2c841738b549dff063c460428f81020214041828f1dfe463c7bd5649865641f22b1c3130ac61794924905aac8f4db40619634ac8b17740de85d4ac87150c8864a718bc21a2c53851ab8e5a46ac2eb5275895249d2b20c0c108f158fe28686d4ac7b19ec2fa82750cd9476e13b91daa2772dc40458ab098c7190c2b1437d810a44ea081c1c106fa040a064c43718c5000e0648002ac7702b40608516ac2f0f2c1e881f10eb95546b0b9108a3df47bc038505b80b200f4aa8503b8a56156a147d03b1dfe0a3c82d5639838a06e41e691969f9f1cac7e7872cac6f1bdc07d931eac6b03bc28b55d78dea017c2ae44b19f920e7c1ab95d6835f163c28086d7096203840d742318d0a193411882291bcd06be25881af09551966290816d0cb158ce13a821cac634d2c37880cc93cb14842ce89e4ac5f3f64b16c3ff0ca5458e8b183b8a2ab074c8aa562b82da571ab14c38f245e4f12b13c96927895896ae39361a6c24f123dbc38f0f6e571ab11c3d9067a10a2b10c4e90d754dfe2cd9530a2df05642ad477983a645bc9bf8778a90f1a8c939480da90e2034a98561f837623328eac0e523a958763218e7aac3713ac93453798b4e1cb49bc87bf837657122d4c38f0f7d04e62d48138ac3309349ae82cd055d08c6118860aac2f53746e64231a56608c430947bf82da147c3df8376ac2b017c22c8970ac2743b4a76855cab37566c16c8e709d93032476456118a464c123a6c74d03f2175a03ac0e900e9583e18682aeab8f0e3c1bb55c387de13c27e8c1d51fa1498e29585b113a6498c2ad4a918e5a0704ae24a5ba77a340457c81d1152128665498a5b03aa2862928cdcb24a22c22ae0c6952ae1559e37a8768867b16e419e4f778d463dda79dcf3b0b014f7e27494328ce717b4339522d81da4f7a86dd22d21b54a3e07a95c0882b131420a443f8c7e10fa48bc63f122d11ae235928eaa73399ca9c5237837a48da756c6751d5950fe013943eaa33142477355158d0e45721a5c34b2b8553ce33e95c6a48f19fc92347398bda1ce2033c0c900cd447617f911c93e319d44f854f18d0253ca0b4c58f02d14abe2c392aea863067ca1841b7832e06da913c677244d510e2919442a9af038cab3454f804a153a402c313100925161d38944a99b1a04a7854cb863e5332a29c67529954f763409518a51b1be494647ab8cfa4f7203dc05300f512be3d584aea87f004ca294163874250fa085c595021501a6263816280ab0154034542b8b12535a9fcc6752a29444e2f4942aa12716dc9fc50898092444a42fce771cda390442f8e868f0f070c07b819d0f0d420e8449093210558362c685d4ac173a3c87f9074a77b4ef40e981d715994ef69de8a58a6271c7c989547da8fa3b0a409c51b0de2204c29c44c183aa1302b04c59321f927662d8858713b2134c957491f8b16247ab03c38f2bf5436e86d808e99f7049467d53ed824a3d1a416c3ed1059295639693ed0ab20e8452a56058e0a0bca867c303219d580e1c682f2a19f19f432690ceac03166c96151b3a3664302affc5b5247d5576aae8850a3eb116c8fa8458abfb091c10e55fb8622390a986c0f502794b362c8930d25994e76a12831b074a4e72843c16d210d57e62f280ccabef0fb429e55698b2255a283fd07f07a14f7e268875ca1274f7c84955f58b461ca2af9c74d0a261752798c25321620e0a746cf311d1955160888fa2a9ab16dc39450cb818a3c562da922a8b6716cca6a4eb38116432c14e46738d4649cc339867b21a11e661ff92e28d7b11bcaa285330236012c02186bc80fb01f43cc4eb19e2a3ac475955178aba03d4919531784fe0872827c64b1ce53c761a7835105b24c5a739c67d0c19125e389864b092d2f2e16c872a892f57d424b95f28fcb3e3c78e81471ce5094e16c8252892f2f3c5ec8bcb161e051482083b1060e1c5c19382ed092e2ea47438fdb04ae40040df928b07124724a8b932d0a561f947d0449785da2e841c783b70f9a1cfc82791c90d6a1aec9968496979730fc5e595f4979f0d6c91d4bcb828a2eec5e78bd922da2e848828125161e) (ReplayFast.packedGroup 6 0xfb422984e10a0e283485a8a0512450a9638b8001032e22ac08787170002065c4558203117106d605c805d00b60e341a98953071e25b488b8c4f2516043c0b38fb711ae18644ed81b500724f0c92c41b5817602e4055801b01ba48f4152872f0cc24a1a000c197036a000401c8ccb116222620dac001007227ac665810f00b2016c0b281b5071a1cb41c683fd017602ac7828939071e257c91e8c4e836b0ff40e583b90f96214c385929f0c76029e2d38962800327ac2df8915000206d431d88e7021e065c1fe805f00ba016c02c82031e1e3eac7c78e61014e470a0dac05f00b625842af4001922a332c2df83fd032e02e4055805f00ba016c02c8871040222247878fab1f1e398438090b906664b0c42d84c5036a1f4400083bc922b332c1fe81970396075448a88b9111242e442887ef032e3c1c30c889a922b226408788c691cf18ec96148d5936a3cd2459c3151ac9065e0cb88c0904f0e3c7464197828a1ef438b80b90156017c02d8059040207e42c88197104e276caeb9331065a48dc22986090e49209e38b8197092a04944f58952832f02e4055814503f2065c100859103960ff405d88270e0222cc392870b11aa216442d8315222e0e141c4876f0fa20e341529287029a0ef433a812512392356380870b10b21dbc0a681252906257a459c0b9015605144588200904f02e40558145040222c445989eb0c7624e441389349167051405c80ab1182045c0fc47bd8f7a22ca468c333253d230602d8059236922ce02d8059116522e602d805902c91ef638b914f07fa02e405587bd040207e408b81cb000e26544f588d1125d1ef605c80ab1172016c02e88c106a60e340e583fd0e2e453c00387bd2546265a460c113132a072c38b914f000e0ff449788c111a3001c85c929f10a20e343f792352616265a460c0b9015622e608781fe916705948da8890911f18644cd487980b63cd4419d06300ba0ccc80447e191ee4c2c47947bd80b60174738805f0b4e4b7a1fec9710fc2260c419898d0dfa1ef44c488e7017602ac18683fd00be017402c8af3045e245417290451ffa185c997483387fa1c5a3f0c6430f7a0ff405d80ab00ba0164473830d20991f5602e805915e51ef63de898311c225c23dec7bd12560ff44f547bd92e20ff402e88e70c9a1ef21fec97107fa26243ea914513191f564b883fd131219344b883fd131223844c187d5007245c442c881510a21fbc02f805b00b2585422b84e107da10044bb91271026170c4bc859b0ab51f564b883fd13120164283864d2c290ff647383fd01761abc055830d0faa017402c8e8887fb20cc447898d10f225e41fe85a312f61f8408989769067223c4c6887912f21bfc38588510df20dac5fa954112ad0ff644788790faa02f405c80390b7a26344bc86ff0e16216440a913312e621443f7897107fa20ca43cc88f131a1f544b8805f00b218644bd93310b4e00e44ea89770e22214442c87ef102a1d1c43c85c2911f1f54093888f12f222c62d39330911f25c48bb898300ba016c1ad8367125645e444747d592e21f54a59898c835b017c02e85ed03591f563ea898312e2190c3ea89e9130521ae30b8f408fab06ac3ea483392f24c2c4bb47d58b361f5499889788fab18543ea86fd0e16215c39f88510fde166c4358833007121ae35780bb017a1ab42cd95af0b3a25cc4bd92cb0a4a25dc89383ed274e44c23eac59b00be016c2af897900be016c3ea483380be25c402d855f12f21bf438588570e7e21443f780590d66138422985d507da163489389768fab426c2a58f4c8f5b096c73b47a38b1a4b723bfc52521791dae1ce945514fd18ee37f87011271102e2058ea50c7642520a4c6f30dea18e40a487a28c5f19ac33882d7260515ce16a95668817102c74b8e9c8ac7158c63a84e91901158e27284eb191912e688891fc88a320cc35a444ba86a4d3a219d6230ab90fce2f5820b0c190b8e1d688cc851f5784a9b872a80c3020c93d403f807e082c147807123de56d403080a900b20c4c924954480c3082c01f828f23de01c405787d92b6a0184314862f06260d6437b844b07e650ec17143f3807e0a3c10591ef0626112c81142e3807e01c402c80a90626593cada876b0e4e02b408786f7217a42dc28d83590d121c5434d953d09fe58dcac28059007e01c405483131dfe56d408780e921ea4754171821f086608bc1f94433895a176c10f822f0ac65614b2c84330df24aec25c84508ac71eb479644b98df21f4c41a84b917e2355c6ce8c9904c63f7225cc6f92c3652945f64451979a349c5298b590f5a21aa219c43315be2b5437c92ba886710cc5748ae125922bea219cf1320bd0fce2ed84ad214a11441f98ac5158e0e5456443f3895a0fcc2198bbd072a2efa228ccfd1a06167467a44338bb610cca338cd88867022c2738efc87e7334c5dd8cd119862d1437c82e51d65018614795b500c205848364061807e0a3c03880af0fb20164ada80a9231e181c1f9806102c2582a1f9c28f2b6a0b8c1f981611ded0fce147803f2b6a01c405787d90c2a00dc0b0906a806f122c01b843307aa12e43ea83f288970a3c0ab95b4851f4c74147412f836a152c0978414888b15cc26a94ec851f416c75b811d04163afc10596512c965014105822f243e416c0b0815d1d8e0f44087939f113e19dc0358eb7023a)))) (q (q (ReplayFast.packedGroup 6 0x16342ee84e120fd1f0e000805d00b60164a718f35078a20ca24ac773000202ec055805f00ba016c02c801b001e46d40f7811b0b1a1c94200868508ae0c243028af283671dcc000805b00b2006c00788ab236a07bc08d81b3024a12523c2c39d189d1dce000805b00b207d40b2476590aa00023adc31525fd19262cc872489db15241fe839111550ff600080b900b207d41b193148723006c007814502350a960928952832f161497c406780b6016475881471c750006000832b072201640338e6d0406065c743406780ce0e4412c81970eb5019e324839100ce02ec05c805d1fe23f343c282032001065e0cb82a50c9a13b20cbc6490722019c00380b9015601641fe82011b46398c7f8819704ae3e1a1fec2a500ce02ec05c801b001e1d941fe84ed0f861dcc3c285dd0b1a046a1fec39100ce016443587650c92001c1fe80b901563a1c17689a90ee607e445e81d11cc521ae000886b06561d6a435c39100020174101825922c91ef602e805b276e3cb23b2c39107fa000448c82e1015602ec182805906563a1c3adc39100ba3f6c12b90008e97181439242a58722000405d80ab00ba016415283050f790a9605d80670eb60e4405c8785054a065c02e80591f12399412b8f92854b0ff432481d7007207443a586811e560a9492f475b8e961a043248391000e0ff402e80590eca479c36b90eb0eb6074479588bc8f7b0cac15d47658c920e4403383fd017202ac02e8059007208040eb875a8e97017402c8391017602ac186819705751926033800111221d2ca59836b17ea222c455861911360ff4324803900ba016c1898355071a1ef411786852c3a22848b888510eee1fbc7e58f070ec91ef6033800107222244a59836b17ea222c45586f907fa557c442474b80ce22443a594b311551d2e033889907fa0004448839100ba016c02c870921820dac42d83130fa20d541c683b728da0b7c1768885115208bc32682ba8c930ff41c88067000222442d088a905da02ec055830d00ba016c02c94b311560dac193832b05760d54321838d11421f5c1db440f8d1652921c8c0070722103c27dc9030c8623aa207c9e912060e461c88007081e23ac327890a881f0e44389890a8723019c440839109da1bf4483870b10b61f444288825081e236c117868505620984a2e89050eb21922207c3fd00b60164173932d08c10e4637e92b9000e1fbc1c888eb00be016432684568723527c164c4012bee23ca152c05f00b24ad214ec59b2661097e02f805d00b621ac790420380ba016412d82551ced029e37e820280cf00041ac8001000e029c0338367135d019e00380a7125e1c04033825f053a1b1438588510fde043c089925f132a21c4985803910ca265a14ec0a704be511c00388eb00ba0164117951a84bf001c0538067125e097c00388eb07fa246438080bb003a1c2c42d87d128da0e341c7895b251656ac141425f800e029c033892f0156003c340822f056e043c92f809f10e213ea101c68b265d019e0538007135224bc38083fd0e12051405d80ab00ba0164475830d21720bb4428885710b61e943ca873f0fa2019c15d865304061a24997420380be01749d240cf8e3a2122033c3fd05da001c43a804f043e08bc12f8919053a529485a946d019e019c1c8874b0591029e053819786560002053c197054a02ec055830d014e017c02e805905763aec47940a78176065c055830d054a029c00083fd00ba190c08989cb11e6080c20782ed0e023824761420386ce27320cbc3fd021e0a9408988c3014e065c4e6870100ba016447985a10072080c0ea8e5905be470a324d38f11c5153604d8687056d0a960878649014e42e442d87d10a9a0a9427683fd00ba016c8008f2d06660eda2a6c649054a029c1fe87bd10e200e4ad3805f00b621e42a688f690f3017c02d854d238d21c61fe805d00b616fc0ea82031f22234478847bd915e0bb44694649854a029c000864906ce1ef405d80ab00ba242c18689c68f7b28341fe82ed1215192615280a7000219241b38a008c931bec4f4864909da283448583fd05da017402d90011c423cb4199946e89f739e401c42a58b4200e437d80a7000213ec1958367054a4f3c3de8a00854b017c02c88d7119e0a943238d8a8f7b0ff485c8859102a21440ea95792a624a7c2cd838d11c246f44fd44fb814e00041b3805f00ba016409385070072080c326845707da0a948c2890b047a3e42152d37b0a79049e02f80590549029e093810f014e24e40cb89530b42253c37f83fd0df202ac00784ed0e16214442b873f098a138427d90b5013e243cabc95411292476c49344c590a21fbc37f805f00b2114c1f69127098a24d22d0c05f00b2141c152c64d08b1065e1b38000814f049c2a480a6824f049c0898934824f049c000930b0fea21648608196824f0ff401c89630b36049c4a98113126a4adca98810f116906d628c85c4832f0d9c4a940a7814e24e2000c717032e00040da88ab112e1be44ea88990dfe16842b482a5113516860cb81b50f7a00042008896836b016402d8165036a044c00089eb126a21e40e5919907f9131637c960d0b4624ec152c70b0e3a46da0dac0010e2e044c4e64001832e1ef438b83fd00be016c02c8001115606d415281650396131428f851d13da276c2d0855e898b0ee402f80590f921f343f7873f0a72) (q (ReplayFast.packedGroup 6 0x4c2c49a41e780b6049479a8361092901e601c80b9015616542c381fb1192074c4bf917480cf430442c8815109e1fe42ce852122ea44dc66588b50b2a24d200ec0090a921d9409381b5035a00e405e80b900b622ac4a98125003a27b42de8f52803b22ac2c3858b0721002600489db024e22ac0d6803913aa18644e689ed003a235c0f3915512d9007600489db13aa273430c89ed0a3e049c45581ad00721d944a981b50e46017402d80590b2e26ec00e87f30fda1fbc39f87ff0f5e203c0d0806711c2280411e87e504061c142cd8078840700042b385c308ca2824ad5869507824b6a03cc00127261cb4b01896c80cf26ec01c81ab1419007600489db13aa273430c8f0713d900263b28127036a06b401c805f00b6016400488991112275430c8701112e226c85c88510fde1d1c1f6801d0b2e224c19988a9102619342b084550b36007e270912e803b222438081e7098900260da81ad0072000405e80b9054a00242ca89d513a216f446393930ef2257a004c2a50eca002431d89d10e1e26fa004c0bd003e06d4198859708f206b401c8765040624d449d85190726166c0d080010e521a2400480792726147c2cb89310e4600741e8832d268a14ec38786710fe61b7c4a488291ee1007639180010176017402c801d27261cb41e0832b03460adc72c890f0502019a1c9c5c311fe238420889428407016c02c81a1040646d2199c859102a215c39f81aba26606acad74331824e006c007811a854b1d9409381b5035a02e405586190b1624e415281fb04050b162b88c4e854b02e4055805b00b2162c0fd91b4824f1d94000836300b2016c0b281cb022606d40d68039058a273415289db26161fbc4078a3d0b9627b42708589024e26eca108a0c854b00041b18113058a27344a9805900b605940e581ad0072017c2af859b0b8a203c3f7853b0a36475c500823d05490b16000836300b2016c0b281cb022606b401c805f058a157c2cd85c51022214c85c92b712690b1631d81cb0002017c02e805b00b2538c83690091e6a0f1483192c30666152c49c42a98d8614520dacf09055206d42008a05017602ac02e805906121f543a5904c855306d40d680bd0156017c02c832b05521004b188750855319340da805f00b23aea0dac0ab035a02e40da839303f600041b1805d00b20b143928331017602ac154867d06110b1602e80590faa3f8432880bb01560b121c9c1b50036003c1c9811a8b43167484343938002016c02c836302c9002602f805b00110a9602e900883cf02e400d8619030a1e1400041b580020e4c0da81e713721f0c4a941e7836a06b401c89cd00020e4c0f381cb078e0f0c15286190e5a27b42cd85c5101e0ff63f78f06854b22ac4ed8765054a12520dac0010726072c0d683fd078600e4396859b03690ff600089b907fa1f0c49a43fd80720ff402e805929c6000439280bb01560f14154872b0d820c221fec0010396017402c8af3078a25843964393821e1d9405d80ab0e4a0e4c1fe88ab0b421a1478483088b431c040008c23098b4e3c44543fd91821d941c9820386c2080a1c9c953126a0e4c665893887271864a5e893a8473017402c8239028e39d211cc05d00b63c8c2e08f1e83670c4411c8393066d06b62d08001035a0d5c4f581ad835a254c0d988b5000207bc2c8894f017602ac007801d0e4a1a1434186770612243c050894905060f4417280a70656250c3218754836706b41fe81b312a608bc26244ed8e363972262c6850e4a587437644118dfa1c3a0d9c1b308221dcc1fe818d0036003c08d805d00b2163439282a929c510463b9818d035a017c02e805b00b2006c0078fe12476254c196811b0dea104498289390892131486043fd89da0ff40d6961d0002393439289530ddb250c2c286fd116e24ea276c3fd017602ac18481ad00021c942c2858d09da0d5c49d93e3126913b6000805f00ba016482683d10c0e174c22943fd817602ac18483fd00020d5c05d80ab0612003c0c6809d035a253c48782e50d0624c40458eea87fb017402c8af30663181482641b386ae00020d6c00103660d8c0d642f385ca201a0d6c1b306620ff445888a91156226485c86f90e02214442b884f0e7e1ebc27685a3113614840d686890dda22843958001071a0e7417946ed8002017c02e863d0e56177c1ce8843111506b685c884f0f5e215c410885110021c0445888990dda06b44528f57265e224c172858f21fa2212376c32f0172017400d88a118be2a2c54188a50dda0cdc1c686770e4a03742c88c4f1ec621f40b6888a89db22a4394868900021cb41e193a70bb50ff619780010b360ff445590b90df22144396839d2a82222a179c2f311150ff699883fc86630cc400081b3028a02ac02f805906c2080c0f785d121ce116430184528407017402d805906563964996820313c10d86000805b00b20f1c1e08ff106560d8472583331d250cc619781b3000255a4998833113b60494276858d0bae0f1c24ac05b00b21ef47254331a662000402e805b00b20cc40928e4b1e420cac1b0433193ae1254b068330892b42e442b873f09c24ab43594331828a000400d800f1ff2046a0d9c1b3092a22c43b988a92172213c42b873f0e021be4197805f00ba016c44c87c310aa225c28e8e2b1e6a402483683311066317c2a5873720ee177c97448558002) (ReplayFast.packedGroup 6 0x389a05ec83d2b5d02ee2c4846f0cf24b2c2bf90d90a66060a05cc71f0a1e158c6fd40ab80021c7c02e8c6900be257438e8c790e3631fc78a8da9011a05a42c295f280bf0004046871d0e3e31e402e8c690e3631fc78a895d0b4616dc63d805f2c6a02e43958fcf0d4e37ec062856301c202aa05cc0010e3e54dc1e280e11bf6158c055c46f0cf2090202fc71f0e3a31e42d88c770b4631ec2cd808d00be320c02e8c690e3631fc37380b920e602ac60886790ac6171c9728811282e292a05cc0010e3e1c7463c85b118ee168c63d85b70b360174634871b18fe017c6418f1512ba1b9c36e86e50d121a8c353872718fa031405c81f11496171440887fb102e44dc2a88c11023a0d7cab7835281731c7c02e83cf18d102ae38e871f18f216c42d1808d19020174634871b18fe017c641872b20e602ac6f88e030d6237ec287846f24e61c7438f8c790e3631fc78a8c7d085a37dc30b8ded2162396c12940ab87861c5a046c0010e3a1c7c63c805d18d21c6c63f805f19063c544ae95cb0d2a19d432295ab18222cd43948c7d074254dc11e8251060637b48e886d480bf1b7438f870b10ae208402e8c690e3631fc02f8fc918221b9439486890d4631f45418b3480bf1c7438f8c790dba166c2d192c318f5017638f871b18fe1c7463c86dd00ba320c02f858b011a1c9497c867b19022ea49998460811b072c38e871f18f2017c2c583b1011a292c04f95be811b043c02fc71f0e3a31e402f8c7b0b461614953871f00ba320c38e8c7900be31ec94687d10b461c6c63f86dd23860ee41c691bd19020bb459a405f8e3e2af40ea805f18222cd438f805d19061c6c63f86dd0e16470c94f885905da0e3440a8c81134246f202fc05f06b2023202fc71f157a07542df83b100bd023638f8313157a07542df805d19060ec46fa81fd011a0ee41c6872d25aa166c8d98c76811b1c7c02e8c830e3a31e43e5885321824b1c63b405da5ce1c7c38d8c7f0e3a31e402e80798b164a6a02ec71f149601741d895bf00bf07f46ff405d8e3e1c6c63f871d18f2161402e91431751017638f871d18f2168cafa871b18fe1a54640872d071a1a2417383b700b71f3439f94a4809f45a42e5403984e6165c04d803907ba0f9c9304039800203ec01640358b46299a00dc0350522081c046875704d1006600081152989003e0759264800f091c31b40018002001c1b28717000d00262f0909880070b1c0014007809e001c4858881001200e43b288df2172214442c87ef0ede003c47b8b012616053447981d3022e22ba007c009000e013c440890b0eca237c85c8859102a1c04007805f11e5003e01c93310b36045c8ba88ae8013002402780071102242c00c800100ba016c00788f30036072c1e383c506a6237c4ea8cfb11ed006e003800f11e61634485801905be1e8c2ee890709c23bea007c001000e013c485801b001e14dc08d859103de01e41ab88df0e021c3c47d809f8b46175a03cc001009e006c0078537023607bc00388c11101017e387809e809f013c02f800711ee1bfc38588510fde044c3f0405f916200041b18039009e001c02f805b00f222e42af81cb2c0101e63b2807880cf14744e14059845e1a147fd401d86c624f200cc007293e0064003890b017a000400e806706ae237c85c88510fde017c02c82c908ad019e00380bd1216006400e803909c202e4055805f00b60164033888108ae46d49c683ed03f6045c3a088f280cf138408988f300be016c02c845702ca0fb40e58740803b00e4270805b00b2112400e80d700ce22040b281cb2611019e01c805b00b24e34984401d807200041ab80790e16216440a801d0ad223eca4285c3053a23da00ec00106ae01e438588510fde23cc033930b11ed0066003890b000202f427081ad001210c42838449024e241c440801906ae01e438588570e7e1acc34484fb04be21945804019800202ec05c805d00b6016400c83d1271a174c2e8801d02d64c1447b8e7119f6237a0d6d49f035a22c447b41ad80be016486088510fde115c1f69127080223ca06bc9eb00f102f60038009009e017c02c8453080223cc1f680670cba23da033c06711e5027e30c88fa80f31c0446f40678c321d9446f937d11f5013e003890a803b000400d800f0f123d7c08d4009a93e001e004914f0012001c3b2892f0e0200744ca90b910a61be446286e71091007600380090eca24bc37c90b910a200740338f6b2a9e266a00ec01d000e00243b2892f00f200e443a80bd01561a1404f89a90a2e06b485c8859102a215c39f800700be016c02c804f226656bc27494210b36132477d81cf0472035c12c823d0fb6392420a8e98813f0004055800f249a486c04f822f29e106b690d899080f31634392865100cf001c0048765125e1c0402f805d123219f44d490b905ca215c99788210d1219dc4d28a8b274a268a00ec07900120074860955d13290076004894d003a01e40048001000e019c85c88510fde26540038f07111d049e00083630ee501e6089801c80cf0d74497401d912200260da81270012007403380790b0e226c38e8d8480f3049c033801d001206b401c90c110a21fbc37f81b5017a02ac02f8059112e449c1f6845308ae138489794850b36226c39485890551019e00e8009035a00e43b281272182216440a88510fde06d4033807903ce))) (q (ReplayFast.packedGroup 6 0x17c029871719a5014e02f8035003e0e9460e8129062a0e3404686e90dba2d14385884f0f5e0cdc11a823d0156333201ac129003e0c541d483a5071a023402f8035035a185435185ed12d657d427186f7060e143c2959297251a378c7108e371c661f440298691097a0afc06d86b107721f144d581a90ec506b600080350e1204a400f8e67062a023432985e71fb208ac119964e806b04a400f8315074a0e3404686e90dba00d461b8d4f16ce0bb41db87cb0f660cdc11a823d1a9202ae35185ed0dee18f429584b8806b00d484b8b65003e0e9461a8129062a0ea41d3838d0dd21b741288d47047a382c19b916306ce1ec43d98a6d0eee1f2c0eb946d036a2f6201ac08d0252007c05583a5071a1ba436e871706ce06b45228a2514be0bb41db87cb0f9a1ecc39f83372c4208f401a8e6f14d106b6046801f01560e941c681ad05da0edc3e587cd0f661cfc0e181e7185e507cafa41e7871a023437486dd066e0ce4721823d023a073c6968d2f0b4639ba0e7c5b12075070e1c682ed076e1f3439f87cb0f66007c1d2808d0dd21b74b1081d7184e458c721823d1a2245ec68b41b5811a007c33d92d302ce05f40c080dd15b207440c841ad8002023400f80ab1cce0c545ab81ad05be0b9c587875925a608b4113818123be593a0d6c01f074a2c941c6808d0dd21b741db87cb0f9a1ecc39f83391c86588408e8b5b16be14ac990416b85ce2c3a094c01f074a0e34046805f0e361ba46678c331a9604a40b58d4d2bea55c469f8d3116c60bb41db87cb0f9a1ecc39f8e432c4229ac68c83672a2a0c1c70b416b8e36017c667838d16c61b74176873c82531c6c6a5805f199e0e34344871b16c60bb43d4408d8e3a1c6c69c816b1a7619d409481c30f9606d416f86d509c2023469a86dd035a34f4a48912e835b1c740b58d3b0c9606b20e1c0010e3a1c6c69c816b1a7619d4094899f003e1ba436e88530f661c2c69e872b0c8a0e341d28b5d1a6e456461641b58e3a1c6c69c816b1a76017c66483b7071a56aa0d6c71d0e3634e40b58d3b0cea04a40468d3500be332436e89f30da21c4c16f84e11a7a4a3489787d10b364f4c1db416b8e3a017c66481290e5205ac38e871b1a72007c16f82e717a219ec13b89470e4a476c33785f3093a3b720b5c71d003e04a4395838d0e52166c357808d1a6a017c66483b70f9a1f3c39f88150d761d1486d953115ad04a638e805f19921c6c69c801f0d121a8c34a8d371a7604a41d2816a82531cb438e871b1a721a5469d86a31a6e1a9c344808d1a6a017c664801f036a06b405681bd0386073c13b812917a20c2c0ba82e71be2075456b41cf870e007a0dac71d0e3634e400f8665251506b60468beb0e5a1c7438d8d390d2a34ec3518d370d12017c664801f0dba1b940d6827717a2529441b88170c3608d409486f70aaa0d540b541298e3a04a400f41ad8e3a1c6c69c86951a761a8c69b868900be332400f838302530c6c0b5408d8e3a1c6c69c801f024e02342d5922a824f0e9c04fc6a70e55023638e805f1992027c69e81271a7606b40948713011a1c5c000868903961c7438d8d39003e472c02d8bd104ee476c9e3927880b7016c23041ad8e3a1c6c33b8d3882531c740938d3b013e34f4046871d0e3634e43518d370d1206b485f812914c906b638e805f199205ae6168b5d02d31b941768451150504a638e805f19923cac56b81d11bfd0236000871d024e34ec4cf88650e521cac2d680c5018e1c7400f83a5185a0e34695805f1992023438e805f199226744cc871b0dd21b741db87cb0f9a1ecc39f8339066e1ad435d8129058e12f43b18b5d0f8a08f4349412780021c7404f8d3d00be332438d8d39133e007c37486dd0d2a19d4ad5864516ba0e341d283a91a6e30b4062823d2c7e0cdc16f922e813f000438e805f19921c6c69c899f003e1b7404f8d3b0d2a19d4ad5838d07520314b1f82df0e79027e000871d00be332438d8d39133e007c36e870b10b61f4404f86890e521cac0e4838d018a0edc16f82e717a219ec13b91db128e19bc04b80bb8be63b7204fc6dd0e3a017c664932f011b0bb45ae405f8002007c38d86dd0e3a0e74a2a808d00be168c2d685ab1a72027c69e872b2b561a243538d3b018a4cbc0fb90f080bf1c7402f809f1a7a1c6c69c8d35011a166c00f839d0dba1cacad586891a764cbc38582df10b20f3c40a8984813f0004a9c801e80bf017c33b808d003e0e7404f405f800202342db85b50b62166c00f839d28aa1c6c36e8d3f0176017c6a692c303960f3c89e86531c69017e000801f073a515402f8a7e8177000404685b10e3616dc2cd801f073a1ed43b5872b1a961a2405d8d4d00bf0da41af871b14d634c4619814100bd02ee36e80bb25064cba06bc67513e502ee38d8d3f236634c205cc01f0cee027e1628724811b4e4c00f405f824a378a00fc05f03961c7438f8c79003e31ec02ec585013d007e38f895d0e3a31e438d8c7f00ba31a404680b91906000433a86950dba3c54ad587290746166c89e801f0da902e6000871f00ba31a438d8c7f011a572c60886750d2a2574322872b166a31f41d0823d04a2383a046c71f0e3631fc38e8c79011a02ae33c915c811b1c7c2b185bf0a1e38ca02fc71f00ba31a438d8c7f0e3a31e4046805f0e5a0e8c0558c7b0176143c2b180b90786) (q (ReplayFast.packedGroup 6 0x5b45394131863e04c2469c31b070a03f41aa473d8fb61cf2468d4cb29d10b260b682c8898b131419648cf8eba1bda464c52d0ea1231e07b811a91873aa4a8d8eb52372417a460cf4320e906d60da8d0e917b11dc33548b9aa02156a3c2c1ef11961e14ab4437984c60de245bc219050d22d60ea87fa811b1a5433a808d2b5522ce2de95c481771a54ad5872903920ebc16a80ba8cbf0c0c8ab456d84c6197a1bcc4650a4205b41bc856c916316b4556408d811a02ea457c16d13c522ae53e872a8dd71bac06248a98a461d42452c6f5260922862c3926291371634292910b0b46495a44cc16d2189225e17389112949224e3518730912306e40a0488f816203040fc4485911e051c74a8ea1090a3a7a447cfb52a9a3eea445cf471e7e12147a244898912222c24384851de1222e833848b1de5122677a906f091241a2444c39f1cfa1a42442c5ad10552206753818b10fb16b439648798b72576a43ac6a7018921ce9778ea7034921c6131868b28ba4eb4a52486ba65a3e8242ac3ab05e121361c781d712d257ea423d0d3230e1cc241ec6a321a520ce13191b0906352e48f5482b8d5a1cc23eac7d50e510a3e9d1828e90270e74a2a83cf285e0774330872a8f530e745f49392853f0e74a2a83150eb6313c1b195c92a92512414f820d059607840f881b70f520a0a406c1f70bb9201e0fb80c4900b168c9c943698b220da23ffc0e101451fee0458eca86fb07549fa400180020df2030c00100c11fe60008fbc8fcb0004a9d47e18002593a3edc0012c991dae000876a8fab00048d547c58002594a3e1c0012c2d112e000844a8f7b00048444231800208c2294c0010a511ea600090ca8f4700049164789800255123c2c00125991de60008bd28ee70004ad9476f80023e123b2c0012b711d8e00095ce8ebb00049d74759800235823abc00110991d460008d6e8e8b0004ae647418002533a39ec0011acd1a660008698851f0004147473780024c7a377c0010eb91bb600095888dd30004a6846df80024aca360c001269d1a4e0008fd4894f00042534691800254da33cc0012a8d19ce000902a8ccb00047d1466180024a92322c001299118ee00094f88c37000440246198002544a2e8c00129a5171600094e4873300041cc45c38002530a277c00109dd16fe0008d7c8ae300049604567800221ca2b1c0011bcd154600091ce8a9f00042a7454980024c9229bc0012675146600091dc860300041804517800249e20efc00103bd13ee00091d2899300048ec44c7800244f2262c001106112fe00090dc897b000487040c58002031225cc001218500b6000802c8963000485b449d800242ea24ac1d52781119e0ea8a3c88ab209440e4431800210c2228c3a5246910c62d3923510ca0ea4952850d1dcd105600083152746169c91a8dbd07524cdc773933a8827075423043e7862a0f5e1d4878b0e59014e000805287ab0bb40e883be872717cca5d43918b12274a1c3c8650b4e492c26895f286ef07545e1436980024dca1b0c5a3221650642bf4343800219fc34a8f5b1aa20d0c1af94d504e20c048ab90ca86bf19fc34a846f1aa22e8c1aec2d52b550d0e00080c301620304865433786864202199c0012bba36a2198c80f106a06aa191c67f22b90b262ce880c858b1bbcae342bf8de60c5cad5913513e10aa62f08846854b0a249e882d50e550a761ac95ec8327064c78342698bda54b212fc16d1e0e4b441bb4253871e4f62120c38f28dd08e6343809b0569081e130926c84070c4427c408d85aa2e8c04692fa8177489405d89f083cf000433a86950da2035c7ad872923a656aa0e1c08d0ded06d6a548d20824f000425840db804e295a05cd53d0e7243b4339408da9da1114915405fa1da0d1a029c5a723562192022c6610e4900d60528ddd008a57a200fc01f011a02e401a80530e561cb42d1891f2516313c2b882430701014e38d805f0172333c1c680531a7e007c0468035123e2b6c0ea83b90f9e205406d937f0e51036e00f871b0172014c69f83a518660e3404680352bfe017c66786e90dba1c9c34d8d4501b62b6c0ea9163047a2d8a06dd2152315014e000871b0172269c04685a30b0a014a01ac0db011a007c01a81270e5a1cac18a88b3189e47ec3108712824f02e401a872b003e28fc53e40b98002007c06d8127011a02e434a86751eb65704ad587290c8a0e9498c825125f215bc71b8e2d1c5e383c30b81b48157161405541b58e361c741eb92d7097e119a06dc1b50e36036c692871b19f235320dac00111ca179c06d808d0e361b7405c86951faa27c4ae091fd222238dc71684c726ba383c16386170d2635246978d2310561c2c3ed885108261fbc1ea9126817302340da80b90cee1c9c4a591fc836b00d4396410b8ca6183206dc08d0b0e149402f801f0226036c2d1914921261d3206dc001036a02342c38e510a4a007c2a3804b07b60c8c06d817d26ae042a06dc001011a39442c385250226151c025801f036a0f6c191805f0e3607f46ff8d9301b506d6089808d0b0e3944292805f003e1c6c95786bf0b02168c0fe81811bfe0c5408c80db035b1bdc094c00124a5036e9de8d3e815700042d1880900a746acafa4035803e0ea41d2808d00be0c54094803500a6334c055836701b614ac0e795712a0256541c440db998e05046f140ab806a) (ReplayFast.packedGroup 6 0x2c52681c423246533d61158bf8801f1534007823893a3190c4e8444ba6ca112c671c65320f1338615a93b5056d33664ca82270031331e64284e9192532de33e930718ff574c18a911718fe502a646c06320823a3a63fc233118d2386499822f140a445c196897911c1187611e840d0c3931f60d193dc84ab095c12a8e8f2afe412a470d5d311c2484a63dd181037e4a2a63cc585048531de11e8f8e98df559c1584c6983ae520a62fc08f127a3b0a625c58f0a0248d42d3893b2c3e47c2399cc010e662f92618c59100a530be02980b713ad105e07f84170b8530b61f78960974330c45d0840f1869307649986850c89304650283ed257d2fd60928bd297d319f478481150b2e547a5e9d1071e95191608a864495f72b3c0eb8afa97a3043408c8764977b24cc342952104520e2a355c8090d5523ee2f288fa8cbf19fc32f4889873a22225ddd62326791d8e01187628ae315cc2b84ba98c86525a4e5c64d139517c6321959e800f17c40034b5d87ba590a21fc43f0d25245e48b869288d716242354b0181da48da4a7c029287d15ce2f4894e86f70dec2b946bd8e36496a03fc5890d79015e02b807e89b7136c91c4af38626561a574d4052b19251605f89448c371bc430d49818a562602028c25700a12b8633d95768a532394294476592661d92004c703001117462e8899495b7012c90949d38bde17c41c541c5a46a169c43481c51d9d22e629585b11172274a26ac58708f6030498084d495b31b7472e497b8dea25ec8854ad7ab0a397256ac52324652b2635487e4958f1bdc1ef854308110fd61fa9304958b1d5c4794abd9cce0c5408688a8955b4dd42958750954f3a0c3a84a918a4a168c548910a912f216c3e888570e7e225a547d28b1507313c396838187021caa29bc3a9074e14da540cd7f024a2a0253fcce319c11efe3df872c8dbb1c7c36e86e70e36231464b43f587ea0e2a44dc89b2b0929f62a38527071529ce1958563281916e639585b90d21295e0f7859101ee0692529d10523d1292e28e884310a105de0568176948b567ca3f94968eb3149c25f46ab8b46577439486ab0eb1127601583e30939285620f852b10f2274c2d885890ac255f409d8a0d805211ea504c38d298e0a624e6c165139a4642500c233294127ee0a484190b8527ce2d392350786176a4f6d1fb0ded27ae0fb82f1018927a658984611691279e38d806692071a0c48149e3871a3c5a4eac4f513aa275a4f0d267079d0cce27a85090d220ccc2d682f10971276e267953293af48d494e886493ab142420f92350b4e21948f1855e93a3107c11485e52926567a4e6c0f502c9272e200948e938f071439649bf820e08c2262c315098926ee2f08f688b7f4e8c14780ad03d616fa4dcd4492a9250f48d049b59f6e448a4d5c9ab155d26be5578b1d1357022c5b7417f8a6616dc0bf85828f330f2c1e681dd098d13f638f871b167d0b0e33e84fd2bb20ffc3cc82c3054e17a425a45b38b6616c4ae249a992fe3b0a4d2c3a9119925fe37e897e93471bcc18b83191343158c971499d89a64a5422b48998a3e22624cdc029002e046a4ccc1c12601265e291951682f716cc295817b282503fe37a80fe932b0cb408a85c2932307240e2855e931b05b48a6498b862a445c943838283ff07fc0b2439b817e0a0c1cd928a931310742de403b800a00ea2b6c3110ad926160ea91be93071c7c38d8cb692ff1bfc3808c4a9217242c158497b8b4625ea225c5e50a46510cb0883fb089525ee081872c92f30fec4bbc317071525ce88b897182260daa4b6c68322b925ae29784be92d3012c08d49638e3e1c6c65e4961a8fa1b9c29c495f86220de21ccc36307360e644adc1f10b7d248e189822b0466248a4abc71f0e362ed24a9c5a32bea16143ed927f0af525069778940929f0fe4abd4133875a04ca4a6c2b505620384a16494b93ea481c4a4c6a508f1249e9ae892691a70e94a11935d11a521ee43d89e6928f518c08d46eb8dd6250e2d587d4927f2a9c599816d1695245637e891485b722ac16d872a927b1c7c38d8c6e85b70b6c1aa46a187561a8249dc5a70bb124e62588546926b17a4293912a89f70f342eb84fb0bb924c607b9122925f1a14a40492b8c1e184c378912892331bcc3788f1d01ea04f405f81c51231249e12682cd0561248e2589478891312245ab4921a6a6454c28a491f9e023df40c78fc284db4f2413686d0923b04dc1aa49198bd609346ad4915942a07440ea8a8e92230754399490f86561024309490ba7b60aca483ce4d021a12fa482c283059602bca5a4903880a4bf49a545c5897e17a42e248ff927e48343d1958e91f717a4aa8480b8a0a13cc062431ba846202c18d487d875a21f201dcddd0076116a47bc5b70e5921ee01f845680c31344363850b00c20f3a26ac87b09aa161a0bbc1dd0b1605dc7c145b38a5616ca3cfc3130f3d161e29285870b033cec07b858091e712c437b48ebab3a1bda473c5250ded1ba625886e889ef13dc28580c491c7005411688e180864f7246fc5310a6611ec629857e8a9f005c2a7438b82320e2a46dc6330abd235e37886310ac11b4e39186d291631334aea480d89722034062484581ee0622377c1f30ddd1fe6ac395d3026e1fe21c5c10d00590c6e18d83a527960d542d680fd027a0e2c01388448dd722c425c86ea863f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7540898c450e22214442d87ef0fa209acaa18ba4864348442d9423ba306027428185dc834f24cc1178a05065a04440d34195832a1d244c5819512b2463411d87010e161be4429884906420c1c38e83e90c3b0b8471043e98e021c2c42d87d117162e6402e81cb08c10c86385885b0fa230245bb85a3163a2d1c176838d1eba4cba11dc7010e16214c37c88490dca01f48c6819502261c043858857104221443f7843f038a0c8400f823b185a2dbc6af861d1ae508ee5bd8d7f0c3a365a0cac959231a0fa403e8195131608ec08987010e16216c3e888570f2a21443f787a50e6630045c88d9128da0e3494582610eee087c1cb90ad1b8610fc6e347778d0615ca399c31502261c04385885b0fa221443f78683127a15cc89181670eee08ac119821f062a399c380870b10b61f4442b879526721c744c181d508c246fc5cc873317151dde380870b10a21ddc92c8ab4927b2b9c5f7898516f51cce3418589127906564ac918d07d2262c0ca823ba6721c04385885b0fa21c7c4ab8ac1196607548df8b3e832b1c048c6898b0e16216c3e888510f4a25641f4933904761ccc0ca8af9172235b4a3682e1011628220cac7010e16216c3e888510eee065467c8ae6832b07548df89ab03291cce99c87010e16216440a88510fde300455a8be517de075494f92c312c21ccca10838d0b360fb400f8c0925161cbc89c92e293072abc578839708962bfa1f4c959231a023c3848701142e1c2c42b885b0f2a1f444c892150b2e354471f8307168e0fa41c7821f046608ac5da839705c23b0c4c18e172b0a0c9422549918e021c2c42b873f2672023c38f958512ae32cc645858b1e12264465e4a1792b2023c6ab499189d242d24c5d18d0e0208ec6018ce892b301f48c681710e02256438588510fde044c50b87010e1621443dc868510b61f4411793d70fde214c37c9339019e262c4c892ab19552646373822f0222445c083815f0eca0fb429c805d1b11262e99c87010e1621443dc868510b61f4411793d71322262c64b49918dce08bc38588510fde044488b810702be1d941f685391321285e1358ae6937f05640e749919b2207546ff4959a31a1c0403e811312b233a24c5c70112b31c2c42887ef04d524f60c08191097e181c8ff942a882b162493141e38c8629120e2c5a7082a02cc0f18507038910562d384152b8907168059161246a169c21891f1038a130c4c848e1a9d6157a451d1230302213e36f86f68f3b41e483a86cf20951e6e2dd83008f0312fc3b3c6df297515ce7338111020e14f436f939688bf24cc08881070eca0fe40169515046d112e2f287e087d31a0c5fc86f306320c5c30883f9080e00b21eac94f0fb61afc3f083e900590ede0579598867308bc4998a05065a0fdc20185c2864319f4283864d04ce479c8e291972a1e540cac8891723e90bae6778a7e84d70444083853d07da1d92133c933137d08ee089807c846f0c8413981d98712560c7db41a787f2170a0c8c573097e15c20c6c683225a50da0b8c10f00f904b625f963081e71934aec40dd88022f4203ec4ed00fa2cb46108a470e22216c3e880dd174a46fc0eb812318b10376276807d18d239fc60b407d89da1c241b587010e16216c3e880dd14b228c403e8a4105c251b41c6838f149a445c63d898b2516313c16595011c9d01f627680dd14b228c4380870b10b61f4442887b90e120dac03e8a1718d229341c795c729060edc0b68a5b05da2a2463c8a9a80fb0a2c45187010e16216c3e8884f0f5e214440087b9031a30445268311071e571ca41823b12b206cc19c83b7034e08dc130826b01e60b7c175879b0f3a37a403e8767233e1e0453b812d02e2076422f90ae81bb1c04385885b0fa213b4384836b04ce0f540c888e1071e112c06e8c7e8897358456093eb1769037627687010e16216c3e8826707aa0644470838d0e120dac225911718f6262c627810d017e540406e860520c9238613283b7155e0b8455a41918e021c2c4288191127a5072225c4ed04ce2c120c8c4ed16a2099c1ea87010e1621445e289870eee1c241b58315222e012489181672a0203dc08d81910b1a32dc22583071a1250541728f2883232b3452d819087ab099c380870b10b61f44276870906d6356c6348d6111c20f52582c70917f50f561ea838f2b520edc1768b0487ab2b041ea8cbc9ac32cfcad48aae97f70dac5fd4d5b98d2355e49e933898d31c2462fc36b182308bc88b4bfb94b635a2133c7010e16216c3e884ed0e120dac6088c5f17f6099c6348d45060e2d1c1c78bb505c2385c7614c698e021c2c42d87d118d246fca3681d7071e32ca634cbb518d23002133c7010e16216c3e88b3f1aa20e3c6a2826717212fee384836b18be045c60887010e16216c3e884ed011e0c5488b8c7b22463514a80817d060e2fec6ab8b4705c2516a6abcb7b0e1e2e2a5fdcbef0e1e2fea5a3d46d168e0eda6a8cb1d17322cfc173952298bf3044380870b10b61f4442887ef0f7213b4384836b0d0a045c1178a05222e4f5c1f6853d192d304638084ed18222f1462f83070e120dac2768b511a4a342262fcc5f1a8b19f47954c118e0213b4384836b022e30446744d2b940a24cc6954d3f8bca450269cc22f15b6281257dc1d115f534d65028d2d92f20cb2695c32d0096170c1fd92129a4b0b948254d23824a) (ReplayFast.packedGroup 6 0x7dc32a83d120f61c9c4d943e9987e2a7c6d88da126161fdc3b8843d06ae0fa221eca9f191a2e721f4cc67173a0494031814e837b298461481251a3d002698587f31042002461d8b2b02a7018c21e415190361fb20a5c1bd06ae0d940a58d3315be34a46a18a6f186e074c9f7930a82970d9425d83570e3613340a583cf05be05440a9836506ae0fa454a8b9501ca4c2c03187f70ee2053a1f4c4eb1fa60fa20a8caeb150a36540e9815082970d5c1b284bb039605440a985a5152a2e54072930b00c63cbc0a545a589d6459c2e54151950a36546c18c4916fe13ac0a844cd89760f0c19b839d099a16940a9ca871b4e2bbc0a98b868b4b169457e8a1b15762acc27581251e8e454403a8bd28b4b14742d28a95172a039482091508b4b1bec27585a502a61cec5a145a58eda293a266caeb150a36540e98dfd272112ee5ce8d4f1b962a7c5848db11b42018c0e993f1261506f638d879f019212ec1e680eb03f606f439644bb8f3e1c5c1d1839f078a05047d78f35099a12ec0338d28899b2a1c6d381d315dd12ee07284eb20ea16948e684cd2a49039654a812518b503261e583d120960e841d1911b03f61694072907511823a3c39386ad20f241dc30a86290c4e12eca719009019241b23cfc717153e283c6d88127220a47a463344cb89961dde1b18f5f1f3a1f8c073811100e1171e1318bf289974b941b1829f0b7641d42658d4315fa27e465a8dcb21521de44cc8f7512da05b46db44cb9f3a0a7c1b18e29099613ac2748c83136230dc68e83110ef2069c1c6938317b516ee4ed85a489970a7c1b18d4f1612283c660877913323dd40b68dc1099625b483a84e51af5132e1b1850f0b4a1a0c0d380c3099613445d1907120f6195481642c7a0f63a3c82590091dee0b1c069956b1d911696b1a939507a1123e31e834722fe1bd419643e99d0a1aea154d30b0a3a1bec3838311055108d61f4848f029b05342d28349027308d461f8b07029a169409c8357153a37240e985bb06ae4a3a2ddcdc91ba6483c6bc84e9160e148c6328b9b13b215742ad8dbf083e166c2dd8dcf250a30f42e38187047a32fc407816d0cf33794aa045a5846a30fc09c8357029a282c2d286791b91169661f8d9f046a30fc54e813906ae05349478b07039e36fc8aa8cbf062a4e4c88f928523f6475a09ccc3f1416049c0a681390b4a16349b245a5827208d40a68c3f141616943bc83a323d516966e9920f1af237242748523160e26e44ec841b0ab632fc43b8dbf124205b47b94139829a08d461f8a9d14161ddc4b08e4d2b4a0c4cae9875d13060d443cf81390ab600fc16c85a5100e46d24c1c32d0092440a4b0c235187e282c0a687770cf321942d3923513aa29541d185db0a5e04ec20d86788eef30fc50581270eed18c631883508eef08d461f8d9f029a31944b089828573577419985dd2c8a0f0c4f5414d846a30fc4c38b9b153a36bc505812718ca04945838dd3029a367c88287771b9e08f479090311e5a03741728c0a829b0494505930b1e9e1fdc2cd8771029a072c0e98dc90572176c27a85090d221cbc1e7898b85a21ab24c3ca9d1b5e282c0938a5318c92616aee83330ef219e42ee4983960e282c4dc8779197e0e341d0899904be36fc2d8957124fe55f24b0cc65160e282c4dc8779197e0e341d1899904be28546df47778802190c195940c8573282c19993930e5a0ae465f838d0eed1fa63938346846b0d8c9728a0b1ba61fa419c84bd1736302c172904b14162e6c08381110dbe53646328235201240c48dc83170ea108d611a823d0be2373a3f4d2e51b5e044c6cf851d0eda0a7c65f476d8e3e270a247c3e90eda044c24747e386c607d44e6801c891f0d8c83c836325ca367c505848f0ce61f8a247c36325ca2c1c6cf8d4d1b5e14743f18f5f003a14ec3f987e9091e194a3f1ce2b0df635346e98dc909d641d428781a718164bc41728b9a891f374c50587492bba0e8c6bc84a709ce0fbc3f1848e92b341ac99390ff27723a3c21a906c927b181c696476d87d230fc54e8b071a9a1db41ab8b9b00c624f48208ea8927b31945cd8d4d153a374c49e8d9f02a637249838603021a584409f904126d636ba49ec063087a35e43418153218e37223f1c08b181510f6273843c8edb41e43b687e3114b163439286050c062046452832c8fc71db47158b071b3e1f8c57980f71eea4f9465f816d1b7e1ae40338dae8fc71db454e8c650fc6294c6d7476d9a9a2c1c54e8dd31b9213ac0e990750eda3eba3f1cd9f160e169c91a9393071a266465f86b90eef097c6df476da2364e520a9c4eb03a6054a399c4eb0e751b9679c8f330d623ca21f4c3e91a1516ce7f7832c8a7b5794ad745038a1e41d21f4d4b325ce29641f48ccf1a12140c66d84e716a2018c21e8ce922da0d245a88a59282a44147a5915100ea3d1a21ec3ef087a1f8c29e450387d2261c2819631080a08ac11984b12609140e1f4858f130e014c52c8ce9199e2d440318cf326161fdc3b8814f023a50541ad83130e2a0d3c1a886412ba6537a1f4cccf1a12340427583e916a2140c1b38113034e33a45e283070df60b9470b92f08a07340452d8a5902a7172c408876d02a50fa66678d091a0213ac28783e906ce41d21f4ca5b03fa3efa0cac6fd0dfe33c203ec19509da048c0ca84ed184205c455c807d18b2)) (q (ReplayFast.packedGroup 6 0x18c72c8069039a217a1a9c2c700ca00241e8819995b61b2c4ff405580ca0b1cae98009223a1a04a78835301be11c41e1824300aa4a249e88c4f01ee066202ac2bd21d60152238d11d2b1e0dec196435380120b1c03295d3299a0e7494842c786560b1a1a3cf09057a43ac24f868c858f0b1c83c42e9a84e4d1c1ec940480d3018c80a8e871d023aac0348e9a858f01943bb42bda1d643ba0d4d0e70e5d0156252868c805f1abc36191ff24060d1c17a802f1cc63a1c7258e811d563a7c0d48054848b007c72e8a6e836311c42c1406586c6019483c40e791fa23fa064c6cd0d8e272404ec4932a3901961b180e706c6002497280651c9a0cb437a811101920f441e581f12aa60deca71911d013a3b440b2cb21162a332c58940c986c6019488b80091c9a55b4088832d062e199418c92e50d961b1436791b90fc605941e28c5305d2032474189fe8193420c1ed81b080cb0d8c12283cb00ca0a7c4cc406580124b94122836307960f441a9822f0c0e460ca718329224613f40328b591ef22d9a032c363028a0ec499394e30d5e1b0c163402fa4de0af4032802f01910d4e105863f29bd0ba61748352848b002417f8363048a0ba43b5478f8dee17a43de424580121e3c12292e506c605941a9c01f078a0d4c46a8c371b0a30aa3f4c9a71326257448d88bf1dc6267a3f1d19127091e3e00486cf0c0e0d8c99344eda3fe0d1e24993cc85eb1fa473b40d39cee404c21b901880cb034c12c82f50f1e0192004c00920820d8c073800980120ec427687e31c9a574c1a38ea920f208d44618a31165a2e0c5e9814719f50d1e00484ed0fc630fc72683b1068e08d438888510fde194c2f291051cba22446f18a81188910f60258946868f1f8c61f86530bca393400484ed15b60cb469c83470dea484c00b89612106109c06180b1087a0c241e547e3aa0a13b43bbc5fb0466251a276c36309da24843bb87e31c9a12ec0f8907906c6445c72681732b921bcc37a86530ef210f43f24961803e34c46198d4d0e0e3b0a3f1c753124213b41b18653045608cc2fd86050c0e3e7425d81f1013a0ca414f85bb11821c940b987e2924300241d88709046913b611795c9062e0d8c88b84ed140923068bf9181079522c61d882348cab195485348078872480c85144ed8d0a201c392400989da0022452c39d151d22461938bde900f54bc02384a924ea55cc92280af18dd1fa6807843520251f8e3f08599095a444427f863c8fbb02bc3ee47df8bca251a3eec0bf03f51e7e1b180e68ee31a0c1fc89fe8e770d8c088832d062e445c91d873a8edb27341e6476b9f3a12ee4e684bb07911d4e1b190788e9f1bec5e1474ba20a0c4c4c140e7807a1f7403880e707a10d1e19686f50bca1d2c9098d390022005c0259203031a172c1e883cb0f460d1a3a5c32d062e445c91d81110fc6143c39dc18d034e0fe40b986648bb3492488a95d489770594b1c9314887b02dc564872909b20d1a205c3c522da27320f2ce811d56195474f40c980663be2020c113208212ea002c009187e032408981e52082102c0028041064e22c411f407786ae399c03b4041800a044c82094d7065610145de85cb1d523c0c7f5905f1d6a0a4c590400582260d5c32986150bca10f42d2810d17a2063409f92a1000a0c9c2e586f70a4a149c3bf8edf00823b442ea92032aa9175689f90d28083290c5fb8041174d172e07792548b4b16343a5440b8012044c61f80c903ca41042d285cb08160caca06858d26324d1c2ec83c30e5d172e2e5933d07b2577421345cb822641040ed45a583ca032421e84bba10612862c683272baa13642ea443d8b1a1e0a0f2c0c9114a41e20a7c7290e560e8c1ce84ba8193044c06483572082053c21e84a10d5216940f283272ba9169631486270996143c854908320323a84301860728723dac7f4909d04ae1232265c68324351286089904106ae1ca439583a107460e7425084bba22213642c385bc894317949d287e9212258c42a1850f210510f66e58a9f161236c46338b9d03a6049403191511122398a0a7c653029e10f40f2934708760f0439793192afe076a21ed3b92b02079221dd0a720be1ac485141e5847e076c28784a12435053e3298a9f1b622fd463340c982261e7c4dc80c90b7641d485484eb0b2632d487e950d1e3630120a5d319268e1ca2004c4cb029630fc0048d331a5229bc98587f70ee210ec1ab8b6703ca30dc092814f2ba60cac78c825704b63c848dc8f2c887734a4699851d07d22bcc07b876d27ca320a1f4ca6f1a6644148f48c3683cb05048408af7017e02b406081e5079e176c3a7830882a704945c3406f9b060494624400987d2052c61f843d06ae002430a95dd0156441403784bb0e9210ec5e985a5024a054a037c74908fa01bc21d85a50082054e5c381531ac5010609280408b4b2cc40a98c40899b2bdc39640419e8a12348a887df00821d4c03a8ebd1e7e3d0401b8f46891b2dcc2328b8e88772a1c53d8a8d09ce0fbca4c8465091901be5428d8316fe31246ac8d8d00c604942328f4500de3a7a004c6532ba61d2412780ab097610ec80e8bd3001231446d5823d170d0026092800888772a1c54c8a7b151a103427383ef087512ee5428d8317ea312221ec14b187e338caee80ab1a7257bc3b595d31a721d24143817308fa40b43f2877920e2) (q (ReplayFast.packedGroup 6 0x45ac07c95ef0626569404e80090226089c17e85ed1252153c37440f98626194c2949478813b0f24726800901f218fc19689790012027440883c981f2002433786170c7e0f22337c009013a03e408693050a4e57bc25f863f9cce05ca30bc0f92bdd0a9e15391ac813b002404e832d01f2393488b817312f20274004832d09771bd42a3872325d510e68478ea90872428a04ec09d001212ec2a8c5451e1112ee25d809d0012501417e44bb813a0024089940901f20af433e863f0c0e3dac0868551085612fc84184ba8aa3002408987170bf6181c04e8f090a82502407c867d1ed618fc15e95ef220a1544216911b0b7746d44ac82448aa3420c1f5847d223646d412242bd8d921b3c34682bd07a102760048c3f013a03e432982fd267a08ac48183fb0a1e0e2c0ed84c99ca212ee73387e885fb044c08c8329045612ec49a82fc8977246489584b12a96102e05a87d885fb38f41c5409d801203e404e822b0c0e0fec20285bb071602dc7288e67084e076c3f4409d85fa03e40048119021a08ac2f2809d22560f2c29384b1222a02a4444409d81f20bf4115800902320ca40868605013a102c2ec908329c623b4562440b8bca15a431590830dee12c473389750fd10bf607c800926d20bf41e4c22b06a70fec1c542fd801203e49b489d305fa046411584b122550bf600480f9023208ac2f28329021a0bf42ec863d0dee488405484b085fb45fc16683090152248a0f0c3cb03c20f4217dc65300b103e600480f90b1a194207cc009045e1a1407c41e1a8620dec15740f9865a0c5c37a9117022654bc07c82b106f61da43ee83c881f3046408982fd2ae603e487e40ed821a0ca456240e789ca13ac53c409d8012143c2c99529127101968048ef720da000c83d40558c2e3aaa026c79f2081002600490410f3e002201bceeb20a200dc829400980ca01347ec8008809b0194004805525f219d404e804d078e1b4c36b8697257a127c913404d813a01940f0835300aa039c004804d25f102769a080650012015417f82fb013a0f0434a80ec809b489c026849929b503b633a86d101da313c26491bc81db4d0c4fa409d80aa002434a800913ea51249a2406580120154076809d01da078403295d30012015417f83c70d8a445ca8389f481db0154004869503c2002402a80652ba603b41e792f90cea1b544fa91a529e20e7489a40ed83c2002402a80652ba603b497c82ff0d8a0f044fa9507189e1e1c8de40ed8cea36b41e8832d222e1b14a83840a80cb015400484bb00ca0f1c04ec69525f219d436a80ed21d602748fe40658976078402a80090cea01941e581bb057a4d7a25dc1e100120154195806507a1102e379866c80cb0c0c02483290236019407b911f268907863a983630012015497c867508163934ae491170de60c6418b81112ada199425d81f103ea078434c866b0f1a11dc2cc44bb8cea36b41e886c52a0e0662205c3630cea12ec0f881e10092041c20583cb11ca17ec34c866d1d5a1522205c6750d8a0664042820d0aa2102c33244bb86c619d41e883cd0092041c3628199010a08349a286650732102e23991fc858f44147a581471452289c6658a3480ab0b1c02a800907e3179c21e95e8858f0d8c83c800900aa572461f8677062e044418c95e90c76521c329405580aa0b1c1a9c3150092046c07b911e868f3a547508e9b006e3902178d1110c4e47f2163c29f00a903ae075952a80ab0cac02a9078833319b43378087025101560048055187e194c115822f03320f0c01782f10501066602a8c3f0c0a08bc11580090bce194c0cc86a30cda44d41e54199801203ac9a28065845e48844fa40558012019402a81990ca6574c11783cf226a00ba0ccc36507a101560049345187e0152032c36307a20d8c004934500ca194c903822b045e1f1425d406586c6102c6ed40558ca600be35189f480130194820805500ca0b1c0178009033219f497983470c2506de5858d231439066600482c7005e01541e3867d1ff50156017907900ca0b1c5768e4d001219f49e786131ce63c2499e85e90812441c24f81db048a3f1475481471e9500be03282c72ba601540178199062a445ca0583f1036e0a0c40287dc833300bc02a8065058e574c7268009050e30fc0cc83c706a617249e781cd23063b421a9c63f049d066603282c700aa574c143802f1c9a00243a5918303323b441e5932329c62c2c50e91e9162900be02a80652ba600241a9802f062a308c17d83c105060e0a2efd1b926460f3a017c02f00ca0d4c02a82c72ba6393400482870cfa4f3c12785df079e1b5419b82e90d5e17245928b35144a2d8c5ad8b0f04c6049479345c98ed6172473682591fb51dae80087ad1f991abe24990828bbf0d4c00484ed8d8a0f0439544938bf210f2238d585146a28bc5108a29146228b450f8a2b0df210de2f0831113c907360e68b1d0bc22c6a17ace6d1fd210dc7f2406980d2095c72082911d0101a67e68edb05223fda017c0090d9e0f3c1ce82c71c9a0194ae980090d9e0f3c9918353066e0d948ff86c30d92138402a828700d2184401785e909da46947688b0f17ae26dc0f24069893e05ba017d3cf277247fc36786c30d9239341d8861105ea177c2f484ed234a3b440178069039b2c8458a8b0d16162c4c37c897f14961c2a017c6cf005e28dc11e8a1c80d3) (ReplayFast.packedGroup 6 0x1407182550b2e067c3c283f91c7e17420cfc32b000a09542cb81e50192067c3c281091c7e15c20cfc005021e045c07181e50ec6393412a88c31d52441c1638fc5078e067c2a681b684ab079483c800501c6045c08a83272489079607180c9000a07943c282550b2e181c1fc8e3f132909560f280050192045c08787850a1e0a1412a806520e90a160f2800501c6181c08b9125021e393409f8603262246d20f2c00523120792111cea1044640e212dcebd1f3e3b2a12aca6f14c2332c53141e5800a032408b80e30c061c942c591250ca601dc08a832716ba159a0dec5e51231038e0719079000a038c03b832b0343183c004c5eb0011038e002810f01c6393411795ee81c700148c481e501c500c674790751fbe40b477b9009052200c2071c005022e038c0f681a1220a2814064906b1e6a0fa483a81cd037a4b1438591b510a250c43f78ef72616122c68841e58342038c99341a1800a462406486530bca001408b80e303420794328800503da03240e6910704aa34cc61b80d127d90956962870b10a21fbc4488b591a4e348468794b7179907960648723065644b20e6ca5f14da29bc5338a25296e28e20d0c0c90ca6179400280e303da420c31582f103421944392808f0c0a030e0848115064e57542ec80c3050a08720d0c6532106189c391912d064a2f8caea40e3800a03240d081ef0b2255a426787490ca2172c28980e314ae06940558c231101068600280c92312143a068cd4f1a3a13a46a140c983ca30fc06483d9284e2f8c21340c99e12079400287230b2a162c2cb930f019208bc17f911d29fa204c0b180d105110326002859503ca165c892930f021e164439195ef0c7e04fc34981cd0342181c46081e7120a032497986d106061a7c34887988193095418186c729561cbc1e291b50d8e032499f8a9684ab1b4c1e887a3079506860f280050b2a165caf7863f039a17441ee9125261e012c31d86df0d26043c09f85910b161c8c88b8ffb0342093c31783d1236a1b3c10991b505ea034c12a8470839b0cac002859517d200140f295ef0c7e13b40e6424b8d8a1caa122cb6716b6332c5ac41cd8e4616542c58597261e1a4c12285f9049e53f436a88130b92514c73581cd03463b42122c5f9049e43dc36186cf21c6204c2e4866b1cd63b440e641e59e1200142c885970b2a1c8c0f2822f048a489c745808f0bd257bcab6890f0ba1091600281e5045e5014391864b2bde091412582e9277210b498c86d501821cbc1e29315028216ea125c005021e001432581e5045e57bc882824503420f448da86cf2106084a122c00504530cac0f24213803e29bc6c28a6283cb165c2ca872329ea27fc3088077001317a400c40058012044c8208004806b177c3ee824a800b00d419581e50012154400241e5806a002403b80370009054e18a940b07363eda01bc09d006d053e51a81531661027633e85eb0c2100de33e86110bd20e2a002c09d0456053c01b80050012044c01a8357013a0d94013813f002a08a420280a51d523d2c0db83c71f8a051c122414f806e027418b803506ca002415e8652806f027401b822b006a009c00a80770ee500de04e803506ca17ac11586110e4600242a3802b2c6257a42b4847f06ae00143298ae912c2005498d8317006e1384a0392a10b9642f40a782132bbe3f9c76881e5161e2f6c5ec825b1df5053e10e85d50c7900de04e802b001200d41b2822b2c6257a42b4847f000a17ac30887230a8e0d5c3298ae912c2005498d8113004e04fc0a7824505fa00dc1e383c107d64a2c1e4845d890a222a1f5d50d0596313c18480ad0efd00de30a85c9042618acaef8fe703ca096c01b905885fb007c5b38d8516b5053e01a83650bd608ac30887230012194c18b8357094258342ee9645078607dc000c0012bbe1caa000c21d000218f2002c09d0456001417e94d7029e002401a809d02260d5c013813f045210142e581b79e06417c7f58ea91e960a4c75a81b685fb027418b80050012053c0ed933d057b150ca08414f801200142a28782800b0274015800501f3423c11f88071d51010634889e0800b02740158015006a0d941ab80090226194c57496312bd20294002856908fe0104109862b2bbe420c2e580f91da2053c74a8e8103ca3a7c72094591cd9053e937806304b63f9c52040f99da22c748c68b0a808300d41b2912d0e4600242a3809d005658c4af485690ca62ba42fb8317043a03e490194270082053a07cd0830c7a4a8485e85d481cf29b452f84e914cd027604e8009006a01dc1a9409d806a01dc004809d021a039c075c1190ee5039e004810d006a01dc1b2865302320c9c562409d865600d2002c3b1000a08d201ac0090226410401a406581ce2a4c2738a74806b00d404e8fd90012239449e95e8806b0274004803525f2151404e9227006a002404e8675260e502408982bd0232043403295cb0c7e04a49fc822b13e226e414040658226502433a9307057a1a549444035a0f2181c004811301f2441404e822f0c7e1c5c2f386530a5219dc11582f107160fac236847708ba00d41fd93070ca60bc430a86770a52179c2879083068e0bf419491b50c4203aca71806487f706fcaef89f48793309c68a8c7515a634444578d1285fb29b452f8a6714c64f7c53240f9813a002407c88e507f6241a07cc009013a)))) (q (q (ReplayFast.packedGroup 6 0x32419686f506321cec91941e586521d743a88105820e545a01ac0310192164c90c81e5006a0414329810d032104162118104806b399c01a8172820b274c4bb9140806b1a1c9bb403180021c5c0648031062656947268001006a492408281fb1b3253744a38983221107ee06480010062569401a81051f3a0c4c4a389830c6104161899141021a444a01ac0312b4a393400080c903f6366408280350a1e00c472680c903f6194c0ed810d0b8a08bc47284c883f7032401895a500023e7408281ed862634fa082c11b004207b2018c0010e2e00c401a800119c500c60828035019217940188049065208ac117936904a900c6064810500020cb437a8285222e088c01a8031022207ec21184090b8628140b941fb820a0324000832d0dea0a142f2863d042a0cb437a81fb079900c618b91170a1e05bc9098d390086541c9938030844700d41118653020a00040648119021a01649b486df04520ca44bc80ea8453194c02c936905fa0cb2111c0c902322af411183291a7d088e000832d062e03240f2842312260e2a0f2c10d0192044c56a4105806a00040f2865300b218fc01a810503ca0004114811104460ca408387810191088e32980010192445c19689130dea1bcc2e1860f07b2088a114c6530a1e05bcae98439049e007c82682f483cb000406481e5020e0444114832904be399c117817284bf12f43a842298222445c1968317045219940428081055e05ca114c32d0dea0324211822387a208568ca855c83f71c9c2ac41e58192041401a800102de28142f2863f28c6251c25e8049008648cc37b911703ca44b4af4862b09a61c8c1e5837b29c626041c68ed104bd0416089800103f604141948317021a044c01a80c907160854329899707b203aa10ac5231a050416000832d045e04120fdc0a9016607ec1e8410580020cb408680c90a4618fc3c74035806a0bfcaf7810483db0c4c3fc41eba32a157a0ddc7570c7906d60258e82820b00d401bc30301920bfc31f828e806b032401a8113006e56941899245280a578a01bc00107a200d40f880c9006e55b4147403787a207c41e581bb0192399c18a8399222e041c8ca8037020a108425f41058abe373426e85af1d5a4a244da4037a40252ac2af403580020f2c1e881bb03f602a4093800107960f440dd81fb015203248ca8035009605bc291810d2a2e2a9c2194035819200041e583d103761f748ca911b10ba145c10a94e3039e584c9938488800300048c480348003032403b8035036a03241b28077006a000406c81050b9607b401b41dd82120454193884e820b08bcac58c1c806f03241ab836506c601dc01a8001078e0364084811506560c9c3b287730dbe57a4329912d011e543401b82bd0e460c3c10e81a50c565404082855e839b17742eb80ef0d9a133c2894001800200d403b80c9036b045c8928115064e1d9c2044001806a08a408b807706c60d941ab80c90212045419583270ee61b7c3b295e90c22194c39182bd0ea2232428d800103da00d48d781ef064e0424064811506ca194c5568e45079100060da81dd078607ac8f0800110761caa000c6530002157a0dac08f0a1e194c1d883cf230e472410e862b2106073443590a1044606d49b780d0845308a478443c982120454439424ba1da00a4919419f9b0200a423f403586c60d5c064803504961a0c195819e859b427c32a903e850b0b34231424b80ee03241258285049600d41b183570192067c2fe8327228205ba142c3250c020bf20cfc60d1cf6067a125c03501920d5c1b1832b03cb183ca06819e81b30c0c147403580ee032401a8325072900de37b8623246500d601a83c100ee0d8c1b280c9064e00dcae980d9049607920c7c48d173503661b180c906ca01dc01a8327006e05bcaf48357078e574c2ef83c107d2194c8968ae90bca0af41e487230b965104a3180430a5617741c195850312006c39582d12442136c056908323d607341ee82848037395c7498ea11c823a047368e6301b2063c00d43e9a79e1b2c0cf8610806f34fc01b43dda142095c7a443c9a232545a1cdc11911510e562fd82fd8dee52ec4b542f596ce0ab45b042e990ca13444eb4035865600d2163c22b057b179412a42859cba2d9a12ad349119200b201ac0350e9200d40648255019200d41428363079e472447d860f069205ba148c62710c9097e58b8b1315422c2c12f8b0c850b0d8c01a80c906ae0a1414883650ca617940b786110e460e1a148c0c90b1a1e0cb084285a79e19f40cf8611285205ba12ac3c3246906de87d8f510a2500d603b836306ca032401a96312ba606dc0f2c18d07f2101c2e1802d01ea23ec9a441b78d060d8c03b835701924f3c0cf861107f2101c016852f01ea10ca0cfc6f10bd223ec418951682a719fc392849f0dae110436a40e381c613942758b7081c72e4c2738b6c806b038c1b1911b10ba50c41ab87dd02a6574c0b780350b9224bcaf482831da22c4c58c8b1125922c3a0a9c32700ee0324291810d0232213a071c3cf23920d8c1ab80c901c6574c0b7803502a6010c05288fb1f4d054e1b185c902de574c8e4832700ee032447d95e90c223e9c33e850f119e1bdc00b852b08fe054c89a8ed116222c4c1ca8b0e81c7032429183cf23920c9c47d86f6806f194c7848545006d03260648005021e4102064cc3f0192) (q (ReplayFast.packedGroup 6 0x19665e48ad1184a337c67b8c7319fe257c685463983a218e232aca4314f6286c45a8a948b5f07f42d7463fa4a21fea31ccabb15de581c56146319ba635ec6338db1181a2c246e0895f198118ae34586588c4749143b2462192661b7a30bc71f0e3632fa215c99b02de10ac8414603953e290c52e8a7b143629bc17384e70116376497845fda1a6461c39545ef952a286c2b893d88bbf098c1dd45d9949e2a7c5218a4914ba452c54e45d7816a02dc46c88ad131e24945058a0f0d5a3e522eac9d7246a169c06091f08b9732d41c78c5a8b5f16bc5e445bb8b760fa699a83e910dd171e95894ad1da516fe6608a9f1a1a319c6d8884d1b95027e1409135013d16ee2dd85b88b2b2c246608a9f0b2a34322ddc4850ae116e6390886f0fa211845dc838f174d16be5688cdf08661fea2cfcbc91772290c5d38ab70eea2ffa2cacc670eea3702266c52f0aaa46a43964337866e13322c9d13505aa0ebc01596408ae3293c1c78a4887d30fa4521447388e61a94335456f95c2010cad845678cf60a44338866d002e2522073d21d0e51019603280e689931c8443386e10dfa1df43fa84c88abb25e48a0447987be167a1edc6f50c5e0f6c4bd84790aea0304ae24551ab0a3b0a2a3c6f910ce3b0c3bd87f50dc21bf426441b5825206d4016453f8332021409488bd005914062b7872889e71a5428084f32b56558c39445178b7a46f2282c10d023200b41ef8a7c83ef07dc1c544fb8252137406d86f689db206c43044dd825200b4177866b0ce21a9c140443b9ca210ea26dc80912a5133e9ce942503022bca264c53b15ca361c6738c951f96363a0ddc7110df2214c424871d0e3e06ec6368897175d12c63518e6f2ba21caa250ce5d0e3a1c7c24787d71951123e38f871d03762ebc6368abf0826329a0e7c5b1039e271cae241ad8a460c9c08681190359123638e86e70a763242046c695011a1ca2244c71d055912160eb81d115f911de5dc8a43109a2fda027c1d7009d095612a843303ae2bf2238c1d90436118ea0584271f6d10ee09488e68867297412a8ad0884f02fc14195828843326c9eb8c48880b1f4c39087c90f824f5a1f5c4e91ba90fa60e88ab687b3022c84643d199363d3c65243cd83a23e02092c125153d0a4e12d90a1052621aa1e5c5090bb90f26b2281f90bb908a608c822886f70dec64743c5a49244544ef43c3815a062a1cccda100ce36c2022c38507060674022437b99be31045f380cb1af10d5e6cf85c719350d4e2f78634861f043ca2643038be606d672f81b485eb17bc31c42cd89e23122163d01f13dd0af615a81a30e490abe6ca8da109d23562148d57505610a160b68aea81a342a4068425fabd219dc31d862e84ab074c0e88d04845312c41fa412598ce04946d8422395c6323c6208d6b0eea337a10ad50123da0e12108caeb19362fcc6ac8d8d00de022c0b68eae83f7500c4e141b18ef21f944cc85b5036107de23b858683d71a9466a41e58b6255c43ed957d08ee198c3a041e18e3a1c7c65741bb8e3a1c7c65641b795d6363464d8d590cb2360a0dac46d2461054e38e8fdc8293366c7fa8dba828f36ec7838d9a820b3a447d881471e6d01365848da11b82330454f91551b9500060268000819349242ae40018002393411795ef000100c6040808529fe246a000c03100020324082822f0212281449984bd021e26541ec9232820b00c400080c90c7e16fc08280010e2d041631f80310002174406484bd021e00040648ce301b300a468140378d1626ea018c031000203641e58f5f019200dc18995a51c9a04141a8820b29be17948a08946820b03247af8e4d0626260cb0886012281036601b8e4d01b20f14117853e81b300dc01880010192036480b83132b4a39344a3898306a217949ad40d98b1a584406c93a90e4900de01880010192041401b81bb07a207dc1474037806e04160a4822f000200c40828f5f07a246540fb863f0292032438b832900920a9c460874904560b1c3298153023605bc01480f7244e1ae423f81b70e2e194c82684390911054e1a99610820b052431f8031000203241948049289604141e281530e9212f416381b5020e1e3a0dac7170ca605bc91389d682a7163427d41498062000419681492192054c1e89431056e19ec0f041538062052486480010192054c1e280d91a7224cc339415382920004018801d1a550526000832d0de61bd401880c90e2e18fc0a483d1232a15740da860f0522194a0a4c63f00020cb437980310192041416783c5061203bc1a48673127610f439189fe820b00c491a80c881b316340e6403180021c5c0188e4d045e036206fc523021a25d43c740d9abde00c201ac08508760b3450340318062036408281bb019200d40a9800107a2052497b828f0a0a037c2564149819200c406c8001020a0f2c0a481bb9cce3dfc0b94149829247da082c03701b338f401a8031000203240828001065a06d40c64035806200040648e3d006a03641e883cb03d60526393865f0b71036671e803501b20322082c329097a1e3c37b80f511f500d671e80350ca600c400080c9032212f40824035819200d400081fb02920cb402488c103ca009cae98211037618e4362869d0f85052606486f5063248cc0a481f1051d05260a486f307a20f34362848e83f70324018800103f6012411581e483f7) (ReplayFast.packedGroup 6 0x874207c25121162f2a091c74906d6057c089805d081e15d403e86590d1a048a207c74906d6057c02e8113020e0cac464807d0c2e19643a9863106de1bec439883110c2212c36b91a70e7e103c34c48c980ba230e2f384792bd10b261648c56917f385423748bd860e0bb41df882a916b0bb470b48af8e163b0c428871f0dce1fbc29c8b368cbb2df432e8b84915321cc5904297852e2e72129cba717722adc5e482531809204e1ae9224900b1b7c4d044758d2a179c4fa91fd100a11d4409489795a220ce55b82e11065222e62d8dc52c4a32d22c9c07d09fa2d542c98b20902702bc9fc95090c9a1442402d34329ea0a02368c67d1ed5172e1708bb68af701f46128d071a1a2a2c685446f80fa185c2dc925103aa172ca3742a388de0a8c2c3962e8a2f0c1c28b821f1fde0efc6768bc918e6337c68686fb05ca1c7c75943bf877e36847928cc11b961bec2bd43bf85da1b440ea84c1077e0abc27487c90df655046474517860e145a368cc0518b637144028d708b53204c5aa45179fb20fec24ad5e9089a172206bc69501ae1b44a81919701de4cac28b4437892a33fc6768c251a0e33dc6398d0519a6342c37d8436892b0dbc2d482e1092a20ca161c67d0c9a5254161483395862aec4198b06892b0b84ac287fd0df612547348db718b61fec6e24495995e329424a8cb48daf1b5c65f45a9971e2e545c3859d0b5122162cc8f0890e72e3c5cd8ab3170e2cc45a1895f16e51b5e36b8c6490d719f430893ab248d217e36b8cbe8b532e3c5bf8ab3166216a45a1412386de0dec091437990ba3fbc1bc485d8cfa53d4a7d824f06f120c60f08af515c62bbc5618b0315762c1c6da84650e061f121bcc36f05c21ff433187ff06221b5c065936106f11ffe61b8c4118ae31943e0c3ef13191b5e6df87fb1b9d198e65d8c1b195e323c65f823d08ca022c7ff87ff1db10dee33e85070c9a1b5c8e29495232e56448fa436f90462c82091c65903c2164c09182e11055048e32c81e10b260b843fe86fb2806212c390886721be1e9c3e087f502461a641bd86e30bc2198c04590d519060dbc14c459397362dfc5988b4304c61bec26945758d2a47f44fa85e70cfa164c8de85750c224d0c87493f890572bac5618abb0df65582411cba7180e2ee455b87fb17fd204e5ca8b7f15662d0c7bd86fb1cd10e5e62a8bfd072e36e214bcb9b172e2c845a18f7b052d16860f08cff19da2b4467b8c731a0a0bac37d85a0891f25fc385885b0fa2123c7614123824632fa408cdc11a1a2e746e88cc118ce1fec584480785ca201611e808b1dad1ff66c68c491b362dfc64d87fb82da58920c6d4a3031916de9ac8dc88a03140491240618002433c115823312da1dbc33e8f090c9a466ca4a869123ea1fec4ce84c7017e16dc39780610b05131e33084c70da51fee34a87a28f171e2c60247f994f62a7c51a8a9914922a543f2c68b0bc214f23eec6f912fe1c2c42986dd10910f3e3ee83ce8fc708cc11587d78bce1f820dbc1b71b3d1f162f0856c806f286c54c8a4f14922a3401b8a428f87022c6bb46e38dc60de4381870518a11ebe05f80c1074622123d6c2ef240d1e8e33b89f526864d1489a80af0e5e439c1e7479fab0a26a23ccc0bf01820e8c415478b972a371465a82e5052d06660948198817b02f4a10478582c64d0a279c5e709e50fa670a83e88f0727a45be44f3811a13cc4f893f926850f262298c1f07911ae62328fac838348d435c81c110d11e060598c308eff1a8c29f477d8d4619ec29f477b8bda1a8c904863d07c614d2091c123160e58ac6df4777997e048c54e8b070eea36fa111c22314f518de39595d10c6d1dae25887388ed32bec50c419382da064a3b3c1d5077503960728da68ec70c546278fb701821e2c415475790ce07ec3fe8c49150a360c6ca93b11b1901be37d8de100de2a123a9cc9b189233b45f98da106ae25f23a5cc0d024a374c1318f26890307840fd41af8cfe06bc887923f09011cee2788c9a8dd3277403389ce8dc311e430846cd95d64c2c57746cb961233047928c672be2370201bc31102da00da142c6fb1936366c6c18d8d1a5210341428dea8d93185c37d88611046019c6d58ca52a7e36ba31cc6830de6170c203861088ef11dc5e445ef9a162c1c65f8dbf1b3e04ac54e435d8bfa0d740734571911e1b221f4c5b907d221842b887af0c7116ee2f785b90b762bea364d3f31e7918fe2c793788b032c246bd863f181915f62c0847b29360304980857c8d5f337c67695c319a51a7e57593ff15e90de61bc8cba8d3b32ec5818dab1b7631846bb895f180d039e34a80e72b551a6665d8b031b7658ac63046638cc652646d78c5117ee032c6524379960636ac6dd8d7706f2301a0dbcd9b0bc206da338c71d0e3e31b22c3c6710cd61a9c9a144d589aa0bbc2c3465583fa195234bc34f038e1cb2346ca0b11b225bc49289bd1dc627ba269cfa910c106660cc89490ce105ee269817a8ce711c48a0866faba6118a336c94503d603122dcc86f0b723c922ebc6fb27b10c2e05480b50616175a32fc6fb0cbe2a12331cc491b3e2fcc0658c9a8cbf1bec6c68d9f00de35642328dde8cab195452e4477974e11dc6024485844607f432f84850ff515ee38f93d8832f065c02e85a30b0a223c46f83610af62834629465f95762bbc561884d15f9))) (q (ReplayFast.packedGroup 6 0x318201bc7050e0e36aa00dc0370652006a01bc01b0632020c000831702e6158c4d186f50de603ac30887230d0600dc06b87dd064e0aa42be899b036207c4035876c81af006c18c808300020c5c0b98563097500de00d832700360c640758083000205cc4d187af028625ec0c486f5062e158c98286f30c221a0c3918c3d0ef254d41d086eb133611fc01b40838036035c194868306320c5c37986f50c1a184420383f907fe18ec2e191150ca6020c0598e3924ee22ca06bc01b0652035c00d80eb04a601f4379812d0cfa18444bc8e510d1904b60a683270259053603e88a90a7a0a9a075c319062e1bcc37a82bf1fb257a412f84030ca5035e00d832900360c644bd81890de603ac03e80d70d1a22a432c89a3201619f41e5842d0c2225e442e82851061035e00d80eb12f6035c1b740eb8de619dc1ed95e881af0c6418b86f500c201f434683f512f2194c075406191ca25e4af4401b8036035c000832d03ee0184191814789e60b0a030c1f701ae006c1968173028e053402480011e120d7c2cc810700c107de0fb814d003625b4108879f077e09b6ac281fb07322fcc6cd85a31b3d08464b6832d0092179ca31821083ef05340a380d700360cb402481f7055209b41df861707d236bc0338d9e87d3185c1cc869d0b461b246cd43bf973a2c843648b7e855316643928677115214f42408d9e83ef053400d80d7065a01244bf81f704da0aa21bdc4fd1d850aa636e8ec284db0cb411581730fad07de0a6814700360cb42cc87250c0a41e20a6c0d700360cb4086804902e608ac36f88f281af053406b8147003607dc136825384a60a8e03e8617184a341c67b8c7319da0aa4685425380fa164c419825305c20a8a1afc22b1009094e03e861717e61bec12942a38c2e0a8c37d806721be31441c78ca48547365464d8c4906ae1d9a136c35f08e907de0fb826d0546164c1738d07179234341bcc5a31a150b9e3a988330df611ba151c6830bce0a8a136c1f704da33dc639822319d909b6a9a81f70b6616a418383bf117a2c22114c677049e0fec1f941f792fe07dc761871f19f231aa0fbc30703ed088e38f806683ef07dc761871f1c2e22d42e541f78e163b0c428871f0dce1fbc29d8b36829f07f4508814f1e1d053600d814701ae1b44096c3071ca20434089814d00fa185c2df847703ee11ac09641f7aa6a16bc2dd82e71c29053672881f704563f64af484010ca5035e114814d028e006c13680d700fa088a153c07d18ca342c42f8b0681af19f42f38695102613ccaf480d713e212449fc86d50502465c8a3925d262a574a136c147045222140a64229829a051c08994092a6a023403e86590b3e121432a42118d06239427d414d829a051c108822389020f3c2d04211828e123a0a6c4cb0036338c2008113021a0f1c2f388e50cee57a42c382ef097d051e00d814d000205cc1968049045608a410888c70236051c07d910a8423000408381f5003a3d7c402876d07420e8ca259590828f21140a6800102e6006c196822b04520a9c3a488c1220a266c111847f04da00de56b88a90cbe18c445880370dc6051c10842238bce19dc3d189490b0d05363a4814d0226088c055836f80fa185c346865911520dbc1e786fb10621b5c1f486310cfa0dec9f0837887d30b842ba884a879f1ff457542238cee4aac11143cb90462f22111c14d0cee041c4728111022613ea0a6c749003654d40a683cb0cfa4aac03e82230cb222a42cf93e10eee0b841f490312a1a0f3c131866315850f3e77083cf20510fa68238ee9079f119409143cb81560f1e183807d0c2e196431888a905b30bb41f4414d8cee179c00d832d00924c1c4a34139a062094416c83ce82472bd40458d6a80ef05741e5919a80370cac091814d00ee0004ae48437003619f478490cf01e61934a4a85990d2223dc263401baba6000419591070ad20a1c3ee81390c2e01bc0e983c7003625b43ab43c7a60221dc3cc41d38e96330200dd1072a6a074cae9824f0ff21a7476883c728960f04914935307ba006a2b4c32b07e1074e51a814f1bc6074a21bc32b029a57240008123220e132c4e584012a6a57a421b81390c2e1fe40e985690a791a765d38c07180a1f945f3453d8c621a742f0868b0b462e9c602853d17cd168e172868b0d6a20d441b8825102e54fc5458c1a8aeb1cfc2bf86b504c61a2c65d41d3829e2e745b98b9516422acc04581d31bae2f0a21bc56915ad0d8638f871b12ae258c65994b719150536091832b06d6044c0a68f0906c201f430b85750b1203cc21b457586560dac0898123029a3c241b094f5049e16642c98107022205842e4950f0a2f1b7c3f043618bce204caf484991dc905360a6807d0b261d4c30b86fb10ce21843fa881b0d9a11bc2bd414d86d6057caf48fd90ca60fec1ff9535029a16a42c08517117a2b420a6d5e91fb2194c1fd83ed060e25fc24a88ae82470cac3a48123000257242ba899b07e20534136c67d219e141c326826c829b574c127899b000254d488387af26020d8423f8ad70cbe053431886e3006e08444548147828e20c455b4147828e301c5dc8bf717fe2f9c2f0862a828f500cac282e50cc6098c2bf87f32616051c6288da50f8915fe3d38829053251743e143618b4616141b0857f09ae57d22bac00100ee0cac0868119260e08a436f86770bfa) (q (ReplayFast.packedGroup 6 0x365437d824085ff185c5618cb5193633046398c8303aa1bec9c84203840628d217bc0610001017e00d801d00be432416c8093a95e1a1411780610ca22ba498782a5056a0a44049927485b307c400e400580360074a578061000a01f413dc6a305e20fec9d240618c8652ba02fd0c90bda19ec3518e6f290e4aac395844500bd007600e801b00c205cc13d8061003605cc000801d0bca190c11186f7093a443213dc0010bca280411186f70fc21dbc09642239402190c4fd412dab92574a053c9f523fa190c0df866680c3006c030801d003604b416c80a70b261d4c1738c73044633da053c0a70035027e2f68f77013e09ec98180270a690b66183807d0bda1a8c258876b0c7a0b6417884431cba1c7c17b8c710c3a2eda17bce211c661ac471b42d99cba0b6438f8b4085b33974946871f0fa22c345998b3b08262a92096c01d003602ac18380a700fa17f442281410546185c3a9812d0df61a24395838d057251bc5e442b98c2e0b9499a80ec854730346608b091ba634346e0826302da0b847b2412d80fa1d4c37d81410c2e04b45e48ba704822ee2096c07d0ea61bec0a08617060e0b94a5680ed95a231cc685812d19fd029e2f686a309621dac31e864305e1007600e801b00c31ed473e8692803b006c0538061003a03b408982a285530c1c30b8b21173a2e545cd8b4315662d547bd8b6709d6098c708926885470c1c1b581fd0b7e11dc2ec820305ca09547cd4203972a2cc45a18b87109a2d520d4c50f01a23872030c01b0b1a018400d8a912bba00742f281a90e521cac31b95d10c8618f4aea8113064e1d241e341a98d12044c076801d0bfa2a444228141060e0dac2ca861703520b645e441a985ca1ad470a936682830c1c5908b9b16862acc7bd8b8f025b098c0b68f6481db006c00e807d014f00040b9864314021004a06822b01d9007600e801a80c300040b982b913090076351867723fa09a43e391108037006c101801d00c2090a041c08303520d8cac7406185fe1a04000822f219e193449792750c25007617b80a700c20a8c1018913079e006c86487af003a050409688b08327384c22a8a8a825b04b430b8685045e574c95594fb2a5e500432f808902a200dc0c985e1036e0fa462841939606064c6dd41b7862208f42f0884110861a2c3d88125067505466cd8da10d1606da096ccbb1836329464d8cc11516054498540a780c20f3c15182a90036080c09680a685ef0a8c1018001079e018400d8685045e0ce41b181392ba654bc8f285c905ee0b261e088aa814f25fc0008685045e0ce41b1870b0272574c42888572a5e1fbc41091e505920d0c2e4930b05be327c0538ca28553006c03083cf054604b44bf868525561c2c42888570fde208416482a9068732646098a8b19290b2664b930b19410a8e1e780610686018415142c589fa3972151c4fd1351099e28f8b8084070f3c030801b00fa080c13382c5054631246288c1b18b62aec61284072a2a0b22151c01b00c20f3c101807d04860b14203951503ea1a0411783db0586069c088810702c209ac15187650fda1fdc99e849f0952469c3e8892f27ae1a648188c8301a708f40694407845e53d49ee824f113e17244719572858b01f41a14267a19231e403e8037280207d437d82c5054e1a0430b822f07b653d4a7d8267049e101c60d87ff1575101e1bb8407081a2c0c6dd87c11a91103618886fb0bc2210c40f87b110064f1467f889915a1101e65d8ca5195e320c11e846507de1034806933d20210dde6478ae31aee337c3fd8d6a858b01f430b8b9b172e2cc45a18ab316aa2e3c2f0831102da0b12101c061079e006c101807d0686185c342822f07b60fcc2018c4918b62aec6338c2518821bec1bb440380fa185c1b784030df633b45758da11b2a0abc17695ea88071f4c43087c9103a469c9eb857a87eb342c6cf8d791b92374c2db874e87e724cc08881070eca58b40c8436f99361bec1b74343806e185c5cd8b9716622d0c5c38b7f0bc20c4428e86fb21a9080e1e7806100364324055807d006e185c0fa94010df6080c15382530bc20d0c6288c1b07d32aec6338c410c56315a1a1c343062208f42f08841103e1a2c3dd86ca87b70dac69c4343868632ea101c07d17362e5c598820316850f3e0f8801a86df185c65d8cbf068733042768a8a857f093c7f794e083531a0400092890106142c0d4929083e324cc06e8113045e00141b58d3480c3006c03081f1057e0d0c1b74083810600021b7c695045e179c77291fc857f006c0f8867b126608bc2f382852bd23f64329840307ee0a442e182750fc107c6030801b03e20afc191c67b050a192215fc1f100c2006c12186950b3208bc8fe84992bd10aa629d851f19390a16117962f2bd109c6499822f0bce57a47ec85670ca609d42b18339020e0daa129cd0723f21a620fac3cf19d9007600081f5003a0d8c7af83a10746129c25c85ab0bb5084637980e704e227c20f8c01b2552018411785e72bd2159c138827503e2000419c8363087907c61178fd92bd224cc0f8831901ce07de2b1865283e308bc196836b020e057c464406180c2006a0a1c143196906c60ea87b6829b075421941439a0a36dc5ca8afd02da222a096c97f271d035ead5869501070e841d184f72511018606e8113045e00141b58061065900de01b8c510e06) (ReplayFast.packedGroup 6 0x78e00a8001004e0ffc4b680051226006c90785e7064657a418182330b860bf20e0c72d2742157c1d193490275033662b91551491020e6dd8a991b362c0c8aa8dc4804f00540008005004e008c0f1824f122601c40418093054a16644228651019a03b40e08dd11ba637046068c6719822c2411e816d1259070607681c118c231942d18ba6838303b41b7812d0c2e06c434e85a305ca098c6cd8b030afe1bec42541b19b3e35e460581a98df605a62749476825b37246e28d711b6e040e232819281db185c5cb8b3116862e6c5bf8b8f031e2c8438285e10df6147c2b640cd802a0014000802303c60332011c023062e08ac038812c819b001400a8027122601c40418ad7012714ac2d895710e5a0b74356833d09ae555a041c0010cee179c39285990a5616c437b872d062e0c6408181e50ac608ccaf440718002148c0898119021a105c4274027a46a006c4998e7c803748d41d1886505ba00042d384b913e6176c25e9470802b009c00a80050036319c6608b091a1a18fc6e581b102ce05b41c88dc08037001400d8027019a1a0c2f2801500fa1a8c258948713ea1ce431e82d90e220b541d78851015a1fbc18682f726864c0caf4851b07da43cc29c85c916f9009e00a801b000a01c4686802700f901c600a801b000a009c03e86171e4a319c6608b0900e2372c9ec81b10df6059c0b68da120c23702038c015000a006c013807d173a21941a481c10126211418390d30545009e2f286a3096247f4041863c802b01c400d8005002a185c0b48c7315a22d54013939f019a334c67686fb0c7e341442484eb0e661fc49788a5d04d60902013c071002a05a4568898f0c2e006c0028cdf01da341427481a90d5e33b40f189d10c86280437d802704562f244168772835303b40388169131e005400d85e5000a1574adb8b55035209061728bc881db01c40b48b55002a006c00283490382024c42285fd060e2f2417280ec82d301c400a861700361794002816905da0be49cf8271019a0b9c1178fa707b60fb441582410e7503362f280cd06524502138c005246a0d241c690c904e10be60b482ed00e2005430b801b0bca001417c82ff13a21a141178fa7126603442ae86bb25e220d441f86fb0f721f4421042ff85da0b9c0d4c3070c2e17948a0831703c606a217cc01b000a48d41a4838d012609c630b90df0df61d4a0b4c071002a185c00d85e504e20be40b4822f1f4e57e41f684f116fd0be631f800484e30054038890d0c2e006c2f2800516e609c40b489d1045e3e9c5b3855d2b862dfa138c01b000a0d240498592802b006c2f28071000a1a8c2588865175227d48fe863d01060b6416a83af015a0c3417b801502d101c600d800500fa17b435184b10c7a17c44fa91fd010609c416c82d5075e02b418682f7002b0a049a1801500e2172217bc22f1f4e126c49742d988461a8c3b085ed1126154c37b8741046618e2138c07d0d4627d42f684b10c7a47f404195e704c209c45918b330e020c4449f928084e31a8c43286f9175227d48fe82612aaa020caf3827116522c9c5518b2503aa1c749c842718e021c2c42888590f7220548598b3b154a2cd40ea93ba8107108c3518f0c80370014041801b1e4a37446338cc116122e74686823d0e0a5894188816d1b82070492891628037006c13882b3859a0fcc1ed42718106006c00282b3184a2d54342822f04e20b342ea84028567020c00d800505660bb4342822f04e2175430b82cd080631246208c5b05a31bec51d42cd81ba194c5de42b38106006c0028b9716622d0c559838f06221a1411782710baa2e6c5ca85e10d160dd40ea8261056a0ac407082df105e0c3498982d11c01020e03e801b050a020a138c01b000a073c1384083800a073c03e82710037001400d85d500fa020c6068c6719822e7468692511ba60b842ef4083800a006c2ea807d02d2020c68383791791094e2d18c608107006c03e80050baa05a4176830705ce20cc4b888be8037006c04182531e4a37446338cc1173a3434928962684a7020c00282cd2bce0acc6398cff04a6395467642cd8106006c0b48307056631cc6838d051792309466f871f047a0b9427492f10452381a159c01b010605a4176800504a620ac0e7814303ea07840ea86fb0b71094e00e800482d30c1c5ca8b3116862acc7bd8b55071e07549898def2b7a3862041c005039e006c250401d8a46179c472855d0dee0ca4af4401b800a070400d8811000a0d240e081f50df6078491a8845071a21948458689060e00741e582e504a652b46398c2515a233fc11e816d1ec100760f08b21266a2d5200dc00500361c7c00e84e123e6006c38f86f910ca1a24958401d8b4e1efc2ed401ba46a0e3400d8cb9176e2d046389171237651b200dc1c110ca1a2400d871d0ce232a459c81691829006e37c884910a6006c85c8b9f181e0b8441c401b8df22c34a568b32800b006c00e800523ee1ed434d82430392017c1d7956d0105017e34080af05f20b5448582b3094a1b52002c01d00360bdc02f800505b2007400d94af045e0184574827b07da0b346d88da11a1a3c94928886d224d0b3617f861707b608bc1a1818d05da0904415418d99da1abc67b851d03190906120822f0d0a07541e081a702be0b346fe84048783143c0688e3124d10d0e5c3946916fd09065ca8c5b1a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x197c07385e50c86088c37b849d0115039e1889401006e03640738139028617844219241103a11945458d7a828736ac7a78a9882732a747a78dae81cf00dc6dd81b71b7d03666c68da11b3635645388d9e81af0f4452740d596fe28d47a78b868083232c0f78ff90666142428384f5008222248d7872f0d4e0c22019c0050066165c8c98ad68173311c0d58c388067009c00080330c8602e456b40cd8e5249f4395863503922622045c6f7022e006ca318534810708c40d182bd125e058c164403380662b5a03dc0010cfa1934322811502120d7a019c005004e01ec48981170452028c73f808b0002020c0198cb919622ecca5b8c888067000404180d5006610446564033819a147c01940d58dfa2eb464c8cc705e503368b8885110ae1fbc39f853907da57a43c289f50d121ad435982e5176213a45d540bb975a321464c94b71925028e2f3800101ae008c084822f2bd20c9cb198562811739fc045409f8d12568a045cb3d166e104459c40838c9a079a03dc005004e244c00d8f2b0cee1e7a038c5e10a3e119438286fb0ad9009e002810f004d00ee37d933480672ebc64394b7194d009e002836b0076045c90a802702e219f47848f2b058e1a4c2e882bf005600a400b83d3100a4104019822f18f900ce1b58e8f20124f84076828720e2538c12b8259205a465c83c8fdf0f3a0824160818b0276181c06a84b71eea3cd4835803300f500ee013800502e200ec03880050b2e0dac9cf87490d064ddc2e883f90106281402c4071800a00ec013817106d601c416385d1010616fc02c806101a2140a041c4bd01b101c6002802702e2045cac2859100e219440fd87528077001401381712b0a0dac08b80230ea6176437d803b0b2e1d2418785d10fa61dc440e821f052e15ec2dc81d71b9637146e48a8b18b500ee013800506d6045c0b880230ea61bec2ec82bf2b0a03b401d8071058e1f4c25e881d116e067c2bd81e50b72075c0a6403b800a0dac08b802702e2008c076817104d9009e0028027242a02ea013c02706d6001401d85ed0d4612c431e87610846174201dc005004e0dac2f388e5097a19dc01185d10076092c3174071a46a1e04434402786d6001401392151eb619d434a808d19b208442f9805f85de19aa013c005022e0dac01385ed0d4612c439c87610c7a0bc420c841d19b2027a013c36b002a009c0118059840616fc1b583071a4a11da01dc28506061742013c36b1c563972011c33905f5005600286771e5500160028015004600ec0e7802680774e8cab6828f06c602b44ad4027802a10fc00a80e7004e0b0c07380050046009c0898015038a00ec87e867f2746069c499822f0222041c947876509522eec15b879b0abd00ee03e81f50df6050cac28593054e0f2c051803b00b230940ea82e1294d016637d83111c8e098c26994f70d7900ee37d837d18e5009e00a800500460714073807d0286561442293a308fa01640fa85990df6090c1ae8593054e028c02f807d07960a9c33e864d2aca00ec013826300e23184620927118ad01c61bb808b1d8a3b540b6808280bf0f2c37d805f019a0c4409c8e4700e104e61e5859b13c61cb2066cc412b8630da051c07d112d01c602f86fb00e23f44612407184c60ddc0388cff03aa0b841dd407182da15aa02fcc8f195e523464140598226008e00a800500464e1c02f80590001017e00281cf0047001400a802322c201c43494023802a008cab68023000200540028059a19e0a3a011c023002a0014073807d00be312c0fe814300b20f6c03e836b108a0d742c980cd112d01661b580592ba6093a02fc0e700fa56141b58015000a211401193a308fa028c0fe81430b3204e4121835d0b26017c44b40a381ce001400a93a308fa01f41b5802310ca48d42d3886921161efc05681e501461a04091890b0d8e176a091d5d30549028e03e884506ba028c07682a70796098c8148f671dc240bc2b2812283cb323c65d8b43183632bc65f823d08ca401a073c01501ce56ac34a82d513e9008e00a8005069201c4450802280e3004405480b3016a1b647ad956d2b76466c03e836b075e263c4b78955104e22b2011c015000a148c01187b50d36554c4e991410c7a0c5c211838a804700140388022829b316c6e28d711b6e3724602823d08ca098c7f94023802a502401140cd83fa05347aa8f971be605b41b883731b7e4e0c5ff405998e632ec5a18c1b1586075463b4023800a0d241b58523187a0054011819f00b203320f1c219054904e66398c8f158632bc65f81d50d71016602c8a050bf21572066c07d028656141b5884506ba009c02f88971565017e0fe814d1eaa3e5c6f9816d06e24f6467f402780fa31cc5dc8b4315860b843314023811a039cad5869500be090a00ac0150002009c9cf8022810708f46dd4023804e0054002891301060d8c3bc83a100020e8c27780cd0d060ffc01181e313fe08cc33285e927120f842348be100d701ac22940cdabce024a041c015000a244c00d81390002009c907896d108a078cac280831cba0132041d5850002483c1d88ad7046a0794041868b0bc2033457a8ab315762bac28f83110e0a08f437d8840819b09ac37d8271019a3f5c54540cd819a316a138cb95146a45545c7426b98922dfc6c6823d151605b433c881c83cb32ec5a18c1b193632bc54583fd1039) (ReplayFast.packedGroup 6 0x4b3c32940eb971e2e1c2ce8b9481af0c1c5598b55170e2e547bd81d513ed01ae0358d071a1a309467b8cff1a0a08f4172859d200501ae802946d1aaa0a5201bc22b078a12fc3c6806b006d017e002805f01ae0c54073c685045e17940f894630dc1035e02f806f800a0c542f2806f0dee25cc5ae83352bd2118a037c00518f60c542f2822b0dee01bc053c6a30e72029c13d406fa816109c85e405f800a01bc02f80d702261a040838111062a08bc31086e081af01bc02f8005046e04447338107005a028e342822f0eca18841fb810a80bf01bc0898005062a0764051805f08c60834a7a405f800a0c540ec806f0222041c0518e670cea1a5413f812900be00b2068cc07047a2e9a05cd46d07722adc0ea8c04814701bc0028315060e0764089953504c206fc05180bb01ae02e410f832b01a1035e5688cdf1a0e34346128807179103468028e151c2e1c848668797180e42ac5d340b9800a01bc089831503b2098405180bb037e0c1c05c8463013e09e480280710df6511486f838d0ec501c66c680711ab102e608881071cce09fc05c802c81772c845bf8ab3171e2dcc7bd86fb0e3a0f62051c31503b206fc1308111020e044c1838e6700fa09fc01680a301720cac10f897f060e034437c870b10a2214c3d280bb19fa33745678153178d02ee37c80ba81a325fc37c870b10a2215c429879501a2553c1cb40d18df222d442440b99cce041c0888129222e058415d86530cee0fdc30840a39cce01f413f802d12fe098405c80d11fb2087c91383ed014503464bf807d0ca60fdcaf4821f25721e943f780cf215a44ec14d40cf962a4c2c58940cd9c46437a04fc07d1a0e027c68640bba8ea033c5e040a3814602e65a58489169d028e385865d10a21e943f790ad162a449c589409f9a1630940c98cdf1a16119467f408b870a020e3c3872c80f7179c34a81c323f901be002836b222e08bc002836b222e0c540ec820d0092118c2f389470a521bda02cc6e505ca2b2c8218ee90916412200ac01504ce231200acaab144e09945a44005800a25b400a40278bce12fc07586f6800b0014087802680af143c068905905da090201bc6a70d4a0312019c31719e9009e00280150b16194400a8005004e00cc2d88e6f010500ce00280150b16022c01381171e1200cc01b8617015601642fe81d3000228040b985e504461f84115864303420fb439d802b0ba23d2c81f80e51fda0d5c131889117ce1fbc1984037804e00cc00281170bca00542c58f09011605c400081730446190c50085fd0fc21bdc115851b03420fb401b8f4b207e1c44428885710b20b141b087ef0e7e205429c80bb00ae02e462140578df21c04540884304c6195c5f88bed0fd62f7201bc3330d5500ce33b86a3290e029c8888268804f027c02b8005002a162c392817702e600cc03d81170cee253c041813b00de028c01380d70c2e039c18880cd006e1f4c0768d7702d23742076c81d0f6208f419d812515163fb2066c03718b637146ca8dc91b4e14740db40a396622d0c5bf8b97170e2e6c188851d09f1027e02b8173000a00542c58725006601ec33b809f06c213f204fc005002a162c39286771352020e6ba85b102f5015e019805700b3001400a858b1e1222e402c4057800a005403c807c806702ac00ac005021e00148c48014804f027c5dc4015800a009c00a803300ad01c66248da11b36040c6cf405780021a143288933021208bc19c8061010500ce00a8027000a000449980610452028a00ac03300ae0014013801502e6045c000807b00e2179411186f70a3603347698be7180a2ffc6058465240a50cc2cd8bf7083e0702066c005004e05cc0008033002a045c02b807b00e2190c2f28223019a13fc2fe80ed1ba635ec6608dc104c6119481b40ed804e00040198015000a05cc08b805700f601c42f28643019a088c37b851b0d12078407682e5023e20d435b89c3055d047e41287d30df61b6c6cf83570cb503b65a18b7f031e2e6c37d92e080e303b40388ba701cf319c1298c6480e303b403880d7981a1a74605407183c2027c09f80d71ba636846e880711af5035e0f0812d03620b942d18d7705a2366a04fccc11976168c65f4057811a009c000809f0c8600540198005022e078407380571882316c6248ba70352319a02bc033002a001408b8057181a2f9c5f98c0517fe0ff4198409fa44e3f641fb87851295015e09c831100660054002802702e6045c073822903c204fc06b86fb0a3e027c54f8dd1047a1c140a681eb02c6050c0d9833b2c0a048408f838d0e5a1cac466859b0d121a9c0628841018e178c1fe8793103a097430f822100ae2d320b1c1eb05be0ff43d89605071a1cac466942f10e905366e58db1024a16747908af72035027e01981e1002a001408b822901ce035c17286fb02720c4401985e725361c8c0f0809e82870ff43d8409f9096218439f91a7013e1ad206bc2af1b42366c06b82e5047a381c706944b26a504fe6e08d6b1b1a06a46db413980660054002811701ce33046478cb5193632bc5dc82e509d21aec1fe883481cf07845bf8ff5171d035e15794771b41022e084813e802b00147958685004e001408b8001006601042cd808b1882312462b80151e163192045c0050b223c240028033004e00044658c31022e01042cd80d701aa2bdc0f08015297e)) (q (ReplayFast.packedGroup 6 0x1ac4df803280d7086c8fb869b189a18f2019c005062a005402b89a51b7a028c9438fb7070a020c14f80330506086428d804102c205640af821b005601c43938c4d062a4a1c7db8385071a0a0c10d8973037e399ca79867d29ea4bb440583ed0daa0b7c03e8973288a01ac34f808919a630940698d068113270c86f8d9503aa37f2038c7290abe53cc3c84057802a001418a808906fe015c29585b10b061bdc3348b8880af001404483a7071a020c14f8033060e005402081bf013a1c9c051807d22420a0ca2289730436313402b815f02c218f472c9251020601bc04f932900e1028e0418015000a0c54733827f07261e2204ec089071a0014041829f00660c1c00a8041037e027403e912112e6015c0b085c8813b001418a8015072609fc0418e67013a1bc408886c0813b001400a808322de0102044ca830009020e00283151cce020c3ad838906d6445c02481d901ee231c292878e81070054002831500820dac88f839d07024e4a020c3151cce445c024820d0eba1bdc3c785e7126100ce00a8005062a399c91a85a7075200cc04181110156010421883890b4e48d4432827704e6022419e924913ae18b4360408991c21562041c033002a0014733801b06920f6a019c015000a399c00d8865062a02ac01981c50d2a19ca019c005002a48d41d485a7062a00cc1c48041a17a4e642ad4033800a005491a83a9062a36cc733801b0b4e21941bf91390dee00cc0209519097219b429b85db2246106c0ad9116808300540028e67062a0d2400d886522721bdc01980530b1e1c8c91a837f037e098418385a70082577435185370dde01f4891940b0bb602ec98780e9225a0aea020c015000a399c029858f0e460d2432992d880670dac25e4015800a0c5400a92ff073a00cc0ba8d6500821ea479582a1235d01060028315002a00cc1ce8d6502ea1ea40028315002a00cc1ce817525fe00047338591008246bc2d582cb101900ce002801500660e7418a808b0ca101ee18a911f07ae3eda019c005114a005600283151cce00540198bf902fa0e2410780490fc21f6c8a486bf0cd2436c1ea405d98162f24606871b28dd00de36180f10cc100ce00283151cce0054019876f046608bc01b88a280af2e6c5bf8ab316aa2e5438d85d6806f001418a8e67002a1f8c019c005002a424c18a8e67222e25cc1b5815f02c2041c088805d0dbe00cc22f86850ade1d94a45829100fa06fc139844b005a18ec2b1933d014600dc2e483010d8a1b3c2da84de806f2dcc5bf8ab316aa2e545b384e50df64d32019c0051cce445c1b58111020e1b7c00a815f00ba05844b9831500661a4c784867d1ce6162405294f51dca3cc402b807d006e1724a2086c500ce01a47f38f870b6e342a033cc0b17ee279c5f940578d2a14fa019c0051cce445c1b58111020e1b7c0b08973062a0c1c019807d00ae1a0c08180372c3a17240df8383071a019c039d00500de3432033ce211c3e437c0c64057800a399c18a911706d6041c08886df006601f4183801502be01740b08973014a160401b8059037e0e0c1c683a704a2015c321806680df401412040678eaa302c5e4871b200a033202cc3070b9100de5cd871b006d00ce7ec95e907f64c5c05381f6802b001418a801517f208bc01992150cfa01ec82a4033802a46240028315002a2fe41178115006631ec733810900321b7c02c80a70dee023c24e86051e5501660028e67062a005408a81090dbe00cc00c8bf90656045c087822f18f6087c0ba8059011e19dc23987ad0b7a482c183826118ba0314033805f29c63cd40748acb024a515c0724067860e25fc03394e320f247940ae8073089e1134223906b1f5e3cd477b907720ea41b42a5848b0b823572033c0cf05d623145a44059800a0c5400a8bf9065605d49058117021e08bc1838115006631ec7338f2b0cee1814304807d288a502c0cd806707060e341d3803b013e4134802807323363ff479484b90162034409286ad00b100ee5908b7f173a00ec5aa40678506448405782d723361cbc826859b01aa2cc202fcb7316fe2e745c78b9501d61bec38e8862806f2dfc0338b86802b017c0028015281200dc22f83da806f001400a805f0cfe1c94a048e79062a07640df803700fa5114231866f2802083404e911707da12a40af816100d617248cb95031f6e16f41c2838d00de2b4467b8cff1a0a167448f406f81721f243e787ef102a15cc3668d8d1b06119c6ca406ba6c62dfa01bc005002a017ca0483150d2a179c3c69350802b001418a801501ce01ba00ac05f000a0c540ec82b3020608342319101002a500401b8cff138a33b201bc05f05660054002831503b2040c106846304fa0cac024821f060e1a0c3a481bf04c2399c01b81070cca06441fc878d08da194c3928083071a0ea4aca91910e4e13bc1f184ad01124ff406b900500d603447fe4037860e44140a790052095005602f800505660c540ec8103041a118c880821f04c225fc00a82eb0e1621443d287ef0a762efc675947516910056002805f05660c540ec8103041a118c4bf8749220209f419580490d06399c00a81070cca06441fc86530e4a020c1d484ef006d020e0418c4e819f1c2c42887a50fde033c8568b7d1e0e2e3200ac30703fa51ac8258faf002a0bb43b441038d06399c88b836b020e04440c886df01db) (q (ReplayFast.packedGroup 6 0x21bc48a8ec2807b5614a9a8ad7009a17bc0a486550b5e1a2c12a805b007901feac286f90992154203dc03d179101ae00a801d07e101a6a3d84cd06a900f65ff8bb917e6029c521401b823e4e2a00ac0050036399c18988d30a9e0e94a1280fd06aa091c1c5834f0656508c124801501a60a0a010c6291d45006e002801b00420124195803d037a251a01ec32b00921a84189810d281253a434b80770fb2082c1d684d523ee153c88a89170b790086002801b0d420c4c03f95d3004209348ce87b48043006c9e7803d003601fc01080692a2a001434082432ba6393418980f307e241047c6812311c64f74158811b012e469493a82df01ea420c1aa838d00d634f45378c8315be350c8aa8d2880d74e040ca8cc90e1e3312034c3f10d02048c4718290807b008403f95d3000a006c18980ad007a03cc33f80051c9a07f4350831320823e3403d91972a1e503c18280ef243216240388729006e076ca8d8244807b0014189803d037a234201ec01b0cfa01fc01080050626574c0568e4d03fa266c3508f090b32408403593e9007a184c326904100f60b7c18280ef0d8a10ac394801f0426166c72e86af2766350a01ed5ff009610f492280d1023605fc27b402180364f3c00d800520161a8443e807f1c9a0c4c9868355071a0d4473c81971336443437b85e70246038401e811b0042031428695352b0a19f406886130c9a410421582450b92451c0348d3d19062b7c6698d29025629ba068c5f9248a4bcc91491f4814f04ac55b403daa6a561433e930d002200f402580c50c261434326842b048a17244d991470b3601a42f78d3d1a3a3c2c69440698b920b7c053938100d24284528407f8036502403f40378d8a00da03fc01b000a0c4c03b84d50232043478485410a8a1bdc5e880d080ef04640868f5b0cea04a4475401b80ee01fc00d80bf80921f7a00dc07700fe006c04fc683017d006e03f807701a6006c0028e4d00fe01dc18983072a6a434406a85ed013e1bda00dc07f00ee006c069c685017f179421e8610815b0a0489a80ac80ff01dc002831300fe0124195811b130603ec78e407f80ee574c00283131c9a034c03f8687124e0a1405c80e50de210bc05f82b501ea025c06ec35507560c3203fc0772ba6595c0028e4d060e034c03b95d3133601fc143874900f6479401e90412bb21a0c1ff919b00ea02c425a407f81a6001403b899b062601fc8868d9281a701dcae980d301ba0934b0c80af2859037600280d300ee574c18983f101ca0372073c68505610396a778289015b02b41aa40e1aba60a9406ec6851299034e03b95d32cae006ea9a80051c9a0c1c03b8313003603ec07a835525f6034c06aced115b2019a069c01b0bce518a00dc00500ee046c025803d1c9a0c1cae9899b01ae0a1c03d887d0156060c2e4801a80bb0a8c15c805c819b021404080a9016a583a05fc687062610bc15a873501c20c3405f83ab244501de0448076815b02fc9864089823204340028313059a188411780dd0eca57e45634077800a57bc03b81fd021a0c4c06680890a9e51e42f285250a86035c056832b097e2344059803f027a46d444a8887114e21fc44e8ee3111902b6086800506260334044854f28f2150c06b8525108a1794a9a95ef0c1e190c2fe80ac819b4d2cb1889750eb1022608c810d000a0c4c044843b09a9022608680050626034c37b852701120cac25f840b11a1022608680050626034c37b852716ba035c06685fd247604f416d8341043a02241c540d3823204340694077800a0c4c06a854f0b1a02ac08c810d28f22d7406b807704761a0c9df4077821a001418980d50a9e02aca3c8b5d01ae146c08c858d00ee57bc43e874d0b3604f4072940d065612fc054868d03f21be40828895114e435c44e40e5aa6a0014086831301aa153c055947916ba035c2fe88452bde190c2d280ac80ef01dc82040d58e9200142c695ef10fa1d342d5831313be043409e80ab023203543788b5d0a4e035c16d83ab01ca0cac8be88d081cb226c2c6892b0ca639741e4868d0971035e47284bf2bd1035600283130dee034e2f380d181121b7a067c75505762372066c0bf075a22aa05dc021004a14d205cc68301da1832056c3072b0a3b4472e8141181a290c55b8be717922f6c03783cc814f0ab45ea40a582a2367a051c5710bb5027e73784451ca50276378831311a2566c1264089ab0a020e72e868c80fb071c1aa407b83fa172450881651f0e3e641468fa080e3015c2de8305016e1bb2035c6950a01015e0569450808b565ca4e404183fa28447e24033a9be1caa00dd5851cba050200ac5ed13da224a002c033021e0014019831500361d6c5fc836b0212005473384bd0f1d006e00d8033000a399c00a811504e61d7418a801924920424919401b8066005400283151cce01041b5801b073a023c022872a8067005400283151cce00cc02b852b0b624e4c0358389030201c44df855924921312038c3151cce0daca8091170ac249243de406b800a005402b85b10a5600cc18a8e6704e601ac2ac92490f1101ae18a86f7042a442202bc005062a07640198015000a0c54733827300ae1e242f494ba80af0014019807b18bd00ce00a8005062a399c04180330712015c2958181137e1e3c88b4057800a0c540ec80338106005400281bf0082015c6de80a30506) (ReplayFast.packedGroup 6 0xc4c00a8359003608bc196401b800a00547ce800d0d420d64189804904661f64115813106a2006c28b80a92a1e280c03694e3121a361447c401b80360014189800d009208ac119801506b21a843ec8131003a0f141a8867d02663e740388729022600cc0ab87250b32051c017802329c6543c3628190805f08fc3619082804756142a38b6680370014189801506b2003435080490fb20d44098867d0226055c9558033003619347ac401b801a19f402490c72a6a0014189801502260d6435087d902624aac019835102ae055408e822b046600741e28f9d0266008c00d830513664f9c2cd908315ae35246418d331a7a2b7c381831e804717ec36f85e901f21fa200dd00b0cfa1bdc74580bb006e58fc062400d800a0c4c0118015001a45cc7ce813500360d64a3c95a1007e186cadd9016803721942d388da801b008c00280151f3a0124006801b044e08b408981070e7a1df40428025016a4e6c4b387230d0e15f428d80448037012402690d1000a008c1238015001a044c18994790466112c017851b003501360028313002a008c02687390092003408994790a36006c3b7404d800a00540118049001a044c1899479045608cc302851b0ede14cc3bf801b92ce0112006c049045e0014189801506b204cc0c3804900463e7402690d1049200fc02e8113020e0144017801b0066146c88680bb0d0649241a995350d121aa4062800d10f6017a006c30703e60034078405d8092013401f80050046092400a8f9d060e0c4c1ac81330c4a18a437b81130176181402e872b0e520d2c02b81fe80bf561428789c321062b5c694405dabba431c3928729018a54d42e785cd01e101360118015000a0c4c0898051221a492402682f480a30c4ca3c404d80460014189801506b20d441a6813102261dec0ab804907564d0c7ce830724924e9432186890e4e0134a7182a906f61bfc5ba8ce51705013600280151f3a0d641898133030e01241a683ab2686044c011835102621dec0aa85db001b1384006401b8bca00cc305400dab0a0c1c006814100360a8a006c6f90019011637489c31d861bfc4e0400d801a3b0a011c005002a0d64af68022801b4ac40064023804601248be822b2ca9008e0028313002a0d641a88157022204c401180ab009208ac1e2804520f1007633b801c808b08ac00283130bf6194c30387e108a602a405b85150b1238fa011c005002a3e741ac8023060e0c4c1a881570222044c099813103060d341d5804904564d0c01983c5008a41349138457047e050427e8b45161e2d9466b86f92959011600a8111000a0d640988313009208ac1e281130066008c1a683ab2686087c1a881570266060c7ce85fb0ca6181437b8453003a02ec25c84ef0089012600295a100290116ac2830715ae017c05283f50b420a8c17686fb0f16171c34592f109d235da019c60108f1007647284dc802b00740028e67284a005418980f7008a0e6c2678033068a0f5c0c2950b0b62235a019c01d000a509400a8313074a00ca022d423284a0e94189935d00670d549cc85b1279500760028015003a00cc18985e51a7e251c21e8233281a18a4aac923a8067005400e8033017e07b4002404196d2536201ec081019d00ce00e8015000a0c4c69f80d3002a0014189801d28f214ac29781890be234fc9e78e4d0c2a0cbcae983f10236027c82082870022010c43c8069071a0eb41d580c5018e561418381bb028201ec301805d054601bc71d8e071c0a018c028401d80660074ae996568067007400a8005062645042918217008a00ca00ec015000a0c4c00e93a3007a0cac1a68351073e04dc4c191411142148c1a4940900ee11f411781fd065601243c795350152543c30085fb233641345088ecd11e100f600a801d2746001435082e3007a0104ae98289009a1a0415a80e701020c02026c041133600f40028e4d002a00749d1867d009a03cc8ae9041085201ac0fe923b00fe39cca47952712d101fe9d1899b085219f417184930c225544a9391c902361cac0088043006d01ae4cd81af092621aa026c041133600f400a8005003a0b8c98093a308f601347848eef0b31013600286a12ba60a24726801510ca48d42d3923b095e01348848e72809b19f44cd864d107605bca738560808300f400e80150a4604640f180410d0258241484041800a005401e88a12b0a04640868313228258c404186de807b001400a801d06260e4c7ad83f1062645042fa838a803b007411780412ba600f400e80051c9a033400a83130d0a024c422804d017201fc03582b50132025c36f813701b901feae98313125e039c04c94ef123a1b7a026c6852ba601344a6806ba9de0b2cacc404daba624bc073942d29de0eda020c089003900f60028e4d003a033491d8015035a0fc200ec015000a0c4caf78307007a0124195834d06a20eac09b89832282148c1a480df0f1e00742fd8601015202dc8cd85150d5a413421c845b19ae41f201ec01500d6024c035804d000a57bc00a80a300fe0104aec803c80830c1c82082bb008101fe0358015000a57bc051804d108a574c143899b0ca600f405c83ff0de2389403f91e500ea12b203fc3070b9201fc0a040a38b4e0ba4051404d80d60014af780150626450445085230692043408c96310bd617a4ad6958503c607f4016830b016a22ec37c88ab071a)))) (q (q (ReplayFast.packedGroup 6 0x15241f6868f0922172407881cb0042078401d40218e2251cc42d87d10f0500460038015000a003408783130022042408a87450e7a1d4412394e90656254441e84e3108e461c03e4011803600340039215000a049c2cb80150c2a043c189832f0212045c08a87450ea211e428d80db221a06d475c92491cbe5614010832b29d21a0c9cf803f095612ccb1d8095027a004487c8023138639741ab40239d0240cc81a8f27207a10d40974021801a001c0848117002a001418987450d061b82003c005002a00340038109022a0c4c08b801380c2188a008c13d25ea46d2003c01b002a0014006810f2bde00442c58109289a001c006858b002a001418981151559001e189811528f2179428b85310ede091c2e895fd107a0c74003864305e2030a008c0052bde006c00a800d021e004c05480b72a1e513439180110d36008c3694011800a003408b80130042043c00880a92336006caf7950f016e005428a8025065601440138ba90e52519401885532105009e00a8013002200940028051001a043c00d95ef065602a405b8515022e0084a2687232336009c319862908b24b62013c005001a043c00880a9233657bca878015062617c41a894650062155c84140258026006c0028313001a045c010810f2bde51343918011002a51e42f2861126aa39ea010c005002a0c4c05d94788027004c00ec1090019004e00280150626004c6a9800d022e1d1400c82470626354c25f85f12bfa519406b85fc80270014af7801b002a0034087801d0d421ed48fb869b075a015c03885bd04021c8c26c8f8b063a062c00980290142186200ec0050626003408b801b021e005408481150e8a1d4423c851b01b614d475c9249004a0caca74801d007e56140108c63004d0086ac28021004f143c4e18e5d00790096002831324920054196955b000a57bc183800d022e005435193d12b0a009c01b89c306ae409200dc015000a0034087859110aa006c1d284510e561a8c328831a803700540068f2b0b2200140878313022a045c2f289170e92518c012822b0c12181400d88cf0152466c8d1838680371a14a3c95dd10aa006a012c00d1e5619dc00286850bfa0c4c00a85e528c651e419695fd004a190c539940d10122d7491a83410be10096006800506263cac34280150bca1d2408a946328f2245c08b95dd10aa16441c3801b8156220405d81df12820da200ac0050626005400d83a528464d74195834c8037006c8c4800c80370014189801500361a843ec832b069a0e7c0068115022e04246a2810f045e00b4054950f1406466c01292f3209a1384441890111ea37544744025800a003408780a923360c4c00a86a10fb20d341cf822f2a1e009411594e92746181c32687a10a22420c018401b80360054002800d021e0c4c11795ef060e00bc084832b005a021c05480b5016e1f64356851506a253a439485550dee17ec01a402d865608ac18985c50f1e53a4ac9802c805f0054115800d000a0c4c00d810f0b223cac43e85ff0dee0cac617802da61a027200dc005001a043c189802d1cce508c00d88d2805b0054006800506260454117822b0212007200ac005001a043c1898015284a508c469819d08a200b40478243000a0c4c00680152846043c4698451005a31741d288aa805b399c00dc27f0726006200ac015001a001418981150212045c726810f183a18843b289330d0a1bdc1f683df1e56146c016801b0ca602e42248033005e185c9b18a85055e36546768e3127ed00f61578d8d1ab251846cf402f800a0c4c0068015183a045408486210d0a1d941ef81170036194c22480b91e561bdc28d83ed28e600bc72e4033ac6658f413a86a5056a0aac158401ba42a1eaa00ac0150066006c0069215000a045408481171c9a043c33e803d18320b1c36f401b801a006c08b8ad8807b19f4a7994650c2100de0398f7a806700147268307002a006c0068313022e0cb408780330b1651340ee851b0a562b6430b83bf00ce0e644e1806f150a3654a888cec8067001472680150036003408a8109021e561401986df1cba0b1a019c0b9001a00141898117002a006c37b851b2b0a3934087802713862a146ca8da11b3635646cf8ced03ae1a2c05e401b801a006c90a92f90b16023200dc00d00f2006a017c71f1c66331c64c40278e2221443f78e5d0e3e123200dc00506263934183801b0726003408a8109022e19dc2f388e52bd2009c05c8199158e146c9ae802f03c23f6424a89c316fd00be33b800506260054726801b0726003408485e701720454472819926ba045c013851b2bd22b1c196810f1fb257a41f685e7060e51cc24a8711144e2d245bc81d7005d006e00680050626042408b88c2802b003479585910cfa19dc6178005001a3cac33b85fd1c9a19f4183887d0b220c4c08a8109065a045c087813d05b60eac1a0944f09b6006c4a18014805f216c3e888510fde22443c1401b815202ec8cd86f70bee00f200ac005001a3cac33e8677062621f4084810f027a0b6c1d586ad0e52166c19681dd0a3600347958677000a0c4c08a867d10fa0424087813d05b60eac2fe832d0682513c26d95852312045c72681bb03f60362006c005002a0d640068e67074a509488b939d284642140c0820b02221cf49ae400d801a10fc00d40238c8e493a00dc015000a0a74006843f000a) (q (ReplayFast.packedGroup 6 0xb4008803311da007c5a2803906921c4c2d3803f10ca2d64320802f003a1a2437d94ad2bd24a84022800f161d00e601c8004807b1c54002403380022d1410f8aa9045e2c3c016801100961184019803d0f921a243d289f504c242b2025c001168a0744024c013144900f600290970079011e008816b168900be394802f0039011638b85a7246a0114014c04723520404014883b0ab1011e2af8ecf0c4e3f8a022d0bf25ca21a2021d24321ca0f9430840418bce1bd418c825e807f163c029403b8e260012004c009209d00d61c6872d0e56166c344915f07661ada00ec5db22da004c3898717000600742ac855f0a5e4782016c96500090076016883b0e2e00a4296855b02b606e419f813a802300144d6801d19020c5400886410e3217941ad8031297645049a482fd03221024a0640118e2e351c5b2835b06ce00c461a840f047a004439687290e2600d411791ed11f6157c2208fa6806b00046688b6517b20c1c170900080232d941ad836714da00c40008cd1003a32044d6859b0b4e35040088bd905c24eca008c71306b600c41b38a3f062a08bc328801123da1e1c47d8389228252ec7d382730032124a008c011115500761b6800116ca33440208add22da30d41c7803f1a82004c53681d1006a2f6417083bd0f921f2c3dc87b301964f146a58d47003a00ea01ac00119a22d9411786510d0a16141698034807f0004668804122da30d41c78b6515ba075402183b917b21f2c11786850f660b4c01f4043800233445b282e12c52425c6a34041935a00ec6188d41008619440208bd88087000466889ad007630c46a08b650e4601045ec822f179e0b4c61a8d472c524f1416f87b1040e0ac2020c00119a2045c69386fb16ca007c39094c10e8629b48b68367186a1c6401fd3c51a8d00ee002803700730d6c01840378e2e0012008d15b002100c61b38002805b189c9a3402791f6506a012c64f000700041b5871300020dac32080030002399c05980b5075e009447288aa804b00044b2836a80433ed47dc84351cc50036025832723124912001c00106d6052c20787130c9600dc193832b208257a400191890212045400487650c221bdc1838723001a023c287802c801b146c0008307022a045c82080ab0faa036c2cd85ab001a4bbc28980af050617247688b11163e00fc58e400d80020c1c820814b06d2420c2ee8a3f092e50c42fe8ed0800700dc19595e9064e00041b587130c960cdc01080030a1e58ec34186110e4a12942c48beb24d60adc2388038800757a482087130c96103c0a580012106009cae980250d0a00c40068a3f0006010cab988c70075000e841800103fa57a449782df061a02c44c5800300ca284c53384c114a100c6ae9899b20821c4c0188043012e231c01d830d044a0b3c395403ba106007c0fe82b10b9200b4137959914222aa45a28b5f071a37f49ec4031895a4fec25a402583fa0092013c00103fa57a48208bd1004b0c1c01285c914210096183803a804300dc19595e9064e00041b587130c960cdc05587490042138401893d5004e266c88686f70bee43a401240278e26192caf4802701563edc3a49041081e00042c68bd10a0a4c143ea81cd289e146c2cd85fd189e0e3402085c9143a288c5b58a328083172412d8293162226bc58f803f962e29c458d403b9cb200f2010c74900020dac01b832b2bd2103c055945f20820c9c389864b0296420c010858d17a2583428293050bba0c1c24b859b289e146c0e593f304c200f4455838d007633446678cc9199a29c4661403b85c20ed43e487a5053200ec68d8adc80770b8400f803b266a1f9c68c84871c350086000836b081e052c820803721061d2419595e90156517c389864b064e0cdc4cd95d3221a1bdc2fb872500420c1c23185fd2a6a3b4424b4021aba61d24055832b2bd20c9c000800d011600843af888f0a3224ba010d041210657a400085db0b361c9c0108003008655cc2e4845d16ad000e841803f07ba2aa400181d1168900fe73b8e9b00aa0d1a016c5c9210600b4512403d99ae00ca01dc9fd0f921f2c3e68801102e1cfc5d08a8b1a2e34dc7ab8d2e804329ac5348a6314ca29b40108a5e8073571402b90f8806f00041b587130bf2181c193804b158e518cb189189023500d656e8d47186a32043fd8d3a80672d945a2805b161d00c658085d30fa90096a998024805f1344012402d96be2c945a28b35109a2d6a013c0c10b5a009694c872880472df45c68ab116a604ac5a040039cc63f1c7c88ecb00063ee2006c00d19c100862908a70803b1a8c432401b862603fa00ad16d0009004e9738004802315dc396400d80860032007cae1008e56c2006c291285a02bc14440078e1200160028313001a005400d80071cce5094a118179001e04541398751158a00e4009400f874a23bc047400780360014006810f000e165c007944d21fa57ba007c00d000e165c90a8015000a0c4c09380110136042408a87510042003c2a68239003a0694165830d155a0f0a010c1090626089c00c87371d721c3200ec09b0b2e003c2a68239034a0b2c9b68fb31d8215e45ae4011801a00140938015062600446a9801d022a1d1400c87510b8a146c0028015048e003400385970626007408a8aad022e4854183810f12a220f4020863d0e62211c9cf8425071a0eb4af492172082) (ReplayFast.packedGroup 4 0x2d4c0128ab1000e004400a8b9316fa002c5b8868322ba2df400e8b53003e28cc00a8b93004a2ac40ea8b8d00463c1c1f387f71f6e1f449498c4e801724441f7800a804b045c012810f146500960038011002a2e4c5be86fb003a2d4c00c8b2f03ae00945a090db16e252241f7880f0fde449c3a38b8506422e32012c71f26e1001e00394b31739007e00392e7173900760038c3f17390066003916d1739005e00a8b9303aa28f4407881910021f448e089370772059ca588b40802b0014009d4b30026005400b80030e2d005e91a88650e2e1c4c2d394b300520072004c52d019100060008b45001e0014476801f022e2d6400c8009179e004400b8367006228940f4918916be0fac5ab4017800a00645e78b2500022d14012801f222e2cd400b8b0f0d0a101200bc019000a003c1969117166a23b44ca80170056002484b8b61002200045a2828b10e201045b14019800a003c0008b45004a23b400f822f04562c3c00c802f0c0a192c3208011008e3cac5af8a3b295a2d5c344878d19ad00be01e803b000a0d6c018832511da0e52012c00f0df6045c5ac400f80022aa40078b45006e01240a281fd005a00bc00280330e2658c41ad8493004a4a3c013402f80222d7c0ea801f16ae143c2748df927b21f4c41a8034801f001438b8001000a))) (q (ReplayFast.packedGroup 3 0xc1b2802d06564a3c82085c911f63e9c1834009a12e0012003c0050e26190400287170656001438b836503fa00b40038a11001e0024389916d081e002c287964700ea1a0c0218f871f223e8401082050122128c765400b800a1c5c1b281fd005a2844007871322da000c0059027251e124c013400b81c63efa004c02d0906139c2878fbe800f00745a98019003e001c0128ab11212002c086811900220c5410a8015171a005c5c2852322821d440049550802b004418a800b0232043448486df11cd004600e8b5300322cbc00f8a33000e004400a8b93004a2ac45a0838f109a1dd40278b85171a1054071400b803a) (q (ReplayFast.packedGroup 2 0x14973800529660024003802d2312143c002916d0e2e000c207811720820c9c006800b0022420c0004007800a45b40038009081e003c00a800a801f00b4002916d081e1c5c1b29041001e2f441958058802b0014249871280230cf4261400f800a1c4c8b6871700062eec2fc801b2281002e002916d0e2e) (ReplayFast.packedGroup 0 0x50026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36756 : (runProg 6 (evenMask 217) (s36756,get4 s36756 0) p36756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h64 h74 h84 h90 h94 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R (R Z7584 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z809,Z4702,Z809,Z809⟩,⟨(R u114 Z1752 114),Z5294,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 Z2596 114),Z6345,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3978 u84 84),(R (R Z7787 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,Z4864,Z1070,Z1070⟩,⟨Z1923,Z5529,Z1923,Z1923⟩,⟨(R u126 Z2813 126),(R (R Z6825 u44 44) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4164 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,Z5048,Z1224,Z1224⟩,⟨Z2070,Z5634,Z2070,Z2070⟩,⟨(R u57 Z3022 57),(R (R Z7031 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,Z4444,Z644,Z644⟩,⟨Z1490,(R Z5157 u84 84),Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z5758,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,Z7398,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7637,(R u65 Z28 65)⟩,⟨Z876,(R Z4754 u84 84),Z876,Z876⟩,⟨Z1802,Z5439,Z1802,Z1802⟩,⟨Z2640,(R (R Z6519 u44 44) u108 108),Z2640,Z2640⟩⟩,⟨⟨Z296,Z4030,(R (R Z7843 u44 44) u108 108),Z296⟩,⟨Z1106,(R Z4904 u84 84),Z1106,Z1106⟩,⟨Z1962,Z5555,Z1962,Z1962⟩,⟨(R u127 Z2860 127),(R (R Z6874 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z499,Z4244,Z499,Z499⟩,⟨(R u121 Z1279 121),(R Z5071 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5665,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R Z7223 u44 44) u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u74 Z691 74),Z4486,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u127 Z1588 127),Z5210,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2428,Z5786,Z2428,Z2428⟩,⟨Z3525,(R (R Z7440 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R Z7688 u28 28),(R u65 Z65 65)⟩,⟨Z938,Z4780,Z938,Z938⟩,⟨Z1847,Z5462,Z1847,Z1847⟩,⟨(R u114 Z2694 114),(R (R Z6727 u44 44) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z331 71),Z4080,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z4975,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2908,Z6918,Z2908,Z2908⟩⟩,⟨⟨Z544,Z4344,Z544,Z544⟩,⟨Z1372,(R Z5112 u84 84),Z1372,Z1372⟩,⟨(R u74 Z2169 74),Z5690,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3337,(R (R Z7274 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),Z4556,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5239,Z1637,Z1637⟩,⟨Z2463,Z5835,Z2463,Z2463⟩,⟨Z3596,(R Z7481 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R (R Z7729 u44 44) u108 108),Z141⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨Z1874,Z5501,Z1874,Z1874⟩,⟨Z2749,(R Z6783 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z363 71),(R Z4132 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,Z5009,Z1193,Z1193⟩,⟨Z2030,Z5608,Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z6972 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z586 74),Z4392,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1430,(R Z5133 u84 84),Z1430,Z1430⟩,⟨(R Z2241 u123 123),Z5722,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3388,Z7321,Z3388,Z3388⟩⟩,⟨⟨Z790,Z4622,Z790,Z790⟩,⟨(R u65 Z1698 65),Z5261,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R (R Z6217 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R (R Z7529 u28 28) u52 52),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4714,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5307,Z1760,Z1760⟩,⟨(R u114 Z2605 114),Z6407,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z247,Z3990,(R (R Z7808 u44 44) u108 108),Z247⟩,⟨Z1075,Z4879,Z1075,Z1075⟩,⟨Z1931,Z5537,Z1931,Z1931⟩,⟨Z2825,Z6836,Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4180 u84 84),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1231 u84 84),Z5054,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2074,Z5647,Z2074,Z2074⟩,⟨Z3071,Z7179,Z3071,Z3071⟩⟩,⟨⟨Z650,Z4458,Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5165 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z5764,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,(R Z7409 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7646 u28 28),(R u65 Z32 65)⟩,⟨(R u114 Z897 114),(R Z4759 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1814,Z5444,Z1814,Z1814⟩,⟨Z2646,(R (R (R Z6553 u28 28) u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z4038,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,(R Z4909 u84 84),Z1115,Z1115⟩,⟨Z1968,Z5561,Z1968,Z1968⟩,⟨(R u127 Z2868 127),(R (R (R Z6879 u44 44) u52 52) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5095 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2119 121),Z5670,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7238 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4502,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1595 127),Z5223,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2434,Z5808,Z2434,Z2434⟩,⟨Z3534,(R Z7444 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3840,(R Z7692 u28 28),(R u74 (R u65 Z69 65) 74)⟩,⟨Z961,Z4811,Z961,Z961⟩,⟨Z1856,Z5471,Z1856,Z1856⟩,⟨Z2700,Z6759,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z335 7),Z4090,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z4981,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5590,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2916,(R (R Z6928 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4354,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,⟨Z1379,(R Z5117 u84 84),Z1379,Z1379⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨Z3352,(R (R Z7287 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4570,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),Z5245,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5848,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3615,Z7489,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3877,(R Z7743 u28 28),Z164⟩,⟨Z1044,Z4844,Z1044,Z1044⟩,⟨Z1898,Z5509,Z1898,Z1898⟩,⟨Z2764,Z6795,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z367 71),(R Z4140 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,Z5018,Z1198,Z1198⟩,⟨Z2044,Z5613,Z2044,Z2044⟩,⟨(R u57 Z2944 57),(R Z6982 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z602,Z4410,Z602,Z602⟩,⟨Z1439,(R Z5138 u84 84),Z1439,Z1439⟩,⟨(R Z2318 u46 46),Z5729,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3427,(R (R Z7339 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z797,Z4639,Z797,Z797⟩,⟨(R u65 Z1704 65),Z5268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6255 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3675,(R (R Z7557 u44 44) u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7612,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4733 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,Z5419,Z1782,Z1782⟩,⟨(R (R u114 Z2611 114) u122 122),Z6449,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z270,Z4002,(R (R Z7819 u44 44) u108 108),Z270⟩,⟨Z1082,Z4885,Z1082,Z1082⟩,⟨Z1951,Z5543,Z1951,Z1951⟩,⟨(R Z2850 u63 63),(R (R Z6846 u28 28) u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4196,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R u57 Z1248 57),(R Z5062 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z5654,Z2078,Z2078⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7198 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4470,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1559,(R Z5174 u84 84),Z1559,Z1559⟩,⟨(R u126 Z2390 126),Z5770,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,(R (R Z7419 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R (R Z7650 u28 28) u52 52),(R u1 Z38 1)⟩,⟨(R u114 Z909 114),(R Z4764 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨Z2655,(R (R Z6673 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4052 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),(R Z4918 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,Z5567,Z1974,Z1974⟩,⟨Z2888,Z6903,Z2888,Z2888⟩⟩,⟨⟨Z522,Z4326,Z522,Z522⟩,⟨Z1355,(R Z5100 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2126 121),Z5676,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7248 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4508,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5228,Z1606,Z1606⟩,⟨(R u127 Z2439 127),Z5814,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3574,(R (R Z7451 u28 28) u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R (R Z7708 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),Z4826,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1865 u108 108),Z5479,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2709,Z6766,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z339 7),Z4108,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z4989,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z5595,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2925 u128 128),(R (R Z6955 u44 44) u108 108),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4360,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1391 u123 123),(R Z5123 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2212 u44 44),Z5709,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,Z7295,Z3372,Z3372⟩⟩,⟨⟨Z770,Z4590,Z770,Z770⟩,⟨(R (R Z1658 u94 94) u128 128),Z5250,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2489,Z5866,Z2489,Z2489⟩,⟨Z3619,Z7501,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3895,(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1053,Z4849,Z1053,Z1053⟩,⟨Z1908,Z5518,Z1908,Z1908⟩,⟨(R Z2770 u125 125),Z6806,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z386,(R Z4148 u84 84),Z386,Z386⟩,⟨Z1202,Z5032,Z1202,Z1202⟩,⟨Z2058,Z5620,Z2058,Z2058⟩,⟨(R u121 Z2961 121),(R Z6993 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,Z4422,Z621,Z621⟩,⟨Z1461,(R Z5145 u84 84),Z1461,Z1461⟩,⟨Z2325,Z5736,Z2325,Z2325⟩,⟨Z3439,(R Z7353 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z801,Z4654,Z801,Z801⟩,⟨Z1730,Z5274,Z1730,Z1730⟩,⟨(R u121 Z2548 121),Z6307,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z7569,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R (R Z7623 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4748,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5428,Z1794,Z1794⟩,⟨(R Z2634 u52 52),Z6497,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z292,Z4014,(R (R (R Z7828 u44 44) u52 52) u108 108),Z292⟩,⟨(R (R Z1100 u30 30) u54 54),Z4896,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1955,Z5548,Z1955,Z1955⟩,⟨Z2855,Z6864,Z2855,Z2855⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4206,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5066 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2082,Z5659,Z2082,Z2082⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R Z7211 u44 44) u108 108),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z682,Z4481,Z682,Z682⟩,⟨Z1581,(R Z5187 u84 84),Z1581,Z1581⟩,⟨Z2396,Z5780,Z2396,Z2396⟩,⟨Z3519,(R (R Z7430 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R (R Z7678 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z922,Z4772,Z922,Z922⟩,⟨Z1831,Z5454,Z1831,Z1831⟩,⟨(R Z2663 u123 123),Z6715,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z4068,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z4962,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5578,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6911,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z538,Z4334,Z538,Z538⟩,⟨(R Z1364 u28 28),(R Z5107 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5683,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3326,(R Z7256 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4544,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5233,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),Z5829,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3591,(R (R Z7470 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R (R Z7723 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4834,Z976,Z976⟩,⟨(R Z1869 u108 108),Z5490,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2740 u54 54),Z6779,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4116,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z4995,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5601,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2933 57),Z6965,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u74 Z575 74),Z4372,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u90 Z1423 90),(R Z5128 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5715,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3382,(R (R Z7303 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z780,Z4612,Z780,Z780⟩,⟨(R u65 Z1689 65),Z5255,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u128 128),Z6057,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3644,(R Z7512 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3947,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,Z4856,Z1060,Z1060⟩,⟨Z1919,Z5524,Z1919,Z1919⟩,⟨(R u126 Z2806 126),Z6815,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4156 u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1212,Z5038,Z1212,Z1212⟩,⟨Z2064,Z5625,Z2064,Z2064⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7012 u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z631,Z4434,Z631,Z631⟩,⟨(R Z1472 u30 30),(R Z5150 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2339,Z5748,Z2339,Z2339⟩,⟨Z3454,Z7383,Z3454,Z3454⟩⟩,⟨⟨Z805,Z4668,Z805,Z805⟩,⟨(R u114 Z1744 114),Z5285,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2589 114),Z6329,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3716,(R Z7576 u52 52),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7585,(R u1 Z6 1)⟩,⟨Z810,Z4704,Z810,Z810⟩,⟨(R u114 Z1754 114),Z5295,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2598 114),Z6347,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3980 u84 84),(R (R Z7799 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z4865,Z1072,Z1072⟩,⟨Z1924,Z5530,Z1924,Z1924⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6829 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4170 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,Z5049,Z1228,Z1228⟩,⟨Z2071,Z5635,Z2071,Z2071⟩,⟨(R u57 Z3032 57),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,Z4450,Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5161 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z5759,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,Z7399,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7638,(R u65 Z29 65)⟩,⟨(R Z885 u26 26),(R Z4755 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1805,Z5440,Z1805,Z1805⟩,⟨Z2642,(R Z6525 u52 52),Z2642,Z2642⟩⟩,⟨⟨Z297,Z4033,(R (R (R Z7844 u44 44) u52 52) u108 108),Z297⟩,⟨Z1108,(R Z4906 u84 84),Z1108,Z1108⟩,⟨Z1963,Z5556,Z1963,Z1963⟩,⟨(R u127 Z2862 127),Z6875,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z500,Z4246,Z500,Z500⟩,⟨(R u121 Z1280 121),(R Z5089 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z5667,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z7224,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z696 74),Z4494,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u127 Z1589 127),Z5212,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2430 127),Z5793,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3527,Z7441,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3835,(R Z7689 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨Z940,Z4782,Z940,Z940⟩,⟨Z1850,Z5466,Z1850,Z1850⟩,⟨(R u114 Z2695 114),Z6748,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 Z332 71),Z4082,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z4977,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5587,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2910,Z6919,Z2910,Z2910⟩⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨Z1373,(R Z5113 u84 84),Z1373,Z1373⟩,⟨(R u74 Z2171 74),Z5691,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3339,Z7278,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),Z4561,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,Z5240,Z1638,Z1638⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5843,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3610,(R (R Z7483 u44 44) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z161,Z3874,(R (R (R Z7737 u28 28) u44 44) u108 108),Z161⟩,⟨Z1032,Z4840,Z1032,Z1032⟩,⟨Z1877,Z5503,Z1877,Z1877⟩,⟨Z2757,(R (R Z6789 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z364 71),(R Z4134 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1194,Z5010,Z1194,Z1194⟩,⟨Z2035,Z5609,Z2035,Z2035⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z589,Z4394,Z589,Z589⟩,⟨(R u90 Z1432 90),(R Z5134 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2295,Z5723,Z2295,Z2295⟩,⟨Z3390,(R (R Z7328 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z791,Z4623,Z791,Z791⟩,⟨(R u65 Z1700 65),Z5263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),(R (R Z6219 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3653,(R (R Z7542 u44 44) u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R (R Z7595 u28 28) u52 52),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z5308,Z1771,Z1771⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6411 u28 28),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z267,Z3994,(R Z7810 u52 52),Z267⟩,⟨Z1076,Z4880,Z1076,Z1076⟩,⟨Z1937,Z5538,Z1937,Z1937⟩,⟨Z2826,(R Z6837 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u74 Z473 74),(R Z4182 u84 84),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1232,(R Z5058 u84 84),Z1232,Z1232⟩,⟨Z2075,Z5648,Z2075,Z2075⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7186 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z651,Z4460,Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z5168 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2384 126),Z5765,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z7411,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R Z7647 u28 28),(R u65 Z33 65)⟩,⟨(R u114 (R u90 Z899 90) 114),(R Z4760 u84 84),(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1815,Z5445,Z1815,Z1815⟩,⟨Z2649,(R (R (R Z6555 u28 28) u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R Z4911 u84 84),Z1118,Z1118⟩,⟨Z1971,Z5562,Z1971,Z1971⟩,⟨(R u127 Z2869 127),(R (R Z6880 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z514,Z4318,Z514,Z514⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5097 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2121 121),Z5672,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7243,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4503,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),Z5224,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),Z5809,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3546,(R Z7446 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3841,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z964 u84 84),Z4814,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R u114 Z2703 114),(R (R Z6760 u44 44) u108 108),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u7 Z336 7),Z4092,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z4986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z5591,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2917,(R (R Z6942 u44 44) u108 108),Z2917,Z2917⟩⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4355,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,⟨Z1384,(R Z5119 u84 84),Z1384,Z1384⟩,⟨Z2207,Z5702,Z2207,Z2207⟩,⟨Z3353,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z758,Z4578,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),Z5247,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5850,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z3878,(R (R (R Z7744 u28 28) u44 44) u108 108),Z185⟩,⟨Z1046,Z4845,Z1046,Z1046⟩,⟨Z1902,Z5511,Z1902,Z1902⟩,⟨(R Z2766 u125 125),(R Z6796 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4142 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1199,Z5019,Z1199,Z1199⟩,⟨Z2047,Z5614,Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R (R Z6988 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z605,Z4412,Z605,Z605⟩,⟨(R Z1445 u84 84),(R Z5140 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2319 u46 46),Z5730,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3428,(R Z7341 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z798,Z4640,Z798,Z798⟩,⟨Z1706,Z5269,Z1706,Z1706⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6265,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3677,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R (R Z7614 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4739,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5421,Z1788,Z1788⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6455 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z285,Z4006,(R (R Z7823 u44 44) u108 108),Z285⟩,⟨Z1088,Z4886,Z1088,Z1088⟩,⟨Z1952,Z5544,Z1952,Z1952⟩,⟨(R Z2851 u63 63),(R (R Z6852 u44 44) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4200,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5063 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2079,Z5655,Z2079,Z2079⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R Z7200 u52 52),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4472,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1564,(R Z5175 u84 84),Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z5771,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3509,(R Z7421 u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R (R Z7663 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u114 (R u90 Z910 90) 114),(R Z4765 u84 84),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨Z1819,Z5450,Z1819,Z1819⟩,⟨Z2658,(R (R Z6675 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),Z4056,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),(R Z4919 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,Z5568,Z1975,Z1975⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6905,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z525,Z4328,Z525,Z525⟩,⟨Z1358,(R Z5102 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z5678,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z7252 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),Z4518,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5230,Z1614,Z1614⟩,⟨Z2440,Z5819,Z2440,Z2440⟩,⟨Z3575,(R (R Z7457 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R (R Z7714 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4827,Z969,Z969⟩,⟨(R Z1866 u108 108),Z5484,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2717 u84 84),Z6767,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4110,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z4991,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z5596,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2926 u128 128),(R Z6957 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4362,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z1392 u123 123),(R Z5124 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2226,Z5710,Z2226,Z2226⟩,⟨Z3373,Z7296,Z3373,Z3373⟩⟩,⟨⟨Z771,Z4594,Z771,Z771⟩,⟨Z1659,Z5251,Z1659,Z1659⟩,⟨Z2495,Z5869,Z2495,Z2495⟩,⟨Z3620,Z7503,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z3903 u84 84),(R (R Z7757 u28 28) u52 52),(R Z191 u84 84)⟩,⟨Z1054,Z4851,Z1054,Z1054⟩,⟨Z1909,Z5519,Z1909,Z1909⟩,⟨(R Z2771 u125 125),(R Z6808 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4150 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,Z5033,Z1203,Z1203⟩,⟨Z2059,Z5621,Z2059,Z2059⟩,⟨(R u121 Z2962 121),(R Z6995 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4426,Z625,Z625⟩,⟨Z1464,(R Z5146 u84 84),Z1464,Z1464⟩,⟨Z2332,Z5743,Z2332,Z2332⟩,⟨Z3446,(R Z7357 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z802,Z4658,Z802,Z802⟩,⟨(R Z1735 u50 50),Z5275,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2550 121),(R Z6309 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3712,Z7572,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R (R Z7627 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4749,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1796,Z5429,Z1796,Z1796⟩,⟨(R Z2635 u52 52),Z6509,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z293,Z4018,(R (R Z7829 u44 44) u108 108),Z293⟩,⟨(R (R Z1101 u30 30) u54 54),Z4898,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z5549,Z1957,Z1957⟩,⟨(R u127 Z2856 127),(R (R Z6865 u44 44) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u74 Z488 74),Z4208,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 Z1274 121),(R Z5068 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5660,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7215,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u74 Z683 74),Z4482,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1582,(R Z5188 u84 84),Z1582,Z1582⟩,⟨Z2401,Z5781,Z2401,Z2401⟩,⟨Z3521,(R Z7434 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7680 u52 52),(R u65 Z62 65)⟩,⟨Z924,Z4773,Z924,Z924⟩,⟨(R (R Z1839 u44 44) u52 52),Z5459,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2664 u123 123),Z6717,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),Z4072,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z4964,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5579,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6912,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z540,Z4338,Z540,Z540⟩,⟨(R Z1365 u28 28),(R Z5108 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2159 u10 10) u44 44) u46 46),Z5684,(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z2159 u10 10) u44 44) u46 46)⟩,⟨Z3328,Z7266,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),Z4546,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5235,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2446 127),Z5830,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3593,(R (R Z7475 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R Z7725 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z4835,Z982,Z982⟩,⟨(R Z1870 u108 108),Z5492,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2741 u54 54),Z6780,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4122 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z4998,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z5604,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),(R (R Z6967 u44 44) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z578,Z4374,Z578,Z578⟩,⟨(R u90 Z1424 90),(R Z5129 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5717,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3384,Z7308,Z3384,Z3384⟩⟩,⟨⟨Z783,Z4614,Z783,Z783⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6181,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3645,(R (R Z7518 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,Z4857,Z1062,Z1062⟩,⟨Z1920,Z5525,Z1920,Z1920⟩,⟨(R u126 Z2807 126),(R Z6816 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4158 u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1217,Z5039,Z1217,Z1217⟩,⟨Z2067,Z5628,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7018 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,Z4438,Z632,Z632⟩,⟨Z1484,(R Z5153 u84 84),Z1484,Z1484⟩,⟨(R Z2342 u125 125),Z5750,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3456,(R Z7390 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z806,Z4694,Z806,Z806⟩,⟨(R u114 Z1746 114),Z5288,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2590 114),Z6331,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3719,Z7577,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R Z7586 u52 52),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4710,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1755 114),Z5296,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2599 114),Z6357,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3982,(R Z7801 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,Z4866,Z1073,Z1073⟩,⟨Z1925,Z5532,Z1925,Z1925⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6834,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4174 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),Z5051,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2072,Z5636,Z2072,Z2072⟩,⟨(R u57 Z3033 57),Z7174,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z4452,Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5162 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z5761,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,Z7400,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R (R Z7639 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z887 u50 50),(R Z4756 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1808,Z5441,Z1808,Z1808⟩,⟨Z2643,(R Z6527 u52 52),Z2643,Z2643⟩⟩,⟨⟨Z298,Z4034,(R (R (R Z7849 u44 44) u52 52) u108 108),Z298⟩,⟨Z1109,(R Z4907 u84 84),Z1109,Z1109⟩,⟨Z1965,Z5557,Z1965,Z1965⟩,⟨(R u127 Z2865 127),(R Z6876 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z503,Z4248,Z503,Z503⟩,⟨(R u90 Z1316 90),(R Z5090 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2115 121),Z5668,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7227,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4498,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1592 127),Z5218,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2432,Z5794,Z2432,Z2432⟩,⟨Z3528,(R Z7442 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨Z941,Z4801,Z941,Z941⟩,⟨Z1851,Z5469,Z1851,Z1851⟩,⟨Z2697,Z6749,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z4979,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5588,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2911,Z6920,Z2911,Z2911⟩⟩,⟨⟨Z546,Z4352,Z546,Z546⟩,⟨Z1375,(R Z5115 u84 84),Z1375,Z1375⟩,⟨(R u74 Z2180 74),Z5698,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3341,(R (R Z7279 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),Z4562,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5243,Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5845,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3613,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z162,Z3875,(R (R Z7739 u28 28) u52 52),Z162⟩,⟨Z1038,Z4841,Z1038,Z1038⟩,⟨Z1879,Z5504,Z1879,Z1879⟩,⟨Z2758,(R Z6791 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z365 71),(R Z4136 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,Z5016,Z1195,Z1195⟩,⟨Z2041,Z5610,Z2041,Z2041⟩,⟨(R u57 Z2942 57),(R (R Z6978 u44 44) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4396,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u90 Z1433 90),(R Z5135 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2310,Z5725,Z2310,Z2310⟩,⟨Z3422,Z7332,Z3422,Z3422⟩⟩,⟨⟨Z794,Z4637,Z794,Z794⟩,⟨(R u65 Z1701 65),Z5264,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6241,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3656,(R (R Z7548 u44 44) u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7606,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4722,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5310,Z1773,Z1773⟩,⟨(R (R u114 Z2608 114) u122 122),Z6429,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z268,Z3996,(R (R Z7812 u44 44) u108 108),Z268⟩,⟨Z1077,Z4881,Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),Z5539,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2829,(R Z6839 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4184 u84 84),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1233 u84 84),(R Z5059 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2076,Z5650,Z2076,Z2076⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7191,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z652,Z4462,Z652,Z652⟩,⟨Z1553,(R Z5169 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z5766,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u90 Z907 90),(R Z4761 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1816,Z5446,Z1816,Z1816⟩,⟨Z2651,(R (R Z6639 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z4044,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z4914 u84 84),Z1121,Z1121⟩,⟨Z1972,Z5563,Z1972,Z1972⟩,⟨Z2874,(R Z6881 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z515,Z4320,Z515,Z515⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5098 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z5673,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z7244 u44 44) u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4504,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1598 127),Z5225,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),Z5811,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3547,(R Z7447 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R (R Z7695 u28 28) u52 52),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4822,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,Z5477,Z1860,Z1860⟩,⟨(R u114 Z2704 114),(R Z6762 u52 52),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u7 Z337 7),Z4094,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z4987,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z5593,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2920,(R Z6944 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4356,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R Z1389 u123 123),(R Z5120 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2209,Z5703,Z2209,Z2209⟩,⟨Z3355,(R (R Z7289 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z759,Z4582,Z759,Z759⟩,⟨(R (R Z1655 u94 94) u128 128),Z5248,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2482,Z5863,Z2482,Z2482⟩,⟨Z3617,(R (R Z7497 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3879,(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z188 u84 84)⟩,⟨Z1049,Z4846,Z1049,Z1049⟩,⟨Z1903,Z5513,Z1903,Z1903⟩,⟨(R Z2767 u125 125),(R (R Z6802 u44 44) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4144 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1200,Z5026,Z1200,Z1200⟩,⟨Z2048,Z5615,Z2048,Z2048⟩,⟨(R u57 Z2946 57),(R Z6990 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,Z4414,Z609,Z609⟩,⟨Z1447,(R Z5141 u84 84),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z5734,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3434,(R (R Z7349 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z799,Z4642,Z799,Z799⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6299,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,(R (R Z7563 u44 44) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R (R Z7619 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4746,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5423,Z1790,Z1790⟩,⟨Z2613,(R Z6493 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z288,Z4008,(R Z7825 u52 52),Z288⟩,⟨(R Z1097 u30 30),Z4887,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1953,Z5546,Z1953,Z1953⟩,⟨(R u127 Z2853 127),(R (R Z6859 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4202,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5064 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2080,Z5656,Z2080,Z2080⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7203,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4474,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R Z5176 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2393 126),Z5772,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,Z7423,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R (R Z7669 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z917,(R Z4766 u84 84),Z917,Z917⟩,⟨Z1822,Z5451,Z1822,Z1822⟩,⟨(R Z2660 u123 123),(R (R (R Z6695 u44 44) u52 52) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),Z4062,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z4933,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,Z5570,Z1976,Z1976⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6906,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z529,Z4330,Z529,Z529⟩,⟨(R Z1362 u28 28),(R Z5103 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2131,Z5680,Z2131,Z2131⟩,⟨Z3319,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4526,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5231,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u127 Z2441 127),Z5820,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3579,(R (R Z7464 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,Z7718,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z4828,Z971,Z971⟩,⟨Z1867,Z5485,Z1867,Z1867⟩,⟨Z2735,Z6770,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),Z4112,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z4992,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5598,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u128 128),Z6959,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u74 Z573 74),Z4364,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1393 u123 123),(R Z5125 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2228,Z5713,Z2228,Z2228⟩,⟨Z3375,(R Z7297 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z774,Z4602,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5253,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6009,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3632,(R (R Z7508 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3927,(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z192 u84 84)⟩,⟨Z1056,Z4852,Z1056,Z1056⟩,⟨Z1911,Z5521,Z1911,Z1911⟩,⟨(R u126 Z2800 126),Z6813,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4152 u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1207,Z5034,Z1207,Z1207⟩,⟨Z2061,Z5622,Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z6996 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,Z4428,Z628,Z628⟩,⟨(R Z1469 u30 30),(R Z5148 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2334,Z5744,Z2334,Z2334⟩,⟨Z3451,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z803,Z4662,Z803,Z803⟩,⟨Z1740,Z5282,Z1740,Z1740⟩,⟨(R u121 Z2551 121),(R Z6311 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,Z7573,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u65 Z26 65)⟩,⟨Z859,(R Z4751 u84 84),Z859,Z859⟩,⟨Z1797,Z5431,Z1797,Z1797⟩,⟨(R Z2637 u52 52),Z6513,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z294,Z4020,(R (R Z7833 u44 44) u108 108),Z294⟩,⟨(R (R Z1102 u30 30) u54 54),Z4899,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1959,Z5551,Z1959,Z1959⟩,⟨Z2857,(R Z6867 u52 52),Z2857,Z2857⟩⟩,⟨⟨Z493,Z4218,Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5069 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z5661,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u74 Z685 74),Z4483,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u127 Z1583 127),(R Z5190 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2402,Z5783,Z2402,Z2402⟩,⟨Z3522,Z7437,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3831,(R (R Z7682 u44 44) u108 108),(R u74 (R u65 Z63 65) 74)⟩,⟨Z926,Z4774,Z926,Z926⟩,⟨(R (R Z1844 u44 44) u52 52),Z5460,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2665 u123 123),Z6719,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z329 71),Z4074,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z4967,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5581,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2905,(R (R Z6913 u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨Z541,Z4340,Z541,Z541⟩,⟨(R Z1366 u28 28),(R Z5110 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2162 u10 10) u44 44) u46 46),Z5685,(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R (R Z2162 u10 10) u44 44) u46 46)⟩,⟨Z3333,Z7267,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),Z4548,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5236,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2449,Z5832,Z2449,Z2449⟩,⟨Z3594,(R Z7477 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R (R Z7727 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z4836,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,Z5499,Z1871,Z1871⟩,⟨(R Z2743 u54 54),Z6781,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4124 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z4999,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5605,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),(R Z6969 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u74 Z583 74),Z4376,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1426,(R Z5130 u84 84),Z1426,Z1426⟩,⟨(R (R Z2239 u108 108) u123 123),Z5718,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3385,Z7311,Z3385,Z3385⟩⟩,⟨⟨Z787,Z4616,Z787,Z787⟩,⟨(R u65 Z1694 65),Z5258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6195 u28 28),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3647,(R Z7520 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3974,(R (R Z7768 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,Z4860,Z1064,Z1064⟩,⟨Z1921,Z5527,Z1921,Z1921⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6818,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4160 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5040,Z1222,Z1222⟩,⟨Z2068,Z5629,Z2068,Z2068⟩,⟨(R u57 Z3020 57),(R (R Z7027 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,Z4440,Z635,Z635⟩,⟨Z1485,(R Z5154 u84 84),Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z5754,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,(R (R Z7392 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z807,Z4698,Z807,Z807⟩,⟨Z1749,Z5289,Z1749,Z1749⟩,⟨(R u114 Z2592 114),(R (R Z6333 u44 44) u108 108),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3722,(R Z7578 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4712,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1757 114),Z5305,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2602 114),Z6405,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3984,(R (R Z7804 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,Z4874,Z1074,Z1074⟩,⟨Z1928,Z5534,Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R (R Z6835 u44 44) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4178 u84 84),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R Z1230 u84 84),Z5052,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2073,Z5645,Z2073,Z2073⟩,⟨(R u57 Z3034 57),Z7175,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z649,Z4456,Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5163 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z5763,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3495,(R (R Z7407 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R Z7641 u52 52),(R u65 Z31 65)⟩,⟨(R u90 Z895 90),(R Z4758 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1813,Z5443,Z1813,Z1813⟩,⟨Z2645,(R Z6551 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z4036,(R (R (R Z7851 u44 44) u52 52) u108 108),(R u7 Z317 7)⟩,⟨Z1114,(R Z4908 u84 84),Z1114,Z1114⟩,⟨Z1966,Z5559,Z1966,Z1966⟩,⟨(R u127 Z2866 127),(R (R Z6878 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z509,Z4314,Z509,Z509⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5094 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2117 121),Z5669,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3257 127),(R (R Z7234 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4500,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),Z5220,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2433 127),Z5800,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3531,Z7443,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R Z7691 u28 28),(R u65 Z68 65)⟩,⟨Z958,Z4809,Z958,Z958⟩,⟨Z1854,Z5470,Z1854,Z1854⟩,⟨Z2698,Z6752,Z2698,Z2698⟩⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,⟨(R u7 Z1148 7),Z4980,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5589,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,(R Z6922 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z551,Z4353,Z551,Z551⟩,⟨Z1378,(R Z5116 u84 84),Z1378,Z1378⟩,⟨(R (R Z2183 u108 108) u122 122),Z5699,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3351,(R (R Z7283 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),Z4563,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,Z5244,Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),Z5847,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3614,(R (R Z7485 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z163,Z3876,(R Z7742 u28 28),Z163⟩,⟨Z1041,Z4842,Z1041,Z1041⟩,⟨Z1897,Z5506,Z1897,Z1897⟩,⟨Z2761,Z6794,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z366 71),(R Z4138 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5017,Z1197,Z1197⟩,⟨Z2042,Z5612,Z2042,Z2042⟩,⟨(R u57 Z2943 57),(R Z6980 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z599,Z4408,Z599,Z599⟩,⟨(R u90 Z1436 90),(R Z5136 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2316 u46 46),Z5728,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3425,(R Z7333 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z796,Z4638,Z796,Z796⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6245,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3663,(R (R Z7553 u44 44) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R (R Z7608 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4724,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z5418,Z1779,Z1779⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6435 u44 44) u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z269,Z3998,(R (R (R Z7813 u44 44) u52 52) u108 108),Z269⟩,⟨Z1079,Z4884,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),Z5540,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2848,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4194,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨(R Z1234 u84 84),(R Z5061 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2077,Z5653,Z2077,Z2077⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7192 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z654,Z4464,Z654,Z654⟩,⟨Z1554,(R Z5170 u84 84),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z5769,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R Z7649 u28 28),(R u1 Z36 1)⟩,⟨(R u114 (R u90 Z908 90) 114),(R Z4763 u84 84),(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z1817,Z5447,Z1817,Z1817⟩,⟨Z2652,(R (R Z6659 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R Z4050 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R Z4917 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,Z5564,Z1973,Z1973⟩,⟨Z2878,Z6901,Z2878,Z2878⟩⟩,⟨⟨Z518,Z4322,Z518,Z518⟩,⟨Z1341,(R Z5099 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z5675,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7246 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1600,Z5227,Z1600,Z1600⟩,⟨Z2438,Z5812,Z2438,Z2438⟩,⟨Z3572,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R (R Z7701 u44 44) u108 108),Z88⟩,⟨(R Z967 u84 84),Z4824,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1863,Z5478,Z1863,Z1863⟩,⟨(R u114 Z2706 114),Z6765,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z338 7),Z4102,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z4988,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5594,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2923,Z6947,Z2923,Z2923⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4358,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R Z1390 u123 123),(R Z5122 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2210 u44 44),Z5705,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3357,Z7294,Z3357,Z3357⟩⟩,⟨⟨Z765,Z4584,Z765,Z765⟩,⟨(R (R Z1656 u94 94) u128 128),Z5249,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2484,Z5864,Z2484,Z2484⟩,⟨Z3618,(R Z7499 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z189,Z3881,(R Z7754 u28 28),Z189⟩,⟨Z1051,Z4847,Z1051,Z1051⟩,⟨Z1905,Z5517,Z1905,Z1905⟩,⟨(R Z2769 u125 125),(R Z6804 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4146 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1201,Z5027,Z1201,Z1201⟩,⟨Z2057,Z5617,Z2057,Z2057⟩,⟨(R u57 Z2948 57),(R Z6992 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,Z4416,Z615,Z615⟩,⟨Z1458,(R Z5144 u84 84),Z1458,Z1458⟩,⟨Z2323,Z5735,Z2323,Z2323⟩,⟨Z3437,(R Z7351 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z800,Z4644,Z800,Z800⟩,⟨Z1723,Z5273,Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6305,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z7567,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7621 u52 52),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4747,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1793,Z5427,Z1793,Z1793⟩,⟨Z2632,(R Z6495 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z289,Z4010,(R (R Z7827 u44 44) u108 108),Z289⟩,⟨(R (R Z1098 u30 30) u54 54),Z4894,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,Z5547,Z1954,Z1954⟩,⟨Z2854,(R Z6861 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4204,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5065 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2081,Z5658,Z2081,Z2081⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7204,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u74 Z679 74),Z4478,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1580,(R Z5185 u84 84),Z1580,Z1580⟩,⟨(R u126 Z2394 126),Z5779,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3515,(R Z7424 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R (R Z7674 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z919,Z4769,Z919,Z919⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨(R Z2661 u123 123),(R (R Z6699 u44 44) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z4064,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),Z4935,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),Z5577,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6909,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4332,Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z5105 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z5682,Z2136,Z2136⟩,⟨Z3321,(R (R Z7255 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4542,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5232,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),Z5821,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3589,(R Z7466 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R (R Z7719 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4830,Z973,Z973⟩,⟨(R Z1868 u108 108),Z5486,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2738,(R (R Z6775 u44 44) u108 108),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),Z4114,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z4994,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5600,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2930 u128 128),Z6960,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u74 Z574 74),Z4370,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u90 Z1421 90),(R Z5127 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2230,Z5714,Z2230,Z2230⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩,⟨⟨Z777,Z4610,Z777,Z777⟩,⟨(R u1 Z1672 1),Z5254,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6033,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3642,(R Z7510 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3939,(R (R (R Z7763 u28 28) u44 44) u108 108),Z194⟩,⟨Z1058,Z4855,Z1058,Z1058⟩,⟨Z1914,Z5523,Z1914,Z1914⟩,⟨(R u126 (R u114 Z2803 114) 126),(R (R Z6814 u44 44) u108 108),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4154 u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1210,Z5037,Z1210,Z1210⟩,⟨Z2062,Z5623,Z2062,Z2062⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z629,Z4430,Z629,Z629⟩,⟨(R Z1470 u30 30),(R Z5149 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,Z5745,Z2336,Z2336⟩,⟨Z3452,(R (R Z7379 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z804,Z4666,Z804,Z804⟩,⟨(R u114 Z1741 114),Z5283,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2587 114),Z6323,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3715,(R (R Z7574 u44 44) u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,Z7635,(R u65 Z27 65)⟩,⟨Z864,(R Z4753 u84 84),Z864,Z864⟩,⟨Z1799,Z5433,Z1799,Z1799⟩,⟨(R Z2638 u52 52),(R (R Z6517 u44 44) u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z295,Z4022,(R (R (R Z7838 u44 44) u52 52) u108 108),Z295⟩,⟨Z1103,Z4901,Z1103,Z1103⟩,⟨Z1961,Z5554,Z1961,Z1961⟩,⟨(R u127 Z2859 127),(R (R Z6870 u44 44) u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z496,Z4226,Z496,Z496⟩,⟨(R u121 Z1277 121),(R Z5070 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5663,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7222,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u74 Z689 74),Z4484,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u127 Z1586 127),Z5208,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2426 u63 63),Z5784,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3524,Z7438,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R (R (R Z7683 u44 44) u52 52) u108 108),(R u65 Z64 65)⟩,⟨Z932,Z4776,Z932,Z932⟩,⟨Z1845,Z5461,Z1845,Z1845⟩,⟨(R u114 Z2693 114),Z6720,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z330 71),Z4076,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z4971,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5582,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2907,(R Z6915 u52 52),Z2907,Z2907⟩⟩,⟨⟨Z543,Z4342,Z543,Z543⟩,⟨Z1370,(R Z5111 u84 84),Z1370,Z1370⟩,⟨Z2167,Z5689,Z2167,Z2167⟩,⟨Z3335,(R (R Z7268 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),Z4554,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5237,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨Z3595,(R (R Z7479 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R (R (R Z7728 u44 44) u52 52) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z4838,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1873,Z5500,Z1873,Z1873⟩,⟨(R Z2744 u54 54),Z6782,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4130 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5000,Z1182,Z1182⟩,⟨Z2024,Z5606,Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z6971,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z584 74),Z4386,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1427,(R Z5131 u84 84),Z1427,Z1427⟩,⟨(R (R Z2240 u108 108) u123 123),Z5721,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3386,Z7320,Z3386,Z3386⟩⟩,⟨⟨Z788,Z4621,Z788,Z788⟩,⟨(R u65 Z1695 65),Z5260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6209,Z2507,Z2507⟩,⟨Z3649,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3976,(R (R Z7778 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z4861,Z1067,Z1067⟩,⟨Z1922,Z5528,Z1922,Z1922⟩,⟨(R u126 Z2812 126),Z6820,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4162 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,Z5047,Z1223,Z1223⟩,⟨Z2069,Z5630,Z2069,Z2069⟩,⟨(R u57 Z3021 57),(R Z7029 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z638,Z4442,Z638,Z638⟩,⟨Z1487,(R Z5155 u84 84),Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z5757,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z808,Z4700,Z808,Z808⟩,⟨(R u114 Z1750 114),Z5290,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2593 114),(R (R Z6335 u44 44) u108 108),(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3733,Z7582,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36756 ok36756)
