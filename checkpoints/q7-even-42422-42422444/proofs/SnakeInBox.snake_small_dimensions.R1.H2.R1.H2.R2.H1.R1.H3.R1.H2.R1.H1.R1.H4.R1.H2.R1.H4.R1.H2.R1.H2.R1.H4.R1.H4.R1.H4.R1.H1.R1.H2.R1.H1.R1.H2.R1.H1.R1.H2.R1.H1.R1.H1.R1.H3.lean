import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28675 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412670153098246389800) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 9372026953419035902006) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 8855464099248444571744) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455))) (node (node (lf 918828892453707908) (lf 8412670155297269645356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959873587) (lf 1144019866924679232) (lf 3959873587) (lf 3959873587)) (node (lf 794701) (lf 1130488178797658132) (lf 794701) (lf 794701)) (node (lf 3457383) (lf 93465468190762) (lf 3457383) (lf 3457383))) (node (node (lf 50029725442067) (lf 918833287144243252) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592289) (lf 1117010363385823304) (lf 4362592289) (lf 4362592289)) (node (lf 130857387475110) (lf 1130522264866586662) (lf 130857387475110) (lf 130857387475110)) (lf 810733701947621404)) (node (node (lf 99517145063587) (lf 8486367065097252634678) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729259970569) (lf 1008922871206723668) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 7231799291609604079624) (lf 974947) (lf 974947)) (lf 1035913683316555804))) (node (node (node (lf 1409359877) (lf 9150611973642008690728) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458404) (lf 1116994970222919738) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122610110881943) (lf 1080989262411546724) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522861) (lf 7453232285785140805654) (lf 3522861) (lf 3522861))) (node (node (lf 10403094675) (lf 8855473077860397006892) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 9150539929242110165056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862871) (lf 1130500273559961622) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506547) (lf 936856480001851454) (lf 3506547) (lf 3506547))) (node (node (lf 15944730714125) (lf 9150548929844295155764) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1117018059967332424) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 1130514568956166192) (lf 66527500738601) (lf 66527500738601)) (lf 9371765730346996776988)) (node (node (lf 8412526040113757855906) (lf 7896125297933001785398) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388921925) (lf 1035944469642133588) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 738665112659066888) (lf 2040053) (lf 2040053)) (lf 7822230227550390878248))) (node (node (node (lf 73735) (lf 7822239236948668891180) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1008908577555562554) (lf 3288719403) (lf 3288719403)) (node (lf 5973401673) (lf 1130484879457419272) (lf 5973401673) (lf 5973401673)) (node (lf 3211591) (lf 891795196571336726) (lf 3211591) (lf 3211591))) (node (node (lf 99516339626117) (lf 8855256909476329340980) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623157) (lf 9150593972437638709312) (lf 8120623157) (lf 8120623157)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323)) (node (lf 864785690750451719) (lf 7969885260326791331908) (lf 864785690750451719) (lf 864785690750451719))) (node (node (lf 4228112407) (lf 1026919678201331764) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 954875278302806092) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 1130514570432561222) (lf 15906676941) (lf 15906676941)) (lf 9150449837458353291292)) (node (node (lf 126455112851618) (lf 9150539923744552026166) (lf 126455112851618) (lf 126455112851618)) (node (lf 1712327) (lf 1144031961552732246) (lf 1712327) (lf 1712327)) (node (lf 16712106200) (lf 7305793433487435923464) (lf 16712106200) (lf 16712106200)) (lf 8855256902879259574312))) (node (node (node (lf 352267) (lf 864785693569187884) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 9371981919621785370682) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454570708) (lf 1130534357481406472) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490135) (lf 1071946878650482724) (lf 3490135) (lf 3490135))) (node (node (lf 14362787991) (lf 8855301945472603127860) (lf 14362787991) (lf 14362787991)) (node (lf 34638576050203) (lf 112156226453576) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820260004) (lf 1130494776941264932) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9150341751067296202780) (lf 999917871512141912) (lf 9150341751067296202780) (lf 9150341751067296202780))) (node (node (lf 11208532131) (lf 7822257256844736544822) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 1008918473831350348) (lf 126458200121538) (lf 126458200121538)) (node (lf 1974385) (lf 1130534363252768862) (lf 1974385) (lf 1974385)) (lf 8855392004271011168284)) (node (node (lf 7046766629) (lf 1008906379203444790) (lf 7046766629) (lf 7046766629)) (node (lf 12396644407632368042000) (lf 1035953265466703962) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619)) (lf 918826688061177896)))) (node (node (node (node (lf 548883) (lf 9371900844932887904296) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 7822284280641524072506) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530389) (lf 8855473106447699329120) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195163) (lf 7231862348601457147924) (lf 3195163) (lf 3195163))) (node (node (lf 3288473613) (lf 9371900847131911159852) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 8412634137495366893632) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 1130496974890811412) (lf 630813) (lf 630813)) (node (lf 3441003) (lf 936842187961401386) (lf 3441003) (lf 3441003))) (node (node (lf 85232590831888008332066826) (lf 954862083089530932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581232) (lf 7114276936) (lf 1581232) (lf 1581232)) (node (lf 57731273498697) (lf 1130500274902138922) (lf 57731273498697) (lf 57731273498697)) (lf 6863008536317934354460)) (node (node (lf 125906229436579) (lf 9371810780636921724982) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 1080980466318393428) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 8191029983444245594120) (lf 679987) (lf 679987)) (lf 1144000075715657756))) (node (node (node (lf 2483134469) (lf 1116985074618548264) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 8486421110491804434490) (lf 97318390292621) (lf 97318390292621)) (node (lf 999917878962176150) (lf 9372063007504822370404) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3391797) (lf 7969786155846221561878) (lf 3391797) (lf 3391797))) (node (node (lf 12013723795) (lf 9150666019036560490540) (lf 12013723795) (lf 12013723795)) (node (lf 4228309015) (lf 963875880487796800) (lf 4228309015) (lf 4228309015)) (node (lf 6510338129) (lf 1130517865746268182) (lf 6510338129) (lf 6510338129)) (node (lf 3424633) (lf 936857579513495614) (lf 3424633) (lf 3424633))) (node (node (lf 86322065875085) (lf 1035926877187555380) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1117019159478976584) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 1130534360165761072) (lf 62129453998121) (lf 62129453998121)) (lf 8264979100320919928860)) (node (node (lf 8412526040113757855876) (lf 8486421108292781178934) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 1080980466318524500) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 7969741112153366380552) (lf 8523817079) (lf 8523817079)) (lf 8486313014205142695976))) (node (node (node (lf 1122313) (lf 819749697295401004) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1080966172667232314) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 1130493675550572552) (lf 6510288981) (lf 6510288981)) (node (lf 3457353) (lf 972859989864153110) (lf 3457353) (lf 3457353))) (node (node (lf 810733704834072708) (lf 837768492777685044) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 450601) (lf 9371972915721065496640) (lf 450601) (lf 450601)) (node (lf 15504007363) (lf 137999044902938) (lf 15504007363) (lf 15504007363)) (node (lf 105560230330375) (lf 7969930296323065118788) (lf 105560230330375) (lf 105560230330375))) (node (node (lf 6509830173) (lf 1035926877456089140) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 963882476483821644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999)) (lf 85767947354140)) (node (node (lf 1384489) (lf 8486466144289054965814) (lf 1384489) (lf 1384489)) (node (lf 1827019) (lf 9371972927815693402198) (lf 1827019) (lf 1827019)) (node (lf 16779215084) (lf 882780300735184904) (lf 16779215084) (lf 16779215084)) (lf 837761895707918376))) (node (node (node (lf 80999653353768227677749252) (lf 954857684640268332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766697) (lf 9150666026733141884986) (lf 106114751766697) (lf 106114751766697)) (node (lf 136354476007638) (lf 1130491476795719692) (lf 136354476007638) (lf 136354476007638)) (node (lf 3277151) (lf 909818389160509478) (lf 3277151) (lf 3277151))) (node (node (lf 188437) (lf 963869282075738164) (lf 188437) (lf 188437)) (node (lf 137451504287914) (lf 1117004865827602504) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455)) (lf 774704903854850076)) (node (node (lf 11476983971) (lf 8486340043499488362550) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8486529206778466173004) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662138960) (lf 7453115184498247565320) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1008892084881145884)) (node (node (lf 57727649128457) (lf 1026920777712959542) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206733) (lf 126450951569498) (lf 15101206733) (lf 15101206733)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761)) (lf 1035920280117641256)))) (node (node (node (node (lf 1335429) (lf 92366091010088) (lf 1335429) (lf 1335429)) (node (lf 12483657899) (lf 864793390150582330) (lf 12483657899) (lf 12483657899)) (node (lf 1098997070630109332) (lf 1117015860944126048) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162407) (lf 6272586621870053474326) (lf 3162407) (lf 3162407))) (node (node (lf 5435957257) (lf 1144008871808548908) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 9371864829330008408128) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701915) (lf 1130514567077117972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309935) (lf 7969876242132420296752) (lf 3309935) (lf 3309935))) (node (node (lf 102265051635858) (lf 954862084163272756) (lf 102265051635858) (lf 102265051635858)) (node (lf 1597507) (lf 1026943867054456904) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 1130514568553513002) (lf 62129454243881) (lf 62129454243881)) (lf 7822239228152575868956)) (node (node (lf 99517145063557) (lf 1008906378532159542) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829979623499) (lf 1008922871877861460) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 720650711330979848) (lf 2007219) (lf 2007219)) (lf 7084324435803647606824))) (node (node (node (lf 11074084997) (lf 7084360466799689891884) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 954865381624414266) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 9150666050922397696102) (lf 1777753) (lf 1777753)) (node (lf 3391803) (lf 1071939182068744214) (lf 3391803) (lf 3391803))) (node (node (lf 7748434236364146507923) (lf 819754093060210740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282380454) (lf 1026926274868363328) (lf 12282380454) (lf 12282380454)) (node (lf 123709622460577) (lf 1130491477735243802) (lf 123709622460577) (lf 123709622460577)) (node (lf 3219847) (lf 972888576092618814) (lf 3219847) (lf 3219847))) (node (node (lf 86321998758028) (lf 1144013269855060020) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042054213) (lf 139646433312840) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098570) (lf 138002668585022) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9371783744745506291740)) (node (node (lf 88859811084653856798556166) (lf 9371864823832450269238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 9372026969911710318676) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800679) (lf 765686710423339016) (lf 8523800679) (lf 8523800679)) (lf 9371756729744811786280))) (node (node (node (lf 79791760605864921497911300) (lf 837764094731173932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 8855446063959214129210) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 137997836599304) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211601) (lf 972862188887408666) (lf 3211601) (lf 3211601))) (node (node (lf 954862087519248516) (lf 7527136372163099492404) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120705077) (lf 9371981922920320254016) (lf 8120705077) (lf 8120705077)) (node (lf 57731139018789) (lf 1130496975696117792) (lf 57731139018789) (lf 57731139018789)) (node (lf 7114276871) (lf 7969930297422576746566) (lf 7114276871) (lf 7114276871))) (node (node (lf 12886220956) (lf 1080962874132480052) (lf 12886220956) (lf 12886220956)) (node (lf 12027664485213765386246) (lf 1026932871938129996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 69826438324327) (lf 1130534361910591562) (lf 69826438324327) (lf 69826438324327)) (lf 8412634117704157593628)) (node (node (lf 26940786663433) (lf 1008906378532306998) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958111) (lf 9372026971011221946454) (lf 1958111) (lf 1958111)) (node (lf 1720444884563640382) (lf 7674755336560062316552) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 7527136365566029725736))) (node (node (node (lf 95118293049477) (lf 8412634126500250615852) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944616) (lf 963875879145504832) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376087579) (lf 1130500272888872972) (lf 6376087579) (lf 6376087579)) (node (lf 3391845) (lf 909818391173873702) (lf 3391845) (lf 3391845))) (node (node (lf 270357) (lf 1035926877187407924) (lf 270357) (lf 270357)) (node (lf 69823350956091) (lf 1026937269984591944) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 1130534359360454692) (lf 61029808136231) (lf 61029808136231)) (lf 6715425576528734748700)) (node (node (lf 15235113123) (lf 9371783759039157452854) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 1117004865827848268) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192107217) (lf 666607515802435592) (lf 132507192107217) (lf 132507192107217)) (lf 1116978477548650524)) (node (node (lf 97318121824393) (lf 1035927976967716918) (lf 97318121824393) (lf 97318121824393)) (node (lf 131956429430988) (lf 131948912394330) (lf 131956429430988) (lf 131956429430988)) (node (lf 3195149) (lf 7674728317161321299980) (lf 3195149) (lf 3195149)) (lf 7822338313941447966760)))) (node (node (node (node (lf 1597603) (lf 8855446054063609479208) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 954865381221662778) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 3244331) (lf 8191075027137100775446) (lf 3244331) (lf 3244331))) (node (node (lf 1204243) (lf 9371954890327439704108) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 8412670166292385923136) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913288357932669026334) (lf 1130488178931875862) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3457393) (lf 936845486496284720) (lf 3457393) (lf 3457393))) (node (node (lf 12483518610) (lf 963869282344288308) (lf 12483518610) (lf 12483518610)) (node (lf 13624713411) (lf 1144037459110920264) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 138000118644778) (lf 66528037642341) (lf 66528037642341)) (lf 8412535038512355262492)) (node (node (lf 125906229502117) (lf 1080963973643829302) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328519691862294538) (lf 1026937270387376212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1859795) (lf 7969714090555602108424) (lf 1859795) (lf 1859795)) (lf 9150359772062875484200))) (node (node (node (lf 13221601413) (lf 9150395803058917769260) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 9150539925943575281722) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973401685) (lf 1144046255204073578) (lf 5973401685) (lf 5973401685)) (node (lf 3309887) (lf 7969876227838769135638) (lf 3309887) (lf 3309887))) (node (node (lf 5704687637) (lf 8264961099116549947444) (lf 5704687637) (lf 5704687637)) (node (lf 100617260679318) (lf 1116998268757950528) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709555343520) (lf 1130500273828397082) (lf 123709555343520) (lf 123709555343520)) (node (lf 3408255) (lf 118754235842622) (lf 3408255) (lf 3408255))) (node (node (lf 4228128799) (lf 8855446060660679245876) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 7896161338824648720460) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355938164155175485482) (lf 1130512371275055172) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 864776896402423836)) (node (node (lf 127004935774371) (lf 8412670160794827784246) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062963875027697804) (lf 1035945568885227606) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 936823494652968968) (lf 2039929) (lf 2039929)) (lf 7822239234749645635624))) (node (node (node (lf 11275411588) (lf 7527136367765052981292) (lf 11275411588) (lf 11275411588)) (node (lf 62125695672361) (lf 9371972912422530613306) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509781) (lf 1130517864806744072) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473749) (lf 972865487422292000) (lf 3473749) (lf 3473749))) (node (node (lf 118209782145171) (lf 8265006135112823734324) (lf 118209782145171) (lf 118209782145171)) (node (lf 532521) (lf 9150666030031676768320) (lf 532521) (lf 532521)) (node (lf 1603336999258325028) (lf 1130514567882424352) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 7084306414808068325404) (lf 8781650087062056714310) (lf 7084306414808068325404) (lf 7084306414808068325404))) (node (node (lf 1335331) (lf 9372062981116543303732) (lf 1335331) (lf 1335331)) (node (lf 14430036163) (lf 1117004865827717196) (lf 14430036163) (lf 14430036163)) (node (lf 16175194343) (lf 1130525566756962392) (lf 16175194343) (lf 16175194343)) (lf 9371864809538799108124)) (node (node (lf 3288670245) (lf 1080963973643976758) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418185) (lf 123152416637018) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114808542) (lf 8781587002582412951560) (lf 17114808542) (lf 17114808542)) (lf 864783494545932328))) (node (node (node (lf 94568470126724) (lf 9371864818334892130348) (lf 94568470126724) (lf 94568470126724)) (node (lf 1080969475564863656) (lf 1035933474257174592) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 745557) (lf 1130517865075179532) (lf 745557) (lf 745557)) (node (lf 3539301) (lf 972868785957175334) (lf 3539301) (lf 3539301))) (node (node (lf 729121) (lf 1144013269854912564) (lf 729121) (lf 729121)) (node (lf 69823216705567) (lf 1144030862041055304) (lf 69823216705567) (lf 69823216705567)) (node (lf 127008828350631) (lf 1130511269750145062) (lf 127008828350631) (lf 127008828350631)) (lf 7896017197248293535772)) (node (node (lf 55528894308389) (lf 7896071254737473241142) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 8265105231896812109908) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507124990128) (lf 666607518621007880) (lf 132507124990128) (lf 132507124990128)) (lf 8855446047466539712540)) (node (node (lf 792726454291169416) (lf 1080963973644107830) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 1144046255204073562) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 8781587004781436207116) (lf 3162383) (lf 3162383)) (lf 8855355982071061905448))))) (node (node (node (node (node (lf 286725) (lf 954855487093506088) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 9372062982216054931510) (lf 58827831877675) (lf 58827831877675)) (node (lf 963886882651390098) (lf 9150612004428334268512) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3326223) (lf 7674521155976508391444) (lf 3326223) (lf 3326223))) (node (node (lf 9961448981879765155846) (lf 954857686116761644) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12282405043) (lf 7822338327135587500096) (lf 12282405043) (lf 12282405043)) (node (lf 794653) (lf 1130491477332590612) (lf 794653) (lf 794653)) (node (lf 3342697) (lf 1071950177185021994) (lf 3342697) (lf 3342697))) (node (node (lf 50031738724379) (lf 8855355988668131672116) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 1144031961552699464) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 1130525563401519142) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 8855247889082935050268)) (node (node (lf 125905424130211) (lf 864791191127326774) (lf 125905424130211) (lf 125905424130211)) (node (lf 57730333810761) (lf 1026937269984641108) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 7305586267904576503816) (lf 974899) (lf 974899)) (lf 9150620974244193681436))) (node (node (node (lf 2483101701) (lf 8855473075661373751336) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 1144016568389795898) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311441649815) (lf 1117018059967381604) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178801) (lf 7969741119849947774998) (lf 3178801) (lf 3178801))) (node (node (lf 12013707411) (lf 9150620983040286703660) (lf 12013707411) (lf 12013707411)) (node (lf 134152566636692) (lf 9371900858127027437632) (lf 134152566636692) (lf 134152566636692)) (node (lf 17114603743) (lf 137998776123414) (lf 17114603743) (lf 17114603743)) (node (lf 3252619) (lf 972885277557686334) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 9371909858729212428340) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1144039658134208584) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 1130517867491098672) (lf 57731139051561) (lf 57731139051561)) (lf 7084387479601361141788)) (node (node (lf 8412490009117514285188) (lf 918834385582129206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436448843) (lf 8855473099850629562452) (lf 5436448843) (lf 5436448843)) (node (lf 2007269) (lf 6272640657369000624136) (lf 2007269) (lf 2007269)) (lf 810740297943646248))) (node (node (node (lf 188423) (lf 819749696221659180) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1026922976333479994) (lf 3288719399) (lf 3288719399)) (node (lf 8120901719) (lf 1130485978969063432) (lf 8120901719) (lf 8120901719)) (node (lf 3227975) (lf 7674755344256643710998) (lf 3227975) (lf 3227975))) (node (node (lf 117108525670533) (lf 9150404814656219037748) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362526761) (lf 8486529200181396406336) (lf 4362526761) (lf 4362526761)) (node (lf 15504023779) (lf 1130517866014703642) (lf 15504023779) (lf 15504023779)) (node (lf 864791188308672519) (lf 891820485338775620) (lf 864791188308672519) (lf 864791188308672519))) (node (node (lf 6375596055) (lf 8855464075059188760628) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 8855392030659290234956) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676909) (lf 1130517868967493702) (lf 15906676909) (lf 15906676909)) (lf 9371810766343270563868)) (node (node (lf 1035927981128999074) (lf 9371900852629469298742) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1827025) (lf 8412724221582542372950) (lf 1827025) (lf 1827025)) (node (lf 2089211) (lf 7453367386077380771848) (lf 2089211) (lf 2089211)) (lf 9150404808059149271080))) (node (node (node (lf 614411) (lf 9150449846254446313516) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 1080966172667363386) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123159866687700) (lf 1130484879725854732) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178845) (lf 765703200279183398) (lf 3178845) (lf 3178845))) (node (node (lf 117659959222418) (lf 9150449850652492824628) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414164371814629418) (lf 1008918473160097864) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099004218327990436) (lf 1130496975964553252) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 6641602571436743295004) (lf 1071975465952804952) (lf 6641602571436743295004) (lf 6641602571436743295004))) (node (node (lf 11476967587) (lf 7896044233139708969014) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 8855446073854818779212) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913489) (lf 138004682096744) (lf 62129856913489) (lf 62129856913489)) (lf 9150539909450900865052)) (node (node (lf 57727112224777) (lf 8855446061760190873654) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716465226405969936) (lf 125351439925338) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3318163) (lf 7674521151578461880332) (lf 3318163) (lf 3318163)) (lf 954855485617012776)))) (node (node (node (node (lf 548899) (lf 8265105207707556298792) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 864793389076840506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 9150621011627589025888) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293467) (lf 7969885233938512265236) (lf 3293467) (lf 3293467))) (node (node (lf 5435957261) (lf 1008900880974168108) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 918839884214009920) (lf 12550856883) (lf 12550856883)) (node (lf 12839366270349736509468) (lf 1130500273425743892) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3457387) (lf 972870984980430890) (lf 3457387) (lf 3457387))) (node (node (lf 85232590957989897477251082) (lf 8265096207105371308084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581216) (lf 131948912263240) (lf 1581216) (lf 1581216)) (node (lf 57731273498665) (lf 138000118300714) (lf 57731273498665) (lf 57731273498665)) (lf 7084369465202851627036)) (node (node (lf 99517413531813) (lf 954863182198407222) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 1117009263874228308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1666396739890462770) (lf 675614717875765256) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9150666010240467468316))) (node (node (node (lf 4630618117) (lf 1144006672785424424) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 918836585679126586) (lf 130304007577771) (lf 130304007577771)) (node (lf 972895731106496662) (lf 1080990361923174502) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3473717) (lf 792716004769005590) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 9372062976718496792620) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 9150548936441364922432) (lf 3691307031) (lf 3691307031)) (node (lf 53332689952801) (lf 1130525562327777302) (lf 53332689952801) (lf 53332689952801)) (node (lf 3449251) (lf 972886377069330494) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 98963160776756) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530236715075) (lf 1144040757645852744) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500509225) (lf 138001863180350) (lf 66527500509225) (lf 66527500509225)) (lf 837755299711893532)) (node (node (lf 1368103) (lf 918834386655871030) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1117009263874359380) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 747672311913824264) (lf 8121147495) (lf 8121147495)) (lf 810740299017388072))) (node (node (node (lf 4899086345) (lf 8855256905078282829868) (lf 4899086345) (lf 4899086345)) (node (lf 4228243499) (lf 1116994970223067194) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1130494775062216712) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162443) (lf 1071939182069088278) (lf 3162443) (lf 3162443))) (node (node (lf 954848892909928580) (lf 837768493851426868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623145) (lf 1035933474525855808) (lf 8120623145) (lf 8120623145)) (node (lf 15504007331) (lf 1130534358689366042) (lf 15504007331) (lf 15504007331)) (node (lf 1080969471201902599) (lf 936856481612562500) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 6509830161) (lf 8855473082258443518004) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276964839556) (lf 8265105227498765598796) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856929895) (lf 1130517869235929162) (lf 62129856929895) (lf 62129856929895)) (lf 1116978477548503068)) (node (node (lf 2751782949) (lf 963870382929657910) (lf 2751782949) (lf 2751782949)) (node (lf 1958091) (lf 9150621006130030886998) (lf 1958091) (lf 1958091)) (node (lf 2089087) (lf 7674737322161552801800) (lf 2089087) (lf 2089087)) (lf 837761896781660200))) (node (node (node (lf 81000833945388945089052676) (lf 1080958476085690412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833321) (lf 9372026955618059157562) (lf 132503030833321) (lf 132503030833321)) (node (lf 136354476007636) (lf 1130493675819008012) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 972868784883220518) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 98962086887476) (lf 270359) (lf 270359)) (node (lf 137451504287898) (lf 963886874261880904) (lf 137451504287898) (lf 137451504287898)) (node (lf 61029942616135) (lf 1130514568150859812) (lf 61029942616135) (lf 61029942616135)) (lf 774704904928591900)) (node (node (lf 12013854883) (lf 837769593363054646) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 9150611993433217990732) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138928) (lf 7674476113383164837896) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1026906483659063324)) (node (node (lf 7046766601) (lf 8855464076158700388406) (lf 7046766601) (lf 7046766601)) (node (lf 16174948557) (lf 1080990361923141722) (lf 16174948557) (lf 16174948557)) (node (lf 3227913) (lf 7674638245168773726220) (lf 3227913) (lf 3227913)) (lf 92366090862632)))) (node (node (node (node (lf 1597573) (lf 1116985074618417192) (lf 1597573) (lf 1597573)) (node (lf 102266125508770) (lf 9150449853951027707962) (lf 102266125508770) (lf 102266125508770)) (node (lf 9002984002601856041108) (lf 1144037459111002208) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227943) (lf 693636812966674454) (lf 3227943) (lf 3227943))) (node (node (lf 3288604689) (lf 8412724198492798189612) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 7896161332227578953792) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701911) (lf 1130517865612050452) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375473) (lf 7969885249331675054128) (lf 3375473) (lf 3375473))) (node (node (lf 10470252690) (lf 8855392017465150701620) (lf 10470252690) (lf 10470252690)) (node (lf 4765294659) (lf 1035951066443415624) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 1130517867088445482) (lf 66527500755017) (lf 66527500755017)) (lf 7896026204447548293148)) (node (node (lf 125906229469349) (lf 1026920777310076982) (lf 125906229469349) (lf 125906229469349)) (node (lf 58829979607107) (lf 8855446078252865290324) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 7231844327605877866504) (lf 2056419) (lf 2056419)) (lf 774711499716657192))) (node (node (node (lf 13221568645) (lf 7527082324569524437036) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 8265096210403906191418) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 9372026979807314968678) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473723) (lf 7305793441184017317910) (lf 3473723) (lf 3473723))) (node (node (lf 1220629) (lf 7527091336166825705524) (lf 1220629) (lf 1220629)) (node (lf 12282380438) (lf 1035933474257322048) (lf 12282380438) (lf 12282380438)) (node (lf 123709958062288) (lf 1130493676758532122) (lf 123709958062288) (lf 123709958062288)) (node (lf 3416479) (lf 111057654333502) (lf 3416479) (lf 3416479))) (node (node (lf 87971467526284) (lf 8412724202890844700724) (lf 87971467526284) (lf 87971467526284)) (node (lf 55531042086981) (lf 1117024657037197384) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 138003608223806) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 7527136358968959959068)) (node (node (lf 88859811120685952419553286) (lf 7896161326730020814902) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 9372062998708729348180) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 792708308187611144) (lf 8523800663) (lf 8523800663)) (lf 7084369471799921393704))) (node (node (node (lf 11275411588) (lf 837764095804915756) (lf 11275411588) (lf 11275411588)) (node (lf 7449600047) (lf 9150593969139103825978) (lf 7449600047) (lf 7449600047)) (node (lf 6510288969) (lf 1130511267736879112) (lf 6510288969) (lf 6510288969)) (node (lf 3244369) (lf 1071941381092343834) (lf 3244369) (lf 3244369))) (node (node (lf 1237015) (lf 7822284277342989189172) (lf 1237015) (lf 1237015)) (node (lf 434217) (lf 1080969471202246720) (lf 434217) (lf 434217)) (node (lf 1603338648727339076) (lf 1130500274231050272) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 1144040757645852683) (lf 936857581124190278) (lf 1144040757645852683) (lf 1144040757645852683))) (node (node (lf 15033704604) (lf 1116991671688314932) (lf 15033704604) (lf 15033704604)) (node (lf 12027736542807803314182) (lf 1035940071327088716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503584177088541573166) (lf 1130525566220091472) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 918820093004709916)) (node (node (lf 2751782921) (lf 1026920777310224438) (lf 2751782921) (lf 2751782921)) (node (lf 1071978771065159878) (lf 9372062999808240975958) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1720444884563509310) (lf 909801898499457032) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 7822284270745919422504))) (node (node (node (lf 112710479093893) (lf 8486421102795223040044) (lf 112710479093893) (lf 112710479093893)) (node (lf 131953275011240) (lf 105559156654144) (lf 131953275011240) (lf 131953275011240)) (node (lf 6107521051) (lf 137998105034764) (lf 6107521051) (lf 6107521051)) (node (lf 3424613) (lf 7969930279830390702118) (lf 3424613) (lf 3424613))) (node (node (lf 172041) (lf 98963160629300) (lf 172041) (lf 172041)) (node (lf 69823350956087) (lf 116555346772040) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214782563847118798918) (lf 1130496976098770982) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 7084360458003596869660)) (node (node (lf 8338730055520019054755) (lf 864791188845625398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 9150666036628746534988) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192107185) (lf 7231790284410349322248) (lf 132507192107185) (lf 132507192107185)) (lf 1144000075715526684)) (node (node (lf 97318121808009) (lf 8855473083357955145782) (lf 97318121808009) (lf 97318121808009)) (node (lf 5839167571) (lf 136347495776346) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 882782499758440460) (lf 3244301) (lf 3244301)) (lf 8265060171711282511912)))) (node (node (node (node (lf 106663500726404) (lf 9150593959243499175976) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131661) (lf 102260621770810) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 8855473108646722584676) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375405) (lf 720658410730946582) (lf 3375405) (lf 3375405))) (node (node (lf 1812111379) (lf 1026915280154820652) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 8486457142587358347328) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357932668993566) (lf 1130493676490096662) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3482023) (lf 8191327243009885143088) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 8265105214304626065460) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1035953265466703944) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227529) (lf 1130534359763107882) (lf 62129454227529) (lf 62129454227529)) (lf 819740901202378780)) (node (node (lf 125905692565637) (lf 1116992771199664182) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 8855464092651374805076) (lf 13758980291) (lf 13758980291)) (node (lf 1859763) (lf 8191075019440519381000) (lf 1859763) (lf 1859763)) (lf 6715425583125804515368))) (node (node (node (lf 11074183301) (lf 6863008545114027376684) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 9371900854828492554298) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769431) (lf 1144050653250650218) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 882787997316579350) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 8412535051706494795828) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362526773) (lf 1144019866924826688) (lf 4362526773) (lf 4362526773)) (node (lf 1859683) (lf 137999044558874) (lf 1859683) (lf 1859683)) (node (lf 3441023) (lf 1071975465952673854) (lf 3441023) (lf 3441023))) (node (node (lf 2080595991) (lf 9150593965840568942644) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 954875277229064268) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 134703328591940) (lf 16175177957) (lf 16175177957)) (lf 8265006121918684200988)) (node (node (lf 127005875314855) (lf 8486457137089800208438) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062962225558880396) (lf 117654858448982) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121032793) (lf 972852292208803848) (lf 8121032793) (lf 8121032793)) (lf 8264961092519480180776))) (node (node (node (lf 1376393) (lf 7822284272944942678060) (lf 1376393) (lf 1376393)) (node (lf 62126769446957) (lf 1035930175990972474) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043093) (lf 1130522262853320712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490133) (lf 7231871364596804927524) (lf 3490133) (lf 3490133))) (node (node (lf 12215050386) (lf 8412580087702768582708) (lf 12215050386) (lf 12215050386)) (node (lf 8120705065) (lf 9372026958916594040896) (lf 8120705065) (lf 8120705065)) (node (lf 1603338648727093284) (lf 1130517866417356832) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 756690505345335324) (lf 8191327260602071187536) (lf 756690505345335324) (lf 756690505345335324))) (node (node (lf 2617548835) (lf 7084387493895012302902) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 1144026463994593356) (lf 15503777987) (lf 15503777987)) (node (lf 17114734831) (lf 134704670769240) (lf 17114734831) (lf 17114734831)) (lf 954848888949997596)) (node (node (lf 26940786647049) (lf 1116992771199811638) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 1080987063388209242) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 972852293282758664) (lf 3187075) (lf 3187075)) (lf 8855301938875533361192))) (node (node (node (lf 112160656171140) (lf 7896161321232462676012) (lf 112160656171140) (lf 112160656171140)) (node (lf 1466419) (lf 105560230395968) (lf 1466419) (lf 1466419)) (node (lf 745549) (lf 1130525561656688652) (lf 745549) (lf 745549)) (node (lf 3359079) (lf 1071947978162110502) (lf 3359079) (lf 3359079))) (node (node (lf 729097) (lf 7822338320538517733428) (lf 729097) (lf 729097)) (node (lf 96111964126363120197550110) (lf 117653784674376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130857387704518) (lf 1130512369261789222) (lf 130857387704518) (lf 130857387704518)) (lf 810733700873879580)) (node (node (lf 55528894341157) (lf 864791190053584950) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 963886875604074580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1085498367919390896) (lf 5903633718300100444168) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 9150593952646429409308)) (node (node (lf 92919873962120) (lf 1116992771199942710) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295916739) (lf 1144050653250650202) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 1071933684510949388) (lf 3211535) (lf 3211535)) (lf 9150503887250951602216))))) (node (node (node (node (node (lf 548869) (lf 8855392010868080934952) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 864793387868880954) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 9371972933313251541088) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 7969669061156398088212) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 8855392013067104190508) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 918839883140268096) (lf 12550840499) (lf 12550840499)) (node (lf 696397) (lf 1130493676355878932) (lf 696397) (lf 696397)) (node (lf 3359083) (lf 882798992432857130) (lf 3359083) (lf 3359083))) (node (node (lf 50031738740763) (lf 9150503893848021368884) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362477601) (lf 123151745499208) (lf 4362477601) (lf 4362477601)) (node (lf 62129454243941) (lf 137999850209318) (lf 62129454243941) (lf 62129454243941)) (lf 9150395794262824747036)) (node (node (lf 99517413499043) (lf 8855301946572114755638) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852041) (lf 1035944469373599828) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 7674521149379438624776) (lf 811091) (lf 811091)) (lf 1080949679992946716))) (node (node (node (lf 4630585349) (lf 9150620980841263448104) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510409228) (lf 918836584605384762) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 118211661586583) (lf 1144039658134257764) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211569) (lf 8781397859094644441110) (lf 3211569) (lf 3211569))) (node (node (lf 14161191059) (lf 1080958476085968940) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8265105220901695832128) (lf 1499191) (lf 1499191)) (node (lf 139653010940118) (lf 1130512368188047382) (lf 139653010940118) (lf 139653010940118)) (node (lf 3375481) (lf 107759119401022) (lf 3375481) (lf 3375481))) (node (node (lf 88521223397525) (lf 1008905279020679220) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 126450951569480) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 1130525564072607792) (lf 66528037642313) (lf 66528037642313)) (lf 7527109337371195686940)) (node (node (lf 8412526037914533249156) (lf 8265060179407863906358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 9150621005030519259220) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 6494001586253917896712) (lf 2007253) (lf 2007253)) (lf 8264952085320225423400))) (node (node (node (lf 319495) (lf 8264961094718503436332) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1035930175722438714) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 1130488177992351752) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293511) (lf 7969930271034297679894) (lf 3293511) (lf 3293511))) (node (node (lf 117110136348821) (lf 9371765743541136310324) (lf 117110136348821) (lf 117110136348821)) (node (lf 532535) (lf 1026926275271098432) (lf 532535) (lf 532535)) (node (lf 15369789635) (lf 1130522264061280282) (lf 15369789635) (lf 15369789635)) (node (lf 864791188308672523) (lf 7674755369545411149892) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 6375858207) (lf 9150611980239078457396) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 9150539935839179931724) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906480301) (lf 1130525565549002822) (lf 15906480301) (lf 15906480301)) (lf 918820090991411228)) (node (node (lf 126456052383911) (lf 963870381855916086) (lf 126456052383911) (lf 126456052383911)) (node (lf 1958097) (lf 8855446079352376918102) (lf 1958097) (lf 1958097)) (node (lf 2056379) (lf 7674728314962298044424) (lf 2056379) (lf 2056379)) (lf 7084387486198430908456))) (node (node (node (lf 1155085) (lf 9371810775139363586092) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 1116994970223198266) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1117015867454570708) (lf 1130485979237498892) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162463) (lf 765703203097755686) (lf 3162463) (lf 3162463))) (node (node (lf 2214780949) (lf 9371810779537410097204) (lf 2214780949) (lf 2214780949)) (node (lf 1414164371814629402) (lf 1026932871938015304) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 6715389547731715719196) (lf 1071978764487688286) (lf 6715389547731715719196) (lf 6715389547731715719196))) (node (node (lf 12013838499) (lf 837769592289312822) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 9150593979034708475980) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913457) (lf 5534653800828964536328) (lf 62129856913457) (lf 62129856913457)) (lf 9371900838335818137628)) (node (node (lf 3288670217) (lf 9150593966940080570422) (lf 3288670217) (lf 3288670217)) (node (lf 12396716473473078755344) (lf 1117018059967332442) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3350935) (lf 675616916899020812) (lf 3350935) (lf 3350935)) (lf 1008898681950765096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150548923247225389096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 8412580091001303466042) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307415701) (lf 9371981940512506298464) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326235) (lf 891794097059708948) (lf 3326235) (lf 3326235))) (node (node (lf 2214731785) (lf 94565114265644) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 8855355995265201438784) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 137998641905684) (lf 1826911) (lf 1826911)) (node (lf 3539307) (lf 1071950177185366058) (lf 3539307) (lf 3539307))) (node (node (lf 85232590957989897410068490) (lf 8412670159695316156468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953452704) (lf 136347495645256) (lf 12953452704) (lf 12953452704)) (node (lf 66528037642343) (lf 1130511270018580522) (lf 66528037642343) (lf 66528037642343)) (lf 819740898920677404)) (node (node (lf 95119098552453) (lf 963870381587365942) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 1144030862041104468) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 8781325793804024987656) (lf 2056437) (lf 2056437)) (lf 9372026939125384740892))) (node (node (node (lf 9463472261) (lf 9150666016837537234984) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 9150503897146556252218) (lf 95119232770189) (lf 95119232770189)) (node (lf 999917878962077846) (lf 1117019159479009382) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3522869) (lf 909809593067487254) (lf 3522869) (lf 3522869))) (node (node (lf 12013756563) (lf 6863008549512073887796) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9371909865326282195008) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179345) (lf 137998776467478) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473785) (lf 108858631045182) (lf 3473785) (lf 3473785))) (node (node (lf 87971467575444) (lf 1080962874132348980) (lf 87971467575444) (lf 87971467575444)) (node (lf 46734412161093) (lf 131948912394312) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205353373736) (lf 138001997414462) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 8855274910680699322396)) (node (node (lf 56628540153895) (lf 8855355989767643299894) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 1144030862041235540) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147479) (lf 8781397851398063046664) (lf 8121147479) (lf 8121147479)) (lf 8855247895680004816936))) (node (node (node (lf 40134926016521) (lf 9371765739143089799212) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468971) (lf 1144016568389943354) (lf 7449468971) (lf 7449468971)) (node (lf 5973385289) (lf 1130496974085505032) (lf 5973385289) (lf 5973385289)) (node (lf 3195211) (lf 7969786158045244817434) (lf 3195211) (lf 3195211))) (node (node (lf 954862087519248530) (lf 9150422829054728552500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 991287) (lf 8855473088855513284672) (lf 991287) (lf 991287)) (node (lf 1035953273856082082) (lf 1130493677161185312) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1008923970718318603) (lf 972885278631592004) (lf 1008923970718318603) (lf 1008923970718318603))) (node (node (lf 6510092321) (lf 9150620987438333214772) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 9150548943038434689100) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 1130525565817438282) (lf 69826572574827) (lf 69826572574827)) (lf 7822338307344378200092)) (node (node (lf 22542605918217) (lf 9150548930943806783542) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827015) (lf 9371981935014948159574) (lf 1827015) (lf 1827015)) (node (lf 69826438225983) (lf 7969885227341442498568) (lf 69826438225983) (lf 69826438225983)) (lf 8855274917277769089064))) (node (node (node (lf 81000834017446539126980612) (lf 918828888023990316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 9372062984415078187066) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087635) (lf 1130494775330652172) (lf 6376087635) (lf 6376087635)) (node (lf 3514795) (lf 1071947978161766438) (lf 3514795) (lf 3514795))) (node (node (lf 188425) (lf 1008905279020531764) (lf 188425) (lf 188425)) (node (lf 137451504222362) (lf 116554273030216) (lf 137451504222362) (lf 137451504222362)) (node (lf 61029942616103) (lf 1130517866685792292) (lf 61029942616103) (lf 61029942616103)) (lf 8855211860285916020764)) (node (node (lf 15235080355) (lf 8855274924974350483510) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 9150621000632472748108) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792661942320) (lf 5534689829625983565832) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85769021243420)) (node (node (lf 97318121824421) (lf 9150611981338590085174) (lf 97318121824421) (lf 97318121824421)) (node (lf 16175079633) (lf 1117019159478976602) (lf 16175079633) (lf 16175079633)) (node (lf 3326217) (lf 972854491232059404) (lf 3326217) (lf 3326217)) (lf 1080956277062434856)))) (node (node (node (node (lf 1335443) (lf 1144006672785293352) (lf 1335443) (lf 1335443)) (node (lf 12483649698) (lf 9371810782835944980538) (lf 12483649698) (lf 12483649698)) (node (lf 1098995421161226388) (lf 9150666047623862812768) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309863) (lf 720658407912374294) (lf 3309863) (lf 3309863))) (node (node (lf 5436088337) (lf 8855446056262632734764) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 954868680159297600) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 1130525562193559572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408241) (lf 7969903263730184568880) (lf 3408241) (lf 3408241))) (node (node (lf 12483526811) (lf 9150539922645040398388) (lf 12483526811) (lf 12483526811)) (node (lf 5033746499) (lf 1080987063388209224) (lf 5033746499) (lf 5033746499)) (node (lf 66527500754985) (lf 1130522265135022122) (lf 66527500754985) (lf 66527500754985)) (lf 819740900128636956)) (node (node (lf 125905424130181) (lf 1035927976699035702) (lf 125905424130181) (lf 125905424130181)) (node (lf 12175256454401242972170) (lf 9150593983432754987092) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2056403) (lf 7305631303900850290696) (lf 2056403) (lf 2056403)) (lf 7527046293573482151976))) (node (node (node (lf 10000375941) (lf 810742496966901804) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 8412670162993851039802) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603593) (lf 9372063008604333998182) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244351) (lf 7453367393773962166294) (lf 3244351) (lf 3244351))) (node (node (lf 3557007381) (lf 7822239241346715402292) (lf 3557007381) (lf 3557007381)) (node (lf 100617260679318) (lf 105560230543424) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709958062240) (lf 1130494776270176282) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359103) (lf 972891874627551294) (lf 3359103) (lf 3359103))) (node (node (lf 2214846491) (lf 8486511179185817124916) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 1144046255204073544) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 16845176894) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 7822284264148849655836)) (node (node (lf 88859811120685952352403462) (lf 954863182601158710) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027697860) (lf 1008923970718351446) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523800631) (lf 882780298319216648) (lf 8523800631) (lf 8523800631)) (lf 819747495990444072))) (node (node (node (lf 1122436) (lf 9150422824656682041388) (lf 1122436) (lf 1122436)) (node (lf 1450033) (lf 9371954898024021098554) (lf 1450033) (lf 1450033)) (node (lf 8120967257) (lf 1130512367248523272) (lf 8120967257) (lf 8120967257)) (node (lf 3342673) (lf 972865486348337184) (lf 3342673) (lf 3342673))) (node (node (lf 5838921751) (lf 7896071253637961613364) (lf 5838921751) (lf 5838921751)) (node (lf 8120606761) (lf 1116998268758081600) (lf 8120606761) (lf 8120606761)) (node (lf 1603338648727339044) (lf 137999447212064) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 6641584557038233780252) (lf 972886378143219782) (lf 6641584557038233780252) (lf 6641584557038233780252))) (node (node (lf 15033958561) (lf 1144013269855191092) (lf 15033958561) (lf 15033958561)) (node (lf 12027736550504451858438) (lf 112157300310092) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13503584177088541540398) (lf 138002668781648) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 8855355975473992138780)) (node (node (lf 7046766631) (lf 1035927976699183158) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 1026943867054456922) (lf 1712209) (lf 1712209)) (node (lf 140204511707358) (lf 7969930263337716285448) (lf 140204511707358) (lf 140204511707358)) (lf 864783493472190504))) (node (node (node (lf 112711552835717) (lf 8855355984270085161004) (lf 112711552835717) (lf 112711552835717)) (node (lf 131954281685164) (lf 1008911876090298432) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232909840411) (lf 1130512367516958732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457381) (lf 936839988938145830) (lf 3457381) (lf 3457381))) (node (node (lf 729109) (lf 1080962874132201524) (lf 729109) (lf 729109)) (node (lf 69823216705591) (lf 1080980466318344264) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 1130500274633703462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 7527082315773431414812)) (node (node (lf 1351717) (lf 7527136373262611120182) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9372062994310682837068) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057660081) (lf 7674512142180183867400) (lf 132507057660081) (lf 132507057660081)) (lf 8412724189696705167388)) (node (node (lf 792726454291169416) (lf 9150620988537844842550) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107603027) (lf 139646433312858) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 8781532961585907662860) (lf 3293453) (lf 3293453)) (lf 8412634124301227360296)))) (node (node (node (node (lf 1089541) (lf 8486529186987256873000) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 102261695512634) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 9150621013826612281444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391789) (lf 738672809240461334) (lf 3391789) (lf 3391789))) (node (node (lf 1812127763) (lf 9150611975841031946284) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 954868681233039424) (lf 134152566751396) (lf 134152566751396)) (node (lf 12913288357382577635358) (lf 1130494776001740822) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3391859) (lf 1071953475720249392) (lf 3391859) (lf 3391859))) (node (node (lf 18143888236565) (lf 8412679166894570913844) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 125351439925320) (lf 15235326147) (lf 15235326147)) (node (lf 62129454227497) (lf 138000520953904) (lf 62129454227497) (lf 62129454227497)) (lf 8855256896282189807644)) (node (node (lf 125906229436549) (lf 1144014369366540342) (lf 125906229436549) (lf 125906229436549)) (node (lf 13691871426) (lf 9150611997831264501844) (lf 13691871426) (lf 13691871426)) (node (lf 1728691) (lf 720650714149552136) (lf 1728691) (lf 1728691)) (lf 7084360464600666636328))) (node (node (node (lf 13221666949) (lf 7084369473998944649260) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 963872580879171642) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288983) (lf 9372063014101892137072) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670547) (lf 8486322028001467220020) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421737) (lf 8412724209487914467392) (lf 3691421737) (lf 3691421737)) (node (lf 6913040483) (lf 1130511268944838682) (lf 6913040483) (lf 6913040483)) (node (lf 3473791) (lf 130849266532414) (lf 3473791) (lf 3473791))) (node (node (lf 4228112411) (lf 9371954894725486215220) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 138001863475268) (lf 16175177933) (lf 16175177933)) (lf 8412580074508629049372)) (node (node (lf 127005875298467) (lf 954863183674900534) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027648652) (lf 1080981565830021206) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1693419988264484952) (lf 74773770518536) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 8412535045109425029160))) (node (node (node (lf 106507) (lf 864785692495446060) (lf 106507) (lf 106507)) (node (lf 62125695672337) (lf 8855473085556978401338) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930391) (lf 1130525561388253192) (lf 136904298930391) (lf 136904298930391)) (node (lf 3359063) (lf 747687705076613156) (lf 3359063) (lf 3359063))) (node (node (lf 14362534034) (lf 8486367063997741006900) (lf 14362534034) (lf 14362534034)) (node (lf 991297) (lf 9372062987713613070400) (lf 991297) (lf 991297)) (node (lf 130307497435301) (lf 1130525562998865952) (lf 130307497435301) (lf 130307497435301)) (node (lf 8264898035527627112476) (lf 972891875701358672) (lf 8264898035527627112476) (lf 8264898035527627112476))) (node (node (lf 2885984291) (lf 837769591081353270) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 8412724216084984234060) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718439) (lf 138003205652568) (lf 17114718439) (lf 17114718439)) (lf 8265096193911231774748)) (node (node (lf 57727649128485) (lf 1144014369366687798) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192777) (lf 1117015860944044122) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139)) (lf 9150449844055423057960))) (node (node (node (lf 112161729912964) (lf 954857685043019820) (lf 112161729912964) (lf 112161729912964)) (node (lf 3691421747) (lf 1080969471201968192) (lf 3691421747) (lf 3691421747)) (node (lf 745501) (lf 1130534357749841932) (lf 745501) (lf 745501)) (node (lf 3408231) (lf 882798990016888874) (lf 3408231) (lf 3408231))) (node (node (lf 1269787) (lf 918833286070501428) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1008923970718318664) (lf 1581121) (lf 1581121)) (node (lf 130857387704486) (lf 1130514568285077542) (lf 130857387704486) (lf 130857387704486)) (lf 8264952078723155656732)) (node (node (lf 88253503491431971867082756) (lf 8265006136212335362102) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745221) (lf 8855401042256591503444) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507124760752) (lf 6124994647185017716744) (lf 132507124760752) (lf 132507124760752)) (lf 9371954881531346681884)) (node (node (lf 96768366002312) (lf 1144014369366818870) (lf 96768366002312) (lf 96768366002312)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 5903633724897170210836) (lf 3244303) (lf 3244303)) (lf 954855486019764264))))) (node (node (node (node (node (lf 286739) (lf 9150539916047970631720) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 7527136375461634375738) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544182333624451366932) (lf 1035951066711900256) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162395) (lf 675621314945531924) (lf 3162395) (lf 3162395))) (node (node (lf 2214731789) (lf 9150539918246993887276) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 8265060184905422045248) (lf 12148170915) (lf 12148170915)) (node (lf 696349) (lf 1130494775867523092) (lf 696349) (lf 696349)) (node (lf 3391851) (lf 8781541985277836836906) (lf 3391851) (lf 3391851))) (node (node (lf 85231410240267290920763402) (lf 9371864822732938641460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953452704) (lf 126450683035720) (lf 12953452704) (lf 12953452704)) (node (lf 66527500755045) (lf 1130534359494672422) (lf 66527500755045) (lf 66527500755045)) (lf 9371756723147742019612)) (node (node (lf 125905692565667) (lf 9150449851752004452406) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 116555346821204) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 7969669054559328321544) (lf 811059) (lf 811059)) (lf 1116978477548781596))) (node (node (node (lf 1409392645) (lf 1080956277062713384) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 8265060181606887161914) (lf 97318390292645) (lf 97318390292645)) (node (lf 999917878962176198) (lf 9150666049822886068324) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3309873) (lf 765694407004733462) (lf 3309873) (lf 3309873))) (node (node (lf 10403111059) (lf 1144008871808679980) (lf 10403111059) (lf 10403111059)) (node (lf 4228309031) (lf 8486466149786613104704) (lf 4228309031) (lf 4228309031)) (node (lf 1843297) (lf 1130514567211335702) (lf 1843297) (lf 1843297)) (node (lf 3408249) (lf 1071964470836232254) (lf 3408249) (lf 3408249))) (node (node (lf 88521223397517) (lf 1026919677798596660) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 1080990361923141704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 138000521297968) (lf 66528037642281) (lf 66528037642281)) (lf 837755298638151708)) (node (node (lf 8412526040113556504708) (lf 8412634131997808754742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 9371981933915436531796) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 7453232278088559411208) (lf 2007221) (lf 2007221)) (lf 8412526037910170271784))) (node (node (node (lf 581639) (lf 8412535047308448284716) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 102261695660090) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 1130491476527284232) (lf 66526963769429) (lf 66526963769429)) (node (lf 3342663) (lf 936831192845123606) (lf 3342663) (lf 3342663))) (node (node (lf 117110136283269) (lf 7084387492795500675124) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705079) (lf 9150611986836148224064) (lf 8120705079) (lf 8120705079)) (node (lf 15369789603) (lf 1130525562596212762) (lf 15369789603) (lf 15369789603)) (node (lf 1008908577555300359) (lf 909834883848290372) (lf 1008908577555300359) (lf 1008908577555300359))) (node (node (lf 1318945) (lf 9371972909123995729972) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 9371900864724097204300) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080994217999302828) (lf 138001997692998) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 954848888547246108)) (node (node (lf 126456052375714) (lf 8412679167994082541622) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663175) (lf 9150593984532266614870) (lf 1663175) (lf 1663175)) (node (lf 2056429) (lf 7969876220142187741192) (lf 2056429) (lf 2056429)) (lf 837761894499958824))) (node (node (node (lf 42334217805837) (lf 918828887084433452) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491159056) (lf 1144016568390074426) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136354006221012) (lf 1130488178260787212) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211615) (lf 792724800862027814) (lf 3211615) (lf 3211615))) (node (node (lf 1543675913) (lf 954862082686779444) (lf 1543675913) (lf 1543675913)) (node (lf 1414162721943142426) (lf 1080976068271767624) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820014244) (lf 137999715647524) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 7527046286976412385308)) (node (node (lf 15235063971) (lf 8412553067204515938358) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 9371954907919625748556) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856716849) (lf 7231754255613330292744) (lf 62129856716849) (lf 62129856716849)) (lf 9150548916650155622428)) (node (node (lf 7046832169) (lf 8486529194683838267446) (lf 7046832169) (lf 7046832169)) (node (lf 12396716473473078722576) (lf 1144039658134208602) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 3482023) (lf 6272586616372495335436) (lf 3482023) (lf 3482023)) (lf 1026913080728682536)))) (node (node (node (node (lf 1204357) (lf 1008898681950912552) (lf 1204357) (lf 1204357)) (node (lf 11544125602) (lf 8486367067296275890234) (lf 11544125602) (lf 11544125602)) (node (lf 1098997070630109380) (lf 1080987063388291168) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178789) (lf 936830093333495828) (lf 3178789) (lf 3178789))) (node (node (lf 3288473609) (lf 1116987273641672748) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9150503900445091135552) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 1130512368053829652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3285391) (lf 972874282441359408) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 8486457135990288580660) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953452704) (lf 139646433181768) (lf 12953452704) (lf 12953452704)) (node (lf 62129454243913) (lf 1130512369530224682) (lf 62129454243913) (lf 62129454243913)) (lf 7527091322972686172188)) (node (node (lf 125905692598437) (lf 100061598515254) (lf 125905692598437) (lf 125905692598437)) (node (lf 50032947060803) (lf 8412724220483030745172) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007251) (lf 693629116385280008) (lf 2007251) (lf 2007251)) (lf 9372062967922403770396))) (node (node (node (lf 10000343173) (lf 9372062974519473537064) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 9371864826031473524794) (lf 97318390243469) (lf 97318390243469)) (node (lf 999917328870719638) (lf 1144040757645885542) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3359035) (lf 972859988790198294) (lf 3359035) (lf 3359035))) (node (node (lf 14161240211) (lf 7084369478396991160372) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1008911876090445888) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025179297) (lf 1130534358420930582) (lf 123710025179297) (lf 123710025179297)) (node (lf 3187075) (lf 1071965570347876414) (lf 3187075) (lf 3187075))) (node (node (lf 87971467575436) (lf 1116991671688183860) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530505183301) (lf 136347495776328) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 138002265882686) (lf 61030076604459) (lf 61030076604459)) (lf 9150422815860589019164)) (node (node (lf 88858040197222780681601030) (lf 9150503894947532996662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 9150666041026793046100) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 7969759126551875895304) (lf 8121147447) (lf 8121147447)) (lf 9150395800859894513704))) (node (node (node (lf 4899282953) (lf 7084387488397454164012) (lf 4899282953) (lf 4899282953)) (node (lf 4228243495) (lf 8412724206189379584058) (lf 4228243495) (lf 4228243495)) (node (lf 8120901717) (lf 1130500272620437512) (lf 8120901717) (lf 8120901717)) (node (lf 3178833) (lf 936833391868379162) (lf 3178833) (lf 3178833))) (node (node (lf 954862087049461892) (lf 864790089333997620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532533) (lf 9150620994035402981440) (lf 532533) (lf 532533)) (node (lf 1876069) (lf 1130494776672829472) (lf 1876069) (lf 1876069)) (node (lf 126450683035659) (lf 1071964470836527172) (lf 126450683035659) (lf 126450683035659))) (node (node (lf 123708011454621) (lf 9371981916323250487348) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 1008918473160212556) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574823) (lf 138002266128458) (lf 69826572574823) (lf 69826572574823)) (lf 8265060165114212745244)) (node (node (lf 3288670247) (lf 9371909859828724056118) (lf 3288670247) (lf 3288670247)) (node (lf 1958087) (lf 9150666042126304673878) (lf 1958087) (lf 1958087)) (node (lf 1720444884563640414) (lf 891787499989942280) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 864783492264230952))) (node (node (node (lf 81000834017453136398098442) (lf 8265060173910305767468) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132504104607913) (lf 954868679756546112) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087627) (lf 1130496974353940492) (lf 6376087627) (lf 6376087627)) (node (lf 3375461) (lf 7969876236634862157862) (lf 3375461) (lf 3375461))) (node (node (lf 729111) (lf 1026919677798449204) (lf 729111) (lf 729111)) (node (lf 35738356244535) (lf 1008922871206674504) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 1130525563267301412) (lf 57731273252903) (lf 57731273252903)) (lf 9150359765465805717532)) (node (node (lf 12013887651) (lf 9150422830154240180278) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 9371981929517390020684) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792259289136) (lf 5903624711100845686792) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1080949679992815644)) (node (node (lf 92919941079177) (lf 9371972910223507357750) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353741) (lf 1144040757645852762) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765)) (lf 1116985074618269736)))) (node (node (node (node (lf 1597587) (lf 1008898682622050344) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 918836583665827898) (lf 1417261) (lf 1417261)) (node (lf 1098997070629994644) (lf 9372026976508780085344) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195179) (lf 7969714098252183502870) (lf 3195179) (lf 3195179))) (node (node (lf 5436219409) (lf 9150593961442522431532) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 8265096213702441074752) (lf 3557072917) (lf 3557072917)) (node (lf 12913153249393756520478) (lf 1130534358286712852) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3441009) (lf 7969930285327948841008) (lf 3441009) (lf 3441009))) (node (node (lf 102265051635858) (lf 9371900851529957670964) (lf 102265051635858) (lf 102265051635858)) (node (lf 13356277955) (lf 1117015860944044104) (lf 13356277955) (lf 13356277955)) (node (lf 57731273269289) (lf 1130525563669954602) (lf 57731273269289) (lf 57731273269289)) (lf 8264961085922410414108)) (node (node (lf 99517413499013) (lf 100062672257078) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328519691929477130) (lf 9371954912317672259668) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2056371) (lf 7674566185375712411656) (lf 2056371) (lf 2056371)) (lf 8855211866882985787432))) (node (node (node (lf 11074117765) (lf 810742498040643628) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 8855392020763685584954) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882133) (lf 1117024657037197418) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277119) (lf 7674728322658879438870) (lf 3277119) (lf 3277119))) (node (node (lf 5704491029) (lf 819754094268170292) (lf 5704491029) (lf 5704491029)) (node (lf 12282282134) (lf 1080969471202115648) (lf 12282282134) (lf 12282282134)) (node (lf 123709957996704) (lf 1130496975293464602) (lf 123709957996704) (lf 123709957996704)) (node (lf 3383707) (lf 114356189265982) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 1008905279691817012) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 1144050653250650184) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630361895557480490) (lf 138004682096702) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 7896071240443822080028)) (node (node (lf 100616656707747) (lf 8265096208204882935862) (lf 100616656707747) (lf 100616656707747)) (node (lf 936861435992506508) (lf 1026938369496268886) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798679) (lf 891787497708175368) (lf 7986798679) (lf 7986798679)) (lf 7527091329569755938856))) (node (node (node (lf 11275411588) (lf 9371783753541599313964) (lf 11275411588) (lf 11275411588)) (node (lf 35737416605737) (lf 9150611983537613340730) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901705) (lf 1130514566271811592) (lf 8120901705) (lf 8120901705)) (node (lf 3391829) (lf 7674728328156437577760) (lf 3391829) (lf 3391829))) (node (node (lf 84023517546408279781031942) (lf 864790090541957172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 991285) (lf 1144019866924957760) (lf 991285) (lf 991285)) (node (lf 13134550210374361710628) (lf 1130512368859136032) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 6715371533333206204444) (lf 8781623065464292442182) (lf 6715371533333206204444) (lf 6715371533333206204444))) (node (node (lf 123158188531868) (lf 9150666023434607001652) (lf 123158188531868) (lf 123158188531868)) (node (lf 12027736550504384708614) (lf 1080976068271882316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203907735783) (lf 1130534362313244752) (lf 140203907735783) (lf 140203907735783)) (lf 9150503880653881835548)) (node (node (lf 57727112241161) (lf 100062672404534) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 1035951066443415642) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114808558) (lf 936823496263729160) (lf 17114808558) (lf 17114808558)) (lf 8412580081105698816040))) (node (node (node (lf 112711552966797) (lf 9150503889449974857772) (lf 112711552966797) (lf 112711552966797)) (node (lf 131954281685160) (lf 1026926274868215872) (lf 131954281685160) (lf 131954281685160)) (node (lf 794715) (lf 1130514566540247052) (lf 794715) (lf 794715)) (node (lf 3506533) (lf 8781587019075087368230) (lf 3506533) (lf 3506533))) (node (node (lf 270345) (lf 1116991671688036404) (lf 270345) (lf 270345)) (node (lf 69823216705583) (lf 1117009263874179144) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118569510) (lf 137999849865254) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 7822230220953321111580)) (node (node (lf 55528357437477) (lf 7822284278442500816950) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 963886874530332756) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124990160) (lf 7969660047360073564168) (lf 132507124990160) (lf 132507124990160)) (lf 1008892085552283676)) (node (node (lf 96768366002340) (lf 9371981917422762115126) (lf 96768366002340) (lf 96768366002340)) (node (lf 6107619411) (lf 1117024657037197402) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 936825695286984716) (lf 3326221) (lf 3326221)) (lf 918826690074476584)))) (node (node (node (node (lf 872488965) (lf 8855464068462118993960) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 1080966172667084858) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440941) (lf 6272640665065582018582) (lf 3440941) (lf 3440941))) (node (node (lf 10134659219) (lf 1035922479409578028) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 8855392024062220468288) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101321431) (lf 1130496975025029142) (lf 15101321431) (lf 15101321431)) (node (lf 3424627) (lf 891820483057057854) (lf 3424627) (lf 3424627))) (node (node (lf 18143888236557) (lf 963869283418030132) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1080989262411497544) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 1130512369932877872) (lf 66527500738633) (lf 66527500738633)) (lf 9150404801462079504412)) (node (node (lf 6641602578041397330052) (lf 7822338321638029361206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 9371972926716181774420) (lf 1679437) (lf 1679437)) (node (lf 1126034062429536434) (lf 6125057697579801018376) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 810740296735686696))) (node (node (node (lf 13221798021) (lf 7527091331768779194412) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 9150548933142830039098) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882121) (lf 1130480481410842632) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162439) (lf 7969885235038023893014) (lf 3162439) (lf 3162439))) (node (node (lf 117110136283283) (lf 819754095341912116) (lf 117110136283283) (lf 117110136283283)) (node (lf 450613) (lf 1008911876761583680) (lf 450613) (lf 450613)) (node (lf 7181475939) (lf 1130512368456482842) (lf 7181475939) (lf 7181475939)) (node (lf 3506559) (lf 7674737355146901635140) (lf 3506559) (lf 3506559))) (node (node (lf 6375596059) (lf 8486529193584326639668) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 1130534361507938372) (lf 16175177901) (lf 16175177901)) (lf 864776897476165660)) (node (node (lf 100066833784994) (lf 8855392018564662329398) (lf 100066833784994) (lf 100066833784994)) (node (lf 1712331) (lf 1117010363385856086) (lf 1712331) (lf 1712331)) (node (lf 2040052) (lf 1071931485487349768) (lf 2040052) (lf 2040052)) (lf 819747498272145448))) (node (node (node (lf 221195) (lf 8412580083304722071596) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 9150620990736868098106) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930389) (lf 137997836943368) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424599) (lf 972867686445547556) (lf 3424599) (lf 3424599))) (node (node (lf 117659959222418) (lf 864790091615698996) (lf 117659959222418) (lf 117659959222418)) (node (lf 991273) (lf 954875276826345544) (lf 991273) (lf 991273)) (node (lf 1099008066820260036) (lf 1130534359092019232) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 8412471988117571960860) (lf 1071971067906293840) (lf 8412471988117571960860) (lf 8412471988117571960860))) (node (node (lf 2886000675) (lf 7527109351664846848054) (lf 2886000675) (lf 2886000675)) (node (lf 15503909063) (lf 8486511192379956658252) (lf 15503909063) (lf 15503909063)) (node (lf 139654084813030) (lf 138003608305758) (lf 139654084813030) (lf 139654084813030)) (lf 8412670146501176623132)) (node (node (lf 2751766537) (lf 8412724203990356328502) (lf 2751766537) (lf 2751766537)) (node (lf 53331750363153) (lf 1144037459110920282) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 7231799293808627335180) (lf 3227907) (lf 3227907)) (lf 9371810772940340330536))) (node (node (node (lf 112161730035853) (lf 8265096202707324796972) (lf 112161730035853) (lf 112161730035853)) (node (lf 3959857203) (lf 1116998268757803072) (lf 3959857203) (lf 3959857203)) (node (lf 794709) (lf 1130485979774369812) (lf 794709) (lf 794709)) (node (lf 3424615) (lf 972870983906476074) (lf 3424615) (lf 3424615))) (node (node (lf 32437673631771) (lf 8265060178308352278580) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592305) (lf 1080981565829988424) (lf 4362592305) (lf 4362592305)) (node (lf 127008761233574) (lf 1130517866820010022) (lf 127008761233574) (lf 127008761233574)) (lf 8412526031313100505116)) (node (node (lf 95119098552483) (lf 8412580088802280210486) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933166948361) (lf 9150548947436481200212) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506990543024) (lf 675614715057192968) (lf 132506990543024) (lf 132506990543024)) (lf 9150611967044938924060)) (node (node (lf 96768365985928) (lf 9150666024534118629430) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430134467) (lf 1026943867457142880) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 675621312126959636) (lf 3260687) (lf 3260687)) (lf 8265096200508301541416))))))
set_option maxRecDepth 524288 in
private def p28675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a44fd851913f13f562c68597053a0b3c45f49e1937a11fc4f04fd38b1a165c15582bb058e33dc0f6829d1fa5212e2c685970b8a3bdc42982691422212c0d482b312d60bcc65182ab057633dc46581ed053929ee27e83cf09fd212e7f28cba843b29ec4258fe304393f46179896a843b32ec2e282170b1a165c7f28a11042232dc7ea8fd119660a7410e8fdf11963f5c6334fd5842e171465d8fe5042232dc2cb896b1faa07b41584fe59dee16342cb85c505e625ac15881ed053a16fc46582d114c93f8e2e2859703520acc4b5858d0232028414f82bf119529ee4258fe3042e3f6c0d48ef70b2e171418482b3142225ac1798d1d1a160c1410d8a7b19a93f8e42585c5197632e41848fe185fe28427efc58d0b26171c0ba84e08ba716cc24985d29097212c65d8f31109632ec0d48fdd994602840748c8c9fb717141084fd38b7e254a53dcf5f18e5212e42582170b8a29ec0d481190422028464f80e919113f360d4858d0b2e171415988bf053e3f2e050811894f7085c2e28211196d212e7e58fd31f9a0bc47ea82170b1a165c4258a7b03da0ac42df82d713f529ee2c685970612260c15881bb159616fc6648ad50a2629ea425c58d0b2e212c18488df1306064c1588ac503762b2c2df8cc91fb3141c56a484b8b1a165c0f682b10b7e33244c188bf13f609bc0c9884b0a3227a27eac2170b1a165c2c985c719660874633829d1faa0ac40dd85bf199213847eb89411292141c4a94fd7842e05ec14b8ac519023d9c1854fd5930622fc18582971ece32027e6c5c313fa3f342cb85c3056207b465c830905fe2b5a7e9cfcb0b860bd41778ad71f9a3f4618481ed1f9f0a9c65a4fcd8b1a165c2c985c30b8e32cc786895502f613846124fcb9f960bd42e1858d0b2e17142df81191876028414f82d712a93f2e0d48fcb05e206a42cb85c50566275c4c1830b022a053c23b89e09f97165c2e182b313f93f267b3830e9f8f08646594fc58922331a7e1c5c51f8332ec0d48ca3023202840738c8c9f7f0a0417a82e49f7b32dc2978cc09f77073c67e4fb1839e32d277acef51889320e7c381c919e6343c0d984ef1a31318e01780588247320c0918c63023a319a091c123023e3202641cc831962048463442658b86157c2b082649f4f3ec47d38c6e9f7334441e38d0e9f6f057c27881b49f6b1a8c3094fb3811e022461f4fb1843e086c6714faf8d4617aa7d6cc57078e3152302c52f19f9035e02180830c0a035a317c6b70c5d351e27684f11a8d3eae15589f095b7170c5658adb0a9e2b5a7d4c11b02113e9e10c8c6a9f4b170c4fe89f90a9e27c27d1ccfd09e235027a2cf4504c53e8665a8cc109e20f1c65f4f9f8c22054a7cecaa50cdd3e6e6a183cd1aa53e6601b80789f2f3d4463746278c4e184a7cac14f061d3e4e2a68bee9f2317e435785ee9f1f00e403e4f6d805a01e2322c5c50b8629842a68a5a8c230154301c02d005e04c22edc01f0bc601440d885e90016176c31f83528bcb191c04185e50c05178e30886150bb6178c2f486451ed93da67b482470b8a3dac65b8d0f1a2631342b38beb14ba04142f0c0830bf217f42ed85e10bd2190c7b6cf6d00a13e3604183530bfa1a8c3214f8b845a08427c4c6150cd619127c3c045008e33ea7c2c15904293e0e0af81b09f03080c52e4f7f862a106c1ab4f7d802a08527bdcf5f19a53de669083c71a3d3dde0178054904f0f1c6a247cd904e080c3e6426584ca020a7bac03100ad3dce3588624909717144b6884b040627e256dc5c315b62b4c2a88acc9ee3024c1828f469edf0c1466e46058c0a189e35185fc84cb180413285e30c4d3db600283529ed7017c0308cb69ed3025c0478c589ecf04ac7a04f658b8a3d8e0b482149e133c241304f6184d2015a7afc1271ea93d760f780569eb708fc7acc16304293d5e01680569eab171408a4f53813e036a7a8c02d00a93d3e0a784b69e9b1ae4343c6b30d0d3d2630a80830bc618020d4c5c51e9106860d0801103513d2e0af81ae9e93029c08c4f4784c23d1604186230d5e17e27a1c11b023a047c64b8c7d1e8300d403c4f3f9a920f1c6a84f3d82c206fa34cc40d019d179e2f386989e77171c2c9858d006200cc2724f398b521744775ceeb0b793cde0098019033d3cd601980569e67064c7864f318b8a0462797c3cd08513cb61e08f2b879a12ca2ebc5570bad05b62d2845b0b8105ae0b5816d0b3d3ca62d285c89e4f16ac28985bc8c531acc3144f238b4e3c8a792c5b7069e1072791c283053d3c86780801a9e3f16d42e9469f8d3e162a78ec5c30bad3c6e2d085be9e33053c25c465d8d6e197278bc5c505d60bb4148820e9e2b005400b84cc9e2705c410746b58b9e15a435a86b70d253c462d1840e9e1f003c00b83449e1b169c14e4f0b9e1637541b68dcc9e173c146eb83711b950696064801503493c2630886af0c453c1e2e185c89e0b0e0c1b58dce9e070a1414e4f0182ca059c2cf4eff87a215da77ec0a508053bee04f80ca9df316842e04ef78b8617145334ef598ae11d462e4ef38b4e064c273458f87fe10042ce858f053a3bc60ce818900353bbe35386718d6619c2776c5450b913bae3528aa58d6e1ad2057c0af022529d61fd83fd003529c614082ef05c510ee538843b087e29d2538ca7108a22a92774c25b04413b9e1ec83dd16c9) (q (ReplayFast.packedGroup 6 0x372672c04102b2002c001815f06a601446728cfc823b046c08e811f19223d0463b5019a02e406280dc3c51aa540661e78d40a02f01042e28d111a963d94048821506de33f40b1824f19d6405604181cd0046404e2fe8faf00a1012e0258b0ea023358420d8caea01f16541a6842f0b86342c64f8d171a36106c2e68bc0a01b0efc6a9500b9a2e344c23a83bf1a213d0e66f8d371e860b8410b810d000e081a804ccab08ea329a803cd6108ea3cfa2efc6a30bbd40067e29000a00b34b469983c708ea34ba801cfb908ea345a800cd0b049a34da15ecf6b0b8617148008a4d021a027415e50018c720b8464f8d170b9a106c24e4fff807201e27feccd1023a322217dc39f07c107160e28271054a0bf417d4ff58082004400e8ff49ff718947de8cca9ff331dc63e84751fef14bc1cc4fc584963f12672c1c919c93fd602881c903813fce2978473148d0e4e12582e10012002c0868393041507a60f483750bc301042f04ff18b9a027423a8109090612627f7c41b01ad3fb618182e1109d3fae7e882451a153d660418f450bf21abc3118f591a1608646734fe99ed632dc0af8f489fcf3f9c128825319ed3f9e683824f1a6d3f96137830c904f209c6a64fe38b86342c68885cd08ea2fba7f0c52f148d3d267a481b09fbf074c0d8469d8d661a742c545f580d217d430a4fdd82be0b8410b82069903170c2e28c8105de0bcc5264fd98b8617144bd8abb05ea282a7ebc2e105f53f5620c84a709493f4e68d8ad319e11f2e3e58cb88d9b1654030806319a234447dc83c7077e106c21784b71a2612ac3664fd18496090468e4fcd8a5e35327e2c2531a353d6618182669def0aa46974ce589d20702642c4ab07cd189e31381b29903170c2e289dd05e22592631c5c519ca3d6468446398c72332a569c16315a5108621080dc8c730b8468d460b827a017c30542298b8a08a4108460b85f6041c31c866b0c1530e67c88082985f34241708d1c95a71714113821293f700ec0b0819e926f164c53d48a785c2081a430c061040d214e2ac85930b8e13ec1e085768c631acc3184625843a06a46178178843b1894640821d0392318c622821d03d63322415c5970561205e32a85f78c7617da2fac66b0be9204600f802318ce1f2e659822f04e11efe1178f988c4b08740e480f300b6311215eccab0b9a32ba0bcc1790f7e189417a87cb043a16342cb85c3053e0af44aa417982f21f2c4088c81035203b463f481181e605e60bc87cb188a31040d480e9188505e63e5821d039216342cb859500a600c40198f3b054210544f488bf137a05e405c8c84822f003c0168133022d1f2e31285c50f96028408b812515a60c2c45347cb843a07247a98c9901da318c62247bf8f7e204464c8f530f9520463e587d981423cc23e5c5c50b1a165c3e5829f11951f2e2e2896b057a08723dfc5c512d60aa4312c625043a32ec1698fcc8c4b0b2410e45c188ee24da10ec58d0b2e171410e86250fb21f2c08c80a10b821efc15d829f0f5517062e080d3185d189631287cb8f9632ea312c625043a20442e28115029e11dc40b47cb8b82034c2e2821d0f96170c415859705ea214a354c6ab0d51170631285c5043a1f2c40885c3105616342cb85c10f560a7c14e803b10c220a417a87bf1f9a0acc04f805301ba311407d8cc50842331c2488817029e116477d4861843a17143e585c310561f641788829997606a465145c18b8a170464c8119001e028463f80f300aa310a2e0c1a9043a20442c682d71052170443084791005218610e88110b8620ac22f845b102e12947e246258b8a08743e585c31056189417888608d7f198433686be8caf1acc32b46258c4a3352430c30b0fb1189665d81a90c49214e15987be8c4b03ac651421d843a212c42981a913f6328c3128cd5026e010c68e85c5023200544308d0b048201847b848618b8a0852312c9fb0c4a06a42e281191ebe005405082150b1a165c2e3823b10c20acc14f8849057620da312cd1d0b8a0bf41868119022a3d7c00a80a1023631cc646805d0112009c03485f10d6218941308241184b085468549fb835230944fd8c2f8b2e0aca612c59705662b4e17e85c515a63f4477b49fb8612229e2e289fa913f159c531485390960874429889f1969214e65d85c30b8a3d9461281bb185e214c45382f106122182617ccb9197616342e38239031e0c242df8cc905fe2b147ec8aca984b32e465d85c506120bfc4fdcad31421227e42581ab0612212c65c8cbb0b8a3f8465d859705622b4a44dc0450b8a3d2c0d78f85196d212e10e884b0b1a165c2c985c30b8e27ec65d889b04d609a4569889f05e230e415881ed037633242708c2f0a0a309244fc84b13f632ec44d826915a609ac2cb889f15b706ec158489f8b86157c56d8cca913727ec65d884b0b1a165c2c985c30b8e229c17882f510c2212413788a5056207b40dd8cc909c2227c282889a95a7170c56982ef05ea2b5a569c5c313fa0bc44c149fb8352212c2cb85c30b8a0acc4fd8269114e212417a8fdd023127ee2cb82b31096170c4fd826b114e212443082f11fa6328a4fdc5970566212c2c685930b86171c4fd898315a62b5c17a8ca3055633dc0f685bf09c234d456a8519158927ee2cb82b31096170c4fd82f105de27f24fdc597056616346518fd310923f540c785bf1a6a) (ReplayFast.packedGroup 6 0x340c20d8c9c943b357c20d8cac81c7165c50e82b101c5287609e805f0b8a005404c809f042a043408482e11ff9041e09e810100be002418a810d05c2405a080d00b020e0404048838e8c8b04d466a438f878634c2126c5610b861714533854f04a10406083900b079a34b4083900b07860404698420b8bfa1a8c32185f90d5e193c1b780410b860c54814835109e2106467a84a50ace082a080c10720160f24697824d020e402c1e88d3702020dbc1c7424da0160f240838d2f00be041c80583d11a6e04041268041020a020c2fe86a30c8617e4357864f06de170c18a902906a2106425284a707ce153c822438f8b8a14bc50e4101820e28a480583d10786171c080857b06de041c69b83c9079a03f42c985c50a0601241088217048e041412884f114d633d2128c5c50c8a2972123c24700be01041c78d2119fa07442b38f44848f091c1288cf4809301040248d0919e607442788f688203041c0808a299eca342a080c10720160f4469b83c9079a0f0c2c98503020234bc2f88651020e31ca2f8c5c700ca0e941dc85c30b8a28ac517855114510406083900b00be041408185f100d60404328c2291a150406083900b07a234dc1e48c6f020231b22f8c10720160f4469b83c91a2233f4080c251020101ae00f8315074a01ac2f985f10d461ac4321865119f1041e805810701223f54824c3c3079a350a7ead00b07923f52672cd4b1aae14bc672503d8786348a81cc3c3205f31e41148d12a043346c1148c7c9fab041c0488085011e402c2e283c31a02352c6918c790452344c170852f143a02441ba8d5499cb0d342c985c5209233fa083d00b0792041a635c30314211a661f7857e820f402c0838c6a841304f402f902e823b0f341e88d48820f1a64125805f027a010404185fb0d62185c10484730bfa1a8c32185f90d5e193c2f482e120160f0c6a5836f19ca081c10b81071a42159c23d83e2820f0dbc02f813d0082020c2fe86a30c8617ec35886090bf21abc32785e9020e40e4815410780be0104002800900a2041c0e4811b023a09cc66c856102a6082e25383e68413402c1058fd50d32092c02f813d0082020c2fe86a30c8617ec35886170c1217e4357864f0bd20b8480583931a020dbc8148cf909d20e7c1c883a51fea082410b83d100fa31f2105d00b04163f561e88d5084171a64125805f027a010404185fd0d46190c2fd86b10c2e18242fc86af0c9e0b8480583931a0233e41c8820b02be0f446834d0187860f446ab4cf98082170c1b783511faa0f8234cd00b0792414c129813d2016017c02080830bfa1a8c32186991eca344482b8ce19eca0f0c689902909d6346234cd05304a604f4805905502021a64635c473079a350234cc25300be04f402080830bfa1a8c30985c5069a0e3c67e8fa3207a34821c7c05f0082020c18a838f19ea076e2fd86b10bba17e4357860f0bd2017c02085c50422085410b8011002a05640b18ce10046076c006817d00a2026c14a837306d2321c680869919f10e3e02080830bfa1a8c32185c509e240a41e182151a460564810410180be0104041900b0b8a2b4c1148211042a085c0ac8101079a35042fd86b10bba17e435785ef00be01046748c7500460e3a080c05f0082020c2fd86b10bba17e435785ef18d6008c82c8cfd18da0c540805059808213c40e68f4898d717ec35885dd0bf21abc2f7805f008233ac6358315003e04060808068a0ab094c02f813d0082020c2fe86a30c863444679905520af0f34687505589e240a41e18d12a0a7402c1e88d1b1eca341c7f3813d00be010404185f90d5e17a48288d2903a23e2c1e68d489f173e2c1b783c31aad3e2e02085c500a2007c0118c7d1f1633c2828c5fd0d46184c68d8f651a0e3f9c02085c51fa607340ad8215035e005415282ad01b632ba827c245049e33d2826c0410b8a33ec6878d1f207b08540e881590361405e1e29016a05f0274816c2ad01ad402e8178471205a402c699900da01a017c09e82e120794036048900c94d7170c2e385c507aa159c2bd8a6b0aa2298a81ec3c7209a35846a2824d0082020c2fc86af0bfa1a8c32185fb0d62185c32783bf1aa640f481584eb1abd40f6126831100160e74105839f207a15341f1500b88e240b402f8d17201634cc09e904ea017402c816504d878e41346a2504f878e351480a904d877e0dbc6a9504b9a0635842c985c51a8a4126281904189e2296a1c7d03b00d20e3c080c1010019154e82085670aa6411e020836f05f6152c82342fb86de010417d504787ce0f8c247839f06a20c441ce50458b86410e2a58b3085f740ac1aa8311091e0bec1ce504180820dbc24a849106a20f84188839f073940fe0208d071a9234a469f81d1004a0da4028503d8b8a170c511500b811e0214048900b077e348c1148c78a077007c03650378c0219ac3488d51049a0b842e683c11a82354481b85610aaa40e62758d4ea06f170c2e28a670b2629ac2a584fb14c140d66a885930b8617142818fa314c140ce6a585c30b8a12dc66c84ab14a940c61538cfca05f0f2c81641e9811e07a2816c47108e63532814c041062a40a2815c04120530dbc1a95027842e3e3a80ac0410b8a3d9410a8d0302c6093c80a8ceea04b023c0428c70a027404c04150238c9e0f8a810c1d11e91407e63b823b1fdb086c7f6501d8832))) (q (q (ReplayFast.packedGroup 6 0x7c0a98c89025631ba2f5c05f00820f9c32986550c9e1a8c31d86af0bd6183433280510932000417b810c804b0f540a384ab096e189a00ec36f1eca010427490291a3218fc0f586af0bd2014407b80ed01f603cc00e801f004a33e464f8d15191231bc686812b081a3bea69cc36f07960f440028f650202017c02085c30bf217ec08386af0d6213a42f4864f0c12157c7fa856107c60f9c69c8d331a2e357c17081eb021a00040284d39873e170c1e5810709d2157c2fe86a30c860dbc08080411ed23e146978d35062a0e940f5835118e6124c69c4f858202170c2e28a2905c2124c5264f69873e170c1e5810709d2157c1b783d50202017c68590191a3228a41d281eb092631bc69cc81504d601f267cccd504963342323cd330496345a313c5c30b8a29045ef8bd9040a0bdc68541078bfa1a8c32185fb0d621824814902b020e34ba14ac627010505f61248f4a800b00140be82950c1f0e3c6994295827e00140be8d3119ee017c02083bf07820f146978d2d1fce34dc18a84f1010617f4351864306a60dd469a417d800a05f408085930b8617141e183cd07a20f24680904919fe352c28184f117d229145f7852f05e2153482a8ab317d609b4108417d827a0014080805f0082170c2e286471fce020c2fc86af0bde183c67c8ce90782354c67f8d570b9a29341708d13205e2b4c10a8211003e33b4008801502b2085c0e6817d00d20a5405a811b0192324a67cc13d00be010404185ff0d1e19a408085930b860d342818cf91a06341c2e68fdd17de0d3c5874cf9827a017c02080830bfa1a8c30981010b86171467c84f1148a2fbc17082f50b9a345c7c281b499f304f402f8041010617ec358864d0c2e18240808d611aae41441df9037199f0b84656c39318db042c533c4890729191e09e800500be01042cb83cb078a0f3c6a58d5319fe350c18a824f010617f4351864300163dfc1ab8ca9072f1064323400b89de3552002c00519ee002c080805f079a0f441e48d2d1a6e34bc27883152052082432086b10c99001609e800b0202017c02083cd07a20f247f380830bf217ec2fe86af0d621a8c327864d0c86001467d8cfd1a0e0c546368cf8800b017c09e8041010617ec358864d0c2e17e435785ef07920f3408085c514ce0dbc08e8d41199e0e5c1ca852f000a34e2533c05f027a010404185fb0d62193430b86090bf21abc2f483d10b260f3428183c90202299c6a08ccf195a0e52533c05f027a010404185fd0d46190c2fd86b10c1204042e28a6705c204345228099001202742788351203a32ba533c05f027a010404185fd0d46190c828905509e22b4c2f09029039a33aa084c041010617e435785e900a2000c7a4400b8212040402f8041001634cc696813f078e0f3c6978fe71a6e020c2fc85fb0d5e1ac42f7864d041200145338d0b1ab314bc1d1839694cf1714114821118e6085c1d2806c84133fdc1ca8d0b074a08a4639400b8212040402f80410b86171409e8f691fce020c2fd85ff0d621a3c304864d0cd233a41e38ffd1faa34fc005820905c23fdc52685cd1a9908261ea85c30b8e08242e6849907ae0e545ad8fb904520ee2104cd4d1a2e0e5411483a518f5002e084804102023da402f813d1fce020c69f8ce90bf61ac430485ff0d1e19a41e38ffd1faa0e142fe86a30c260c44004800b021a0b84104841906c213a47ef4209827a17141048fdd1956345c6ac82150846299a69fc5fb0d62185c304813d00be3cfc82883931a7d3ff609e805f1a0633f46838fdd08323fc45158c9c9fab0f1c2fd86b10c9a04042e18fd51a7e3ff42e68b0e9ffb04f4080805f1ff934fe2fd86b10c9a182409e810100be3cfc828839505c20e7c1d083a5021634fc63e811b007201ea7fed0151a9a3fdc68b4fdd8b9a12727eac5f90d5e17a4020800503a60142674c1010b26170c2e28d4519f6352428185cd149a2fd45f782e10a96343c5fc8ad3042209ac67481cd10293da609e805f0b8a0f2c1e78d4119f6093c04185f90bf61abc35885ef0c12185c3268ccf072a00141c98d399a1e08a41088c75042e01b2667c24f00be0e7c1d083a51a7231d411480391a1e3f7403e4cad827a017c02080050726014468781cd15a633a2636cff7074a29ae679822918d929761708a1a8bef17345f7410986de0d34080805f0082164c2e181091a6633dc09f85f71a6e3f9c28184f101062fbc5f485f90bfa153435786a30c9e190c1f3849306a917de080805f00820f2c69783150bee40a4328c4ef1a6917de32086430d621a8c32685fd072a020c1d28249057b1944639410986de0d341ea805f008204f42fb8fe707a6020c08484191456017c09e8041010617fc34786690bf61ac4304810101fa171415e9011202a2b4c10a841b1936056482c8c9c821317f435186430bf61ac430485f90d5e193c09e836f0202017c020835106aa0c44004839d021a04241cf82e102360f8482884a7029213c40a98cce8bef04f402f80410b8a17dc20c8a5d0106092c1278d0319e6106c10a8c9d14cf005406e4a5d8bee10641e585fb0bfa1ac435186090c86041c8158a1d1457165c323c2b101c117de1e5813d06de017c02085c51452020c125824f202e33cc18a822904220d4463682170c8e0e942fb903a945301042fd85fd0d621a8c3048643020e0d4250eca1d09de) (ReplayFast.packedGroup 6 0x159c08443e7869a164c28185c31a3a33d46948d25041717342788bee804304042e28a1a803b0f5400281010b8e00747b280210af60d54105813d027e34dc68583c90ace0eae697852f17e1082e0808005003a3d9401083d50b8e15ec1aa900106de017c02080830bf217ec2fe86af0d621a8c2f4864f0c12185c321820b00020b8469b856707ce12041f140018202017c02085c5021a2924000800700a2096410343558b8617146178d29148e2934123c54d1491082e1ea85c70af6170c6858d091a36159c5fc8bf10b9a154468b902907923442010c3d1027e0082083cd2508363282010c3cb07a200741b780050202017c02085c300423f4404185f90bf6041c35786b109d217a432786090abe3fd42b083e707c60e7c1058d4d1a660e941708c7b0216046c03d420b8bfa1a8c321836f020201042e18f851a5e0c54332835080430f2c1e8801d1eca0dbc002810100be01042e18d0b1a2e34241228a28803b0d341ea80050202164c2e3801d0af6140c010813d1a6e04242b38d1c8213170c5fc8bf10aa22faa010c005003a3f9c010820100be0104041834d0b26140c1ea85c70af60dbc080824706aa04246818cf71a0e0f24170820b1f4609421aac34d0b26140c2e28cf5185e34a42788a44848f08040028fe7020201240848cf70c8a341a084c05f0082020c2fd86b10c1217e435785e9020203f40e8810900a213c40008d370c720432024cd1d0c8a34a2010c5c7000a171407e83d506de00740248211042a058c11f821700320d3402f8041010617e435785e90c9e00841aa83d3048e341c0e88f8a86ab0dbc1a6839d073e0eac1f18567207d01261a685930a06171c2bd80491a35008667a8c631a52056c82c401d87a204fc1e8836f0202017c2e2801d1a6640541aa401d87960dbc002805f00821714010801d042a058c52e8cf71a3a339c12181d10046404a52ec36f000a040402f80410b86413c514c0830bf2041c51486af09d2193c2af856107ce19962498b0e80430f2c1b7800500be01042e18fd1010617e408386af09d2193c2af856107ce0f8c7c2839f19ee34bc68e83a5074207447a28c73204e34aa00ec3cb000a040402f80410b8634246858cf3048a074404181090bf217ec51484e90d5e1ac420c841b0abe17a43118609193e1584028826301c6007c010821718de3d9c6444005803a001424cc13d071e04fa002c499003a00147b286558202178682485e10c6e18fc32386450c0d191e69883c11a5919162e185c505c21734526463f8bc2355c1e08d488c6f344c1e08d0e8bc30f141e78d42893300740028f6500be010424c860d2002020c30785fb0d62193400e860d000a3d94080805f0bc217ac1e183c91a0208246a5460d87a2406a24cc01d000a3d94080805f0082183480080830bf61ac432684991a16189e6988d37077e0824697449980be010404185fb0d621934304801d0202170c2e2849905c22934086810b0b9a00246ab83bf14ce40da24cc5ff0d1e19a42fd86b10c9a00740028f650202017c8288d130b9a0efc24c8d11062a12041ca460d80be0f2c1e28d4b1a62344c18a824b05c2020c2fd86b10c12193463646078b8a351468b8d61078e0b847f08d4c8bd7040402f8d611a2e40341048d4c86ab297468b4209862a3fda035c5c30b8a2934520849314790076035801d027a04fc1e68d2c803b01ac0028f65003a4004080805f0082020c2fd86b10c9a08246858d2d1a6e0f1c6ac8d2e841300147b2801d2002017c02080830bfe1a3c33485fb0d62182403583d50202170c2e385c51a7e03fc0e282e1148e29342a685771491071682b8d1681ff3d9402f85c30b8a17347ee8a4d0932106417084a709563ee47f88cd1193e03740a980991f5101ae00e80051eca040402f85c5038a04f4322813f1a1634dc1e48d2f0a5e291c07f806b0eda31cc09580f3191907160028f65003a4004080805f0082020c1aa85fb0d6219340e28d331a6e0f246978315041107160028f65003a400402f8041010617fc34786370bfa1a8c32185fb0d62185c30485f90d5e17a41aa836f02021784170810d00120004003902b00a2081c27481c9042e07122f0cf651a2e0f242fe86a30c863d948288ce11a210d561b7801d000a040402f8041010617f435186430bd634dc1aa85e109d634d22f0c041010617f4351864306de178481581df06220c4c6738d2b02c200fc079801b013e32321aac48d069a170c2ca842f1946106c5dd83550aa22f022f5c05f0082020c1b781010b8a29742ff868f0cd2040482885cd073312a424c401d800a3d94080805f00820f441e583cf027e00746968d0f1a820b8412580830bf61ac430486170c9a32b209fc13d027e34ca00ec3d1000a3d9402f80411a72020c323805f008234e4041836f07960f440028f650202170c0128cf9003a092c69783150bd6157c2b08d3503d61834357863f0c0e192c1a883990832106c1028ca3021a026406e460d808217a4327805107ce03cc00f84a7191a31cc09581528bd70c54125836f0202017c02084e9205234d431f864103d61abc35885e90c121934028839900020814086401d800a3d9402f80411a72020c08083d1004a33e41b783cb07aa170c6859019062a00742af85611a3207ac2f584a70c1a17a4357863f06a2124c40a826f02a91836020805101e6)) (q (ReplayFast.packedGroup 6 0x171404d8cc11a9a33f41f3c1a90232329c04c82ad1fdd002e1e2800b1eca000465b81a9193e171408c80a1048f039c644400b87ce00041e583d1079e091c07f8101009a093c00543e7810a0244817400b80c6000402080830bfa1a8c321809b1986183400581a91efe32a207fc0010b8a32fc07f8d0e848f00042e28cb501fe33ca080c0010b8a330468880ff9efa046204dc0010c4a0e44025404d8282051465581a9198d012e031836f0082170c024808309d217e42af86af0ac2408a024c04100c61794814400180020244047810101fe012c026903d00923492026c04b020200040478085012203fc1238593077e013469b8d2f0782191c2978d3509f613ac5f4404d820200040478085012203fc12383bf009617141708a47078601343228fcc809b0404000808f010a024407f8247013617141e0858d0b26171c02687c903da13846b184fb0b7e290c52285071495026e02581010002023c042809101fe091c04d8d37077e34bc29783c106ab33dc69b85930a0634b42788be881370004080804b05c2024407f808f010a091c2e185c5149a291c2cb85930782140c52285510136341a025c1010002023c04880ff0b860d5481e8d1d1a5234942e6804a86ab0404000808f010a024407f82470b26408481c82bd06aa3d9468b83bf0782178468c84fb09d63f8a1aac001010a29ac048903901fe40840808001011e021404880ff048e164c2e183c10a0633a42788bef160e17341ba8d5e848f17146918d311aae40bc1708645148e354c29783c91a9503fe1e280010122021404781010b1a165c2e28d231a6240bc17080ff009a1f240f6829d0b7e232416b8a4a809b000408085c5009a286a07fcd310b2e171467f809b85620a9c4b240218606282a004c82b061200166408fd88003000408080ff1eca17841f383550002126402f80410042001407f8f651fd6020c2fd86b10c9a040431383e706aa000424c805f0082008400280ff1eca3fac04185fb0d62193430b860902020b84086810b0012001c04d811b040e085c10d8219048e171408082e10b86293402f83c3077e17ac7fc85cd00f2325c01d8cf0848f170c2e28a4d148e171c2bd82471aad0f9e1aa80010932017c0208021000a03fc7b28feb010617e435786230202346c6858feb0b860c2417f81e5156a2aec2a6826686ab000424c805f0082008400280ff1eca3fac04185fb0d62185c304835507ce0f1469843e78002040402f82e1021a042c003809b0236081c10b821b04320f146498c7919da00ec03c43559eca0f1468941db8c0a341a07fc1db0002191c0ed800101fe33ec1e08cfe81ff000424c83551fce03fc1f346398032084a1f3c1db0002195207fc0210b8a03fa0edc0010932017c02083551fce020c2fe86a30c2617ec35886170c1217e435785e900420d340ed83e705c233dc69b81d109e23e0a1f3c5930a060014080805f0b8617145238a4d021a042c52280070136046c2a88207192e40fc10b821b007a01e463e41db86aa164c1a685031fce000424c80210202017c02085c30b8a076c67b8d0b1a6e07442788be91e922fbc0ac854d0757084c10b8f4483b70404002800106aa0eac24c805f00823f9c041802107ce33cc1df81db062a33f21f3c101000a00041aa83ab0b260d34281849900be01047f380830bf61ac432680210b8a0f0c1df83e701ff085407f821087cf346c2f584f11fc50eae2c9834d0a06170c2e38cff0af6355c2788a2917d50d561aa83c5000a000408085970b8a34c417082b1061232045054355878a008400085c519fe344c698824f042a084409e80ff82b2085c63640218002001469180210782347a010c0051a3a04f402f8041004234a412980830bf61ac432680011a46040407f8f651a1201241e185ea81ff348c1e183e68043001400083c51a45007617082ad12c900061aa83d5000a171c52e857b003a04040108f65200203fc09e800081ff34dc6968d0b0ace0f1c1d5400180be010404185ff0d1e19a42fd86b10c9a185c30485f90d5e17a47b283d5000a171c52e857b003a040407e85c50cca0f3430380ff1e7e346c31c839318c60002332c5c51a92343c2b382e1149100861aa83d5000a171c52e857b003a040433283cd027e040400e8a5d07aa00142e3857b06aa19941e38fe700be01042e280211a6e33dc697856703a22fc47a2852f042e32b61088d0a8043040400e8a5d07aa00142e3857b0cca0f342e28021042a08440ac821718da341c5338d0298db017c02080830bfa1a8c309810103a23d1c0d782a51901008602f8041010617ec358864d0c2e18241ea80050b8e29742bd801d020203f42e2860714ce3cfc68d863907260084631ca4907b20e52533c5c30ace17345fc46658b263524281866486ab0f5400285c714ba15ec00e81011a3a347c6948355000a3d9467a820104a604f4080805f0082170c2e283cd042a318c6928159039a17347a48bf50a962fe252ec01d000a040402f804114ba299c7b28feb07a20f2c1e7813f1a8234b468780830bf61ac430486170c9a0e4c617c3a30729299e00e8a5d000a040402f80410b8617141e883cf027e33ec696824f03a2020c2fc85fd0d5e1a8c311861314ce13a42af85611e8a099c10b8c8104220a947a58d0e94cf33ec0208f832099297600283cf1a3d28a67c98be88ccb) (ReplayFast.packedGroup 6 0x46405081a90bee176a128c0011996008c65c8cc1197e32d40318251079a0132128c1d1011e000431280410b8a020c2fc85fd0bfe1abc351868f0bd2184c334825119320ab414a81af0a9605641d5425183a2023c00085c5079a331c2e68f7d00020f34663804101b603741528419084606bc24d8cc50006114c02840ff809209447b280ff0045091e13282470a5e0f9a132c5e5195d094e6908d090a5e34a2128c00b00923f9c12885c504a509461a685930a0600042e185c7199632e46608cb509e2099402683c30af6330c128856705f230ca132c4f100c6000465c81d1011e010415382948363000402085c5042a05647a481b1009a178c1b7855483d332840738c8a813712bc215408d811a023c7bd9024809732740738c868093002c2e283cf009206a408c80a10bd6002c2e280490232005410a8107014206a400083d1009a0f1402587cb09d2026a083cfd11fd6342204dc3991aaa344c691806103d1012e2e2800b0092046405081a9078a01ac025810080d71994654404b862a002c827800107a201341e2809b008217140248119002a08540d480a11022018404185fd0d46190c2cb82b90b2a0f3c2178f550c4a0dbc1cc849900960d442748c81000a0e940838265061a080c7af814f00d631ea024c00107a201341e2809b079e010465c8cc1198632fc1228063009601241cf83a1074a13a465e8c67007201f410b82ff04c9002e00085c500163f02313c017023103fe2e28119014206a407f81010bef171408c80a103520004312852f102103fe2e28119014206a42ed402380023fea005c0010c4a008c07f8f65001618fc31b852f0da635041e08d4a8017002c7b28627035217da313c0010c4a330c66583bf1f7903fe00080230aaa002c2e280ff0caa06a408c80150142085431386d3878e0efc6a1465599860f0465f4555800218942e283c31a020f246618d4b023214bc00a82151a2503fe0058593069a140c01180010b86165407f83bf1aae330c67f8d5309e206a42e68ca9085e106c5e640ff800201340058fe70b8a03fc129c1a90232005405082150c4d03fe00086250b8a332c65a8cc11f7a018c5698229042a32cc6338159010a4162011c00b0002171412980ff009a1b4c7b28fc5004606a408c801501421f2c32a84e91eca3f14000804d012218940208a1d00c2020c300866b0d22176c29788271a9e17342b18554943b171c1ea85770b86346c68b8d190b9a158c1c38b348da7000412980ff009a002c7f386d281ff0004312811d079a0f2407f852f1a811b4e2e280230352046400a80a1042a189c32ac3c70bd717ac65246278002189440885db0a5e0402011c0910002189402085c5197e332c1e38fbd19822b4c114821100c632cc63382170106008c1d28f9100d9094e0058253035201bc2fbc5c5023200542c9834d09f61f2a0edc2b3037d01be2e28119002a085405081a90002189403783c903b605046578ca70bcb14bc64f41db9f8a0004312839905f6076c27885db995e0f9e0738c968733024402481018bca329a037c1a90b2e0ae41a685930a06171408c8015042a3f140508099002e3d5408d836f01220f5400086250082165402683d3085e0e741cf83990202403c03080830bf21abc2f7864f07c60f8425384ab00d6080c03783e70a96337c7af8c7c87cf170c5f7849317710e6665580e7192904067e2836f01220004312804102020bec03080830bf217f435786a30c9e190c1f09047091e32bc8168d0685f7346c2788cf282030d342c985031f8a024402082fb00c2040217dc5c31a3633cc64f82f78b9a0ab44fb42538122000431280411996094c17b8f651ed63ef41e4804d198e020c2e685f90bfa17fc35786a30d1e193c3218669208e0e6217bc0011996094c1b7834d012218942c985c30a0632d427882f71f7a0f2466381e30bed0bde000804115a608a46598c67039a176a0f1c001199632d4278834d0b26140c129809107aa01042e1804d07a6331c2e686d30203020c2fc85fd0d5e1a8c327864305f5002e32a800b078a026c00085c30b8a16541e583d1079e01340f18101198618346a581a90232018c654842f0132106c5e08a3d05ee0f9a0f1c001079e189a080c00107a201341e783cb00160f1404d85c30b8a16540f1810119823534030824b03520464653842f0132106c5e08a3d07cf0bd406b41e387ce3d9400083d1009a0f1404d85c503c606a408c801501421f2c2748049049620461238c9e8f97165c15981c683c7018c1f38f6506de00041e8804d078a026c12a80410b8632dc125804b0092020c1cf83a1074a13a42fc8cbd18ce157c357803900fa17a4135826d199220443e581e300a10f9e00083d1009a0f2c1e2809b0b8a287467e810119823534127806107cd287600083d1009a171451481a90232005410a8a1d0496290e1278cf2943b0c54031836f078a026c0208049010617f43518643143a0d42514c00107a201341e2809b196a093c024882b89de3322005c00b0cab00047e1400b878a002c04dc001011a02140488cdb18f23d7c661400b80020f4402683cf0796002c12583c50b8a195404d8cc30352046465480a10ccb039c64946558002189e2e28605997e06a408c8ca5014217ae0738c8e813700042e2809b198206a408c8ca7014217960738c90893300041e8804d0796)))) (q (q (q (ReplayFast.packedGroup 6 0x17141708099201201bc67e8d411a9a0ab420d8962813317144b28a3d01aa0a9c64e406f8b8e171480484751a060ab44b5839112be3d441dc401d8b2e0ae400085c51896310c6288ef5003901262cb82b91a1634446798c9f055a0f3c64f859507a2343c2178d17083611d44e2400380063fec001804900de042c5158099079a0f0421184b31f3d02660378a2b0046165c2c985c50a0604041e1849f02a6055408d860305fa014c158826f01b602640a58d2f19fa354481882e11a8e25a20a5c5930a06052c67b8d311a6e34d46a3852f0ac630aa0a5c5c505c2182c0a5852f049a298a0a5c2a71a0d042e024800300463dac0d883cd07863e1c0858d2f19fa35040a58d51010617f4351861320623eda085c0030b263dac024806f03620f3428183c3091a008c2e2810b19ee34b469b84f10a5e0d5452d81030c221e02085cf870b8a0b840d98473148e14bc66f8095010617ec35886090c2e3d0c08541b399ca3e6a0d8c101069a0f040d88d2f1a9a354417085cd206506c625b81b11a6611cc30341b188ea17840d88cd51a6e12ac2978bd8836317141708645148212ac66f410187a60f540808d2f1a9a354417085cd206904060808d331ac20b84297904a8203164c28184750bc204041aa852f1a6d04062e282e10c8a2914683808d89de358a037c0010b2617146258c5118ae3184170852f148e3bd41e6850320823152001c0030002165c2c985c3079e01bc62280ff0562036c007810100a501be1e783d10006012401180010b1a165c2e2808d00de34cc6818c5d05c203fc17e82b101b60a9c04c809f0c16325414f80b5115902367c380010b2e315c6978cfd01fe023415890310c6a036c351800f0c26014c0e48f4a81ff18440a8408d85fa40c47eb406f879e3e1c001804900463dac23a808d0d6217ec3208667010603fc515841900de125a080c26f09fe157a07fc475079e3e1c1e280010b2e170c2e28c5118b231541708315149a03fc1cb849681ff124c07f408d88ea0f3c1e2864d020202346988d2d062a0e541d28f5118e5040632686170c1211d40008ccf18a1000e1e280230202330c6588095000504061e2804900463dac1e883cf0006038c0a5810119ba0254306414b9a96025466c410185c23e1c25b85c30b8a11d40468a4d14821ac424986410296335c66d831501ff0f7c1a840e39a62025466a408d8c9a185c3048475199d01ae0008c47012a3162024cf6b196e0124035406f894e3e7a035cd111a3633cc0228d0b0046165c2c985c700d6020c037848d079a0f0c0e285031a260bec15885771a320a9c2b189f280df00046268d111a2e11d4037834d0bc2022c7cb406f9a36164c687850305f63f8a035c001189a346c67980451a1617f42ff86a30d1e190c334806b038a0c5417d83570832015400780dc80d7173423a849d083228aa024cd11078a344c6798045196e342c0008c4d00463dac2cb85930b860f441e78d1708ea0124041808b18de00b402b82b109fe0014137855e809334446878315196e345c23a8001189a3dac2fd85fd0d621a8c3268613072a0e7c1d083a51a1a31bc019807d00ae09a40358c828047008c125824919ed008e5218d0a80070f3c7c383d1078a3dac0418003061601240118fcf1975008e1e78f87010617f4351861307a2008c0e4806b19ee34b43288f8280d70a94002903108ea0a9c6814023879e3e1c04185fb0d62185c30485f90d5e193c1e883c504ee09c42b0821700460b846988cd51a6634b469a804b86da3212024c3cf1f0e020c2fe86a30c26012465a8cbf02be20ac0da4049879e3e1c04185fd0d46184c2fd86b10c2e18241e88597056201240e48f4b19ee33f46818475000901261e78f8707a209c410b802305c233dc6968d3502be13bc0da4023840e001c0af810d19fa11d4681400b926e157a001c5ff0d1e19a42fd86b10c12342c6888cb71a26345c66884750956125c20c80e2800300047e1800b0002000c0118f65020e0f2c02483c7071a000402085c30b8e17142ca804b1e7e3de465f8fb9011e06a408c8061002e0e741df83c9073e020c6a1857b104e10bc2fc856714ce17343578bd10c9e123c1f2404b80821714037804b0232023400b80a1073a0efc1e4839f03d2176c035808300c2017464f8d1718de3d7c366406b8bf21abc327806b06de159c1f1404b80020104025406f800201040d4804b99723dac04780830bf217f430086af0d4619ac32786430d2200046658cb9011e171c1df83c9198615ec663855314cd008e0018001004601261e4804c8047000c1e380010b8a1814005800307960f1c2cb85c30b2a008c0d482b900de0efc1e48ca919fe355c6a9842f055a173420d89ce8047413c1e5838d000201046658cb9196a3e8404781d11fd20004665838d1f4232d41e385930a060efc1e481b11986078c36740038092000c7b280230b8a046405081a9020201240018f650046171408c80a1035200043128f65048d000e07f8049001600047f382510352000c0a0804d079a3292001c00b009203fc7f382510b8a046405081a9020201247f3800b01fe09440d4859705720a547ed85c50232028404681a90bb607a402580630082020c2fe86a30c2617e435786230bde085c000862503a2098c7a3854b19023d240d983910006056c156806d193608b463242958b8a) (ReplayFast.packedGroup 6 0xa62e28ce319de33341708475005100260008c4d05c20132001c0ff0012000c0008229188903fe0018009197232c40498cbb027232d40228cc100c6413c04185fd0d46184c7d882a711350026001800902120c2400080ff18a1052e01980548213002467b80031a3a090c0228d2f00be335409a8093029634dc04185f90d5e188c0848305039e099c2b3838e821334bc69984751a6e34742c985c70af213f469a85650211052e68e8cd5012604d41868cf70486011418281cf02960f44699414b80be171423a8f4714162ad410b82031959002600180010296002462b8229861203fa00ec5c3003a0bc44d8420b800217146268c5905c214bc44f42078002313477a864518b9078e2e28a0b142211d42978d608297000c000800918ae052c7a881e2829733640008c57061a04ee09d802d029500260018473001107a608f84730e71078e2e385c51eb608420e8c0010b8a31846268c470a5e0b8463541c58b8617146698d2508ea0f1425b8d2309562abc52082f117bd06ce28786b48297000402a8c568277344469085c70b8a407a085c03100a904162e385c5047604bc08282e1021604ec23a8cdd1fda31ea09dc5c514162144181821b18d1042e2e28cd318e2349408f84750e4d04166848c6f19a2345c08f830308ea1ce2010c0010b8a31346278c471dea0b840104101896e34246688d171a260c0c23a84ab155d02766988d2f0b8e31cc1dc812f074a047c3a940998022015a037cf351a55013625b80010b8a3bd462e8c59188e00a62558a40803b17144b589650722257a006c2e11fe5000e2e185c7000608a400e800d1976330465a8ccb18ce00a41a683cd0782040432a8cc7077233241d285cd09da2dba014c003001a00746658cb5198232ec11485970b26170c2e38503197e13c403782b919320ab40a589f7077217341e18cc6801b00742e3804d1a6e00341a683cd0782040480286470aee34d42b18108801b000c100804d057a2b4c673802919ee011400e8d371a5e017c7f385c5042a0564696831509e201bc651809d027600342ee86b10bf619040418f7f0116183a026c01d000608a410085970b86171c026834d079a0f0403782b9020215dc04c8d4f19fa35446a588270ac613b42e68c328133171c2bb83b9020a02640d9810b055a042467f85631a0906ce2e1814b1f4a15442a58a008133341c15680988203164c27e40999aae408480383a51345013600e80030452165c2c985c70a0601bc15c804d07860ee404c8cfd194e35447d182ad13aa11ec4d440998b8e08a41dc85c50422085c10a85930a063e1c0ac8201020206cc04c85c70772170c1568ca918ca32941d285f109e20bd45b741b3845208042e1814b038a29ac0d98cfe8297052c4ea41c58b8613c46a18c7503670e944d585511361052e4f883911351040602f8caf1aae40847e98d49013a052a026c59700de0ae400e85930a06170c0268cfd194e35447d182f71a9901362e28003042a2b4c1148211042e007402f813d009a01bc2cb82b90022040408581c48203164c28181011a0e33ec6818d0508ea13ac4ea41018b2a10bc23989d5138a351c8088d48809b3e1c0008c57009a0f0c080406f8b8a000c03782148203164c28180010b86312c6308c551dea082c62e401d8b8a000c10a82290b2e171c2ca83c507720f441e7801d198e32fc65d8cc1196a330c633806f074a0ae464c842f055a106c4d0401d80060f3c1e885c704520f141dc85c5042a08042ca801d1a5e34c415e8d331a5a01bc1d28475194610bc06bc41b1691007602f801d078a000c2e28211042e08541148ad31f0e0f44080806f036633f46538d411a9631dc6a6824f055a027420d808b01ad06ce1e8859705723e1c02f8229078a171410a81590022084410b8ad3020a02740d98475038b3d8400241b39aa635146778c7b02970c5401483a5011601b400685df0be504162e383b90b8617148048ca918ca0e945128b5b05ea268a080c001009a315a037c0150b2e0ac406d404d8002312c62c8c49187e093c01483a50116012661c806c8007164c2e28003003a3fec09e813f1a5e33dc6858d37079a14bc2818d2d06aa13c40828a5a803b007465d83d1009900761e8813e8007165c00182b9003a3fec024806f020234bc67b8d37194614bc155814a83630004628834d200a015c017802d0c06048c3b6414b869a275c1e690048203165c15c85c30b8a0b840808cfd194e354415689710b9a0f346a641018b2e0ae41a68101023b0a9c04c410b88ea40241568d0282030b842e2896512d611d4297811d1ac101be024801d0b2e000c15c85930a0601bc6978cf71a5a34dc65184f10a5e3eaa037c01d0b26140c0248ffb0b2e000c15c85c505c201bc67e8ca71aa23e8c156896880df012400e8ffb0b2e000c15c806e811b1c24179872280df0b8403785930a06023404cc2a9193902362e282ad194a32bc132904080df164c28185c512d625a42978d07011a3522024c01d1ff6165c00182b91a1634446798c9f1a360ab4024834d079a170c68b90030b9a2772024c5931a1e140c17d847313a900762cb80030572007465d8cc1079e32d464c82ad0b2a0f4465f842f198e106c23789c4803b000c02483cf0b2e0ae42ca83d1085e00740378d2f19ee34b46998ca3083611d415589c480df16541e8842f078a)) (q (ReplayFast.packedGroup 6 0x260008c470272018c7b281a90b8a0f3c1e2800909d21f2c00a8118800f000c00381a90b8a04647aa81250046003c02a401d803a0012011c001188600360748c40800f000c0d4800d01fa165c15c81790002001c4148c511a5e33dc66a813700c600940e481f319ce34d4155815b004608047ed82bd04d6021c0058fe71a6e13b47a4402380c633dc0118d0b1e9614bc30a8d370cd60f1430080e301050096000802518a1001e00181a90b2e0ae4003802180420152012c053004300bc2e281168017170c005401d872200744ba400d8086011464e400781fa05e40d480010b8a312c62b8c471886093c09c82ad000e31842978c4d042a0054798400780c6011400085c5078a01ac04185fd0d46184c00381b502b2057c10a8c4c800f00041e78c5f09de3152001c0010b1a165c2e380031eca001c6608c45196e3fec0068cb9004200940f783d10b7e0c246598239053a331c10c846f0065009600080311889008665c83cf197e011c65d8f65196e092c0008c451ed632c409c8093060600840e481ef1f8e3d1a010ccbb196232e4181830d000231147ba8cb91eca32dc2e38cb3047208643c881dd199100360038003000201bc622400780063d94000858d0b2e171c0068c511a5e342c0108d1d000e07bc2df830919ce08e414e8219006611d469983d11a6e14bc0124033906a223c168885c800f0034001800700420004628803186120132014c099037d0086000803318a100360018f650b1a165c2e3800d00420b84018802903de16fc1848239053a027404a83c30afe0f4407f858d0b7e171417f8a1305ae231a07fc5c51a4e094c694903d0ac6298a04ec5c51a4203fc67540958b2e163414e82e1013a02542e28cef01ff0bfc10c884e813b349404ac475012900c60038029006201360a8860300a500c6006830880530084170800d00063d9400085c5189e00c4184802905fe282a014c001005100c60008c4f18ae171c6308207078615ec105402180063d940068107027a3dac00085c7189a342401081c903de0c2411c82ff1ea231bc7d380890d823d1a010c00d00063d94003830900023134010860302a100860008f6500ae3132006c00300420034018803383e2016a018c2e10002171462b8ff318c100360018f65000231340f88f5700063d946378001189a34442c685970b8e0134671829d001a00bc3018033191234341dd8121052e0e9c37a402180060004010806f18ad00860018007004200c4037c06f005a0032037c1f11eca171c026823d04e600340088853038101360f88f7480630b84000858d0b2e00c402681ed0b7e0a740378029012b17145058a4b05a22322037c5970b1a07b414e8001189217141348f6707a2310477a82971191013617080010b1a17142df83d11dea1f2416f8a4a806300041e28c590b8e171461f83b9074a2894014c3d11de900861e280031eca00042e38c4d1a2600840178031005a180c79d80331912338c1dc8c6f1a1a0e940908d1909a21d42010c0011eca3134006c1f100ad001e0018f651ed600042e38007001a31446978d1d1a16008469b852f004a015c0178031005a180c11c8fa702461baa012cd371eca342c68e800118a2171c0f785791a6a339c11c856504322292010c3c519aa04d468e80931eca041c1e78d2d008e020c2fd86b10c9a0c5469883d11a6611d4617400d800e0c340018f650002003462b813b19b100360018007061a003401080250051012e0b081a2805304f41868f65020e3dac2e38d091a3633440498303005200b402b81c903de15e468c85650d963d62014ccd1025e07a4637402585c2009402a4021878a0082012c5c70b8a00bc01686030066048c1dd87270e560e4439240218006001c186800d1eca041c7b585c30b8e0f440828101038a00b4010857f0abd008625b8f65079e013409e8057039206ec0f78005009600a423a809704323dbc7a3400d9eca0004627802107a20742003c0070786003469780031eca342c0128d370a5e000462881f119aa3d5c04e400d800e0f0c006800118ae000c012806e801b001c1e18003004a0034037c5c70aee07c41858276801b3d9400085c518c20034626402587a2001a004c001189a01ac62c8c5518be092c023831506da3e32003c0031eca3dac000813f000e31446978d0b19aa34cc0f88475001234dc800852f0da206c469682090c9a1ac42fd8083010e3d5c63940099a66000462881f119aa3d941e283cf1a62038c6968025008e0c5404185fb0d6219341ca83a100dd001e0018f650b8617140038cd91a9a344417080091aa217341858301142900260008c5703e2353466c85c5078a12dc6a584ab00a600bc016860302461ca2003c0031eca001c185800919ba345c170830103c5002623a800905c219140f1830119bd00262e18d1b19a217341808aba800f04fc0018f651ed616342e283c500120f3c02680ff03e20c2c1388277042e15842df804b000e02546688cdd05c211d45258a0b05b61f22025c5c519b6354c689847505c20c045054007810617f435186430bf61ac430b86090bf21abc327858d0b7e17140038cdd1a2e357c6a282e107260db41808a1306a614543e2400788ea001c6688d0f00963462003c2e1114e001c08640ff849633e468b8d1308ea0092026c4b70b8a011c6878d451a86335c17084ab0d8d) (ReplayFast.packedGroup 6 0x28c00882870191188616c82cf0f5d18762d38eec8c3304bc7e581328c2f128c09b461581ba0ae2309c0fd05c918462e285c88aaf155c09c460f8b5616f2306c3f90b3d182e1988609897e134a303c32f0a3e134a302c5a90b79180e2a684d1897e13442984601851202fc09e45ff8a961304298423b8a8a01dc11d45fd816603922fdc695061209542b545f98a8617222fbc22d0d2d08de0c582368beb38c41538e248be717cc6f183a11bbd17ce1d283a71c6d17c622f8ef888bb117477c45ef954a17422f5c2f509cd17a60c985e58b363c322f1c1c50c55178622c84108bbf12fc26a45dd840614ca2edc20305ce14cc0ee86328bb307b40b081a304e6175e29d85c88bab05840f681c082e320043f8832f0fc505be0b781710b3d17362d885d08b7f089c2c6c1630419162e00b826114ea032a0f2c1e51b66074c73341e583ce073c0f28daa8acf147c28c8b268ac714342898507163d155622c832187f20c822a9c4bf09b114de2b585358bce1ab2278c38506f638e2056c0ad0231057e10d815f10c113be01f801a84c313242cf400d84820984006886089d714cc274c2010139139e101854d1d051396145809c89c70aa471144e1897a1352068c4f5036219ba066c0d1001e033226fc54d0ba1134626984ab845a1a2224ec1751e190d2e29d857e86870d0c009834a89371a341038ee88933166c0864497833204f2245c2850279106e14280fe882f0cec080441583260392209c599027e048c01f831b068910461fc8134881f0cec08643e78b4e17221f2c54d0a690f8e0a7830a87bf131c00d43d383160af2011c5a300450ec619484d28757030c0804399898e131400d4397818a04f21cac4430b790c36136830c87270a1404e438f84da15ea1abc163041d0d5606280e486a71aa4344430584d20c22002c305000a0aac7344351897e14da190c0c502690c4e007819e811f0244042808f1bd50c160028e2c860715141dd43018342068c14380fe85f73d9c0958035046608bc79482a085f3128425942f786420c7c2cf42ed846a0d12175c3f902090ba62ad8138857b0a0c78642ad894204da151c5750b910a8606580d101463c32126c31304990a7e29e85c8853b08d41a44297862e0d1214ac019068d09c678081a284cf16842e442659e02069a131cfaf00a10116022861883d3005405480ff034d05f60f4817c84a70c5c1a44235863a0c6c2cf4159806e08d41d9807c808b3ed40ac4009808a00220d2c03b034909461c28f0480a3010402841af808a06ba036c05d00d90936023835080c7018c1ca424b8d561a7a124c6ab0cfd091e355865e845b1aac33942298d661872105c6af0c95082631e862c840f18f431041e98cda19820f1c66d0cb5077634d868a83b71a6c34041d18d3619220e2c69b0ce906d635b868483631adc33d41a98c761a0a0bec6a10b1505e6331848a82b301140be41418b86175a09fc5a309c104f62d382a08277171417541398b86175209bc5c30bb104d62d284108247168c26f411d8b46139a08bc5a309c504362d184e48213169420b41078b4a104a082c5a5081d04062d2841481ff169c14f40e58b4e0a8a071c5c505d902762e282e881330e34001409580023eb2049c5a71e0502260008c60810f000462e40838002316a037c00118b101ae0008c5680d3000462a40578002314a029c001189d01360008c4c80930004623403380023102018c001187d00b60008c44804f000462840258002317a011c5410b9100861d885c8803b0a9c003400d9ee6185a003c24f008a04f47eb8f4b0c261a8c31a4005854e0aa471040038002165c2e385c5000603f40d4800706120acc0bc800518ae34bc6908ca71dee0bfc4ad800d1eca34441018031047608e40168f5c801b000c0d48005194e003466c8f55024a03a4648400d800a001c6908fbb19fa0c242cb800303520acc6538ef71a5e0bfc2e2895b0d8a0504021824501fa05e404980091a223f6c10b8f7080133d2c1018f08800b000c07e859703520acc0bc80070b8a018c0048f5f1eaa046408d8125002a00144148d1d18e632340218089004e00347b28d0b0a5e086c69b8069079e17cc0e38d2d0d460f4427486431efe34ca006c00300123d7c0028c731eaa0494646802701fa20a402180071a3a171408c80150236018c67b82ab039e309412180891e96086c2fa40058012000c7aa81251ebe03f42cb81a9056605e400383090b8e008c002839100423d94083823b001a007401281ef1f4e0aa4018c5c30b8a20f441d82f11099009600180070012008c2e28119001e015a00ec0030352001c18480091ebe3d5409280fd0b2e0acc0bc8005072200847b28107001a171c12982a9003a0f141dc400d8b8e3d9411d80630b8617146508c7f18ca327c17f80270112086c0068865109e0be40244021800603f42cb81a9056605e400383090012008c7af85c7023a009400e400980060084004402582960eea011c0631eaa049408d8f5f035200046278c431f6630fc6208245008605040138023187201a2011c001042e086c7ed8c4c801b3d9402386c9194a0f3c1324009835200046218c470fb203946204007800606a407e8001000e008c42581f118a2310c0048f55024a0032011c007000606a42cb85c5023200540ed4009800e3d94001800118ae3134004852f18c1))) (q (q (ReplayFast.packedGroup 6 0x20ac6418b39152a2e146198b7715da15441a78eae967311ec59f8adf11362ce2641cb8d18db11ec5a34c518b421714145859e91f7245c48688fb121e239c626832f160d227e29d874f07391f8e6418c7918a214f444f87e318da327429e87e318da31e462982c1194326d423b89b6913f314429e8c8318f224243f18c6d113d1f8e29e87e298a3320c63c839d077e0f2c00c875d041e32841df84e518a20b044cf847b136932961fb887a98a3242462886f71e9e227a3aec53f071d1d6e3ad847708fa1d723adcb8109061d6a651ca9508ee2a5a641cc791906328c16b8aa099470b3c6414ca19716327e23d8b44993b2e2c23b8b94993709ac11f4c99967612045c04c83877e326429e8c828da7313428386d2993331e4484847b11f532566268f4d1901324e23c8bf2992314f41334c8b8a7e18423b4c4870ed131e66448c790a7a0e7400980170a7e006429d81a70632322c0678c93090a05ec23c8ae106623242649c479090a2d42645cc890a7e14f42428c8a992302e47044c798a7a31e2647c2dd11bd1db623b876c991b11e423f8bd88ed311e423f8768991711e44364c6d877e3d3c6364c89877e320a643c479090a2d6a642c2dd11c931e623c8c7899070f2c2bb4c818aa216c42e74c7f88f22f9263ec2c113a131ee28f88ea98f3121447e47e384da1f8a63bc47f08f22f7263ac48516b131ce23c847f12492d3e23c848508fe2d3a638c47908fe2f7a637c47917f531b630885911e2e02740898015041d038e08980e298d712143ab4c6986a614c2633c47f0e2d0f7e26085510f910cfe08e813f067e0f7a632c2c1136d318e137830898c3120c4854c5f88fe1dea62ec47f1821316e23f86fc98a7314c2724c5987de12da62bc3ef096531561f78576988b31144724c5382d21b22305c51f0c15314624488fa989f0b1c46d444589ca1112312c3230c49313626085510a61312e2d086108e9f0c9418c81228e9b1d3c625874d09021d72625c48309122cf23a7c48508fe121c3a74c3f8ec612245a24a71987e2a82522ca71148931261358c47831e08e2622c55111b9310e2698eef0c092ab62d68aac8fc70efc3f14c418aa2173261fc2bb138130e615d89da986726d41798b8c985f14ac289881c984b16947834c0994ea041409a8319017a006a44dc55111352fae2ff835314512f3628c851f11e92ede55a82c713ad231616688c497470efc1de46cb803603243654b6f859e2b52595c493176d2c9628c851b165d0eae19e83aa960f1a24116860895a7005c00980ce94e30b44160897694d70b044bd4a67859e2b72531c2bf13b52976134823e94b70ffc00d4a4d926e24ea524c1b50d25291e48a8a4591a60b1c45a49a193422362521c2c7116d28f60dd85009457072c27a4a298a1a183a50ec5250b7928562a7850d1e71282e15980a70225268616388b892c714642b5493788ee24ba464c18f023922b634a8568914f09a40c7823e9137125444d48a58b62153c2e7489f88ee242a375c1750dd521864308ba891370d3c76c48618a9e2e82429c54d0aa22c9a428c54d0aa23022425c54d0aa22e8a415c323002e16842e2842f0c5a0a2c06d46918802167a128c69104a120a604f82b4904f00fc1a44811857626f23f8c3eb0fc70f2c2bd47d986623a923e5c54b174d1f261a784f28a7313042a885388f8b153428c867e8f230bc452b47818c0a16f42d689228d3f1a7c596475388623be2395c54d1e711c8e0ee86bd0ba11c262a785cc8dd7095411f46d386a6183a351c51b0c15111e1368308888b0b044de4433888a111c2198b0084c722c416388f68123024413141e9813e07a2068c50501a119862d886608cbf0f54351465186ea19421b9c3730cbd188616e86208c1b169430645678a0e159a368c50509c11b3e1798f1e8d9b00dc0d346cb86320402111c17b04451b2614582b08d8f095418446c18b3613fa35bc59d05691ace142813a8d6307b479e46af8b6e16b42d98c3481eb03d46b6468d8a361a32355c51b0a1e149460e46a386de19b2350c69f20862caa34fc54f0a9a2c9234dc4c309f51446288850d0a4e1fa2288c7ef0a222ca2348c6531e15196e16e82d7119d09463298dd704a2376a329c65b0ca51a3e3468b210a4e1f9a346c5290a4a2082345c33306621f82342c5050a36146459445639642158c58d424f89b606be2fb856a82b7056c12781ae8d07167c11a86818996006a33fc5a91dd6173a0b4c169041d034625e84e10a9e034233dcd7701da381233ac439087a19ce2218b948cdb19b41bd83811da519b675f83871d8519ae2cc81008cd3364c6cb83631b29199e1b18d848ca30db432846658a6a15a2331c20314e119862a784f286e30dc41be8dc08cbf197c76083891d85197e1bf83811da90dce1b4837506e63b3232dc37306de0dd476e43659b9e0d946e44655813201aa1d3cdd1074e35aa329c653070a0e1c76a46539da20e24769465186ce3712327c4c3027d162625e84d28b0716242c1841c882f0fe420b464d8b52173a325c54500ee0ef2324c17b09b5191e0778d7a8c8b03ac6b646439af603a46b7464181ee03cc0768dfc8c7f150c0cc849989323c3231ec54107cd05f62db817d1e4900a60f880288c77085431bc28b027518d608280ce84c70f8413186528c6705ac0df462d87fe1896192859e8c47) (ReplayFast.packedGroup 6 0x2bb2149c3ab066a0a4a67dc47f19f533fe23b8b82970b11dc5c24cfd87aa0eda67dc47712112f8e5f1888d17e2136c116861e99f33c7467bc3d1026d33d60ba809299e708d41a34cf18a8e1722677c429079a10aa676c123007e067a5d3c5c5174d33ae2298af699d30ffc7784ce78726083c0b1809299cb0b344df4ce38156037a670c2010725337e16f881499bb064c08b4cdb87fe167a66cc38d06520ed266bc90b08f2249266acb8904b621f2669cb81007204c2668c47708fe2e32667c25b0ad52d8e2428b62981b152c60644eb8d2a1a4c3438aa50b9e160427543e58d2a1a1c27483e4999b15342da85ce8a6b2cac29a8a2899971ab40ed84f49993130c08b4b4f8a76193a59dcb4f16752e0603e8130967b004400c834496772cf4240847716752cf659e847b1701331e2d184c30b3d331656f848115dd1136263818302191126224844d162d330e7a984288ceb26dc22589908ce7196c47b82cf14fd10d623f8479155d10ce21a843308aa19d45bf44358ce6330c21a4b7988ee2e2a339c67316f1330e21b844b15f910d658b8435178d33062d485af0b5627da65fc45711d932f605e810099770b3445b4cb9859a22e265bc4c10a9614ca65ac8c3058a238a659c5250a1e2532658c285195f031407f4923995e24c42478922995f124c2488918995b0f643324cab88aa110c48d4c4d989a1d72653cca70a4a149c3cf4ca78f5a14ac47a4c958a4a23c2628c9510a4a23ca626c48108ee23f2610c2930036043e087813a976b18dc0878bb4983f110c22b8afc976b03745da429385220a4c00d4bfd8b5e16b44bc4be1989a3c5a5e4cab908f62a3a5d1c2cf17452f0e1e386d297470b5c15f8986825b055409643bb97460eea5dac28b0573329c15c4ba7813a3c4c2cf45d78b46175a5b4c2bf13c92d562a6864c969713042a884ea9693049409d4b3f8a9a1a9c3528687154a0f94237864c967312543264b2b8a9e14342b44b1d837a29ea543c2190ad521be23d886e8c3f187c2748ee8923b247449fc47f08ee2e1a48ecc8d17211a0e2e2801b05221a0a44dc34f0cc11b2e365889b17b1243e18c839c913711ec5b04883910614642928b1c9107308428f8b2c8edb16a42d789fc8b83170449546d381b610ba365c48108ee2d52192c4830ed909f62448900835b171459f417d835a1b2c0be845f077e12ca0bec1ad0d96243c1ce8323063204141df83cb167210c419283c709f6314454382e9071a05f45ad8b2b123a11ec5eb8bb511062c120bec6d302fa09f449f8c9517c211ec5b4427d96222f0c5fe889b17a905f65f38bc9183e2c8c4f78c05091e0fdc260827d02f92cae240847716922b844418b52927f1244595491d96962d7c4418ae28da7251c499893f0da62472543c45b084d1b4e2498c948d9706b42d285c50da60efc25b890f073a006400b801306460c645d386ca8da71b4c5438b6499530b3c55c4b65995211ec23b8b6499532f742408b589933161c14c4c4d824a0c2a61cc9db15720bcc5fd4b678996167a483cbe508ee300a47fc49509222f1a404cc3915711dee3ba8bdd08fa1dea3bac47709061dc2369c3cb02721b4a3aec8ff08f62492369ca87073a0c941918013002e00641e583bf05ae0f1c0d6838d0eea227c3ae8b67041e139437e8c090862202446286d309f63262404c2cd11751dd6543839d06320c8c1df81ad0b4a17143ba82d7150e0e7418c8325002600641e583bf078e06b41c688090dfa30242188155120e1b4c27d88dc920f2394483893d029a23e419783d71cad20260d683c705ae2a1c1e5839d06460c641c68b5b1896041434d8c99189a0d4c40448dd85ba2372653c1690139326649a84771251320e28f865a98f324c423b893c80e701cc19e83bc9897249c23b89328dfb312c37e847d1249312e23b84830df52d9e7a786ca96b72d9c23b848116b530ce4ef847713a51dd625b8775174f040409285c90a7e3c5a5b3cb6708f62f7a5aeceef0b792d1e39c84770e752cfe145860c950f06b4487c5a511f714f430848af89122412441c5b3097e1544626834f0a121a2412484f290572b042418740902314ec2618122901310c4793865a90070b7446d47e3859a22ba3bac3bf0eb3054425b474f865202cc080446d88da1d5c240877a88db12242418b64871f0e3c24084830ea111162228a8709121cea222c48109061cca1c7cb5d09121dd2125c24b16ce12243be424b8902120c3ac41ad8fc60e740d6853b0e9d06b663c824b16820e3c4418911073a0c641928323002600641e583c71732069c0bd84451756314427d89bd1742071c15d8a9d08da2bcc401832f035911161258c79071e24441ce8019041e11121c7cc7904960e74192832307960efc488853f071e2a741688bab18a22042125c24b0fc714f462587e284971f8c63c83c7071a0e741df83cb05d20064009832509f62ce4415875d034e092c47d446d84de07da125c3c7073a005c191831907960c9427d8c510032071c1df875d041e2ce4174838d0afa09bc404846d098216c46268c950d123c5c04e811304f63d3c125446d970a11ec59f424b849611b464c4809973e2d1c44489c315f22e9c404832f02f606b60d68e5a8b9b15446268f4d0b9923ee486890f11f614244734b398a7615da415c7e305d20e74191832518a20f2c1e384fb18f2)) (q (ReplayFast.packedGroup 6 0x169c47d8c5307ea0a440948479044b2fec5fb89db0a9a08941ea8b0d0d46146c127c671115908967a7848d199a2c3435c86710d4504a64438bb3171627045d7854d02520f5457b817d8a36126a094c54d097e3d3c2468c73199a13ac57b86b90a3619c454385de80cb0fd42da8c9307ea16d414885c502520fbc29e83e702fa11e4032888f125e05ec58683310aa619e4103822504aa15fa094c3f50b6a34641fa85b50252185423c85b517f624bc5fb817b04b615345868331049d04a668c812907aa185423c8bfb17ee2c3412d854d0d4617dc2b641298c2a11e42d3810f0b8a2fec5fb854d0806204c07f8f0d0276348c094862d046a0eda30ac479157116d65d98615154112762da82f3093918565d58b8b110e171457b8615175e14f41f3861f859e245230ac51b04b615341f2856a8ba311e442e44e988ba0a4224dc3e50ad1100e0bb81ae87eb0ab414841e38806078c1958c5307ea126c274847915260b144d944e988f20fdc24a847b133e34cc541449b974e12144d182c515090fd61fa847918d90fd66438b8c83c7100c0f1849b07ea0a441f7853d029e13a21fac58309360fd430f8b690ba212546298479175e27042a680d50c29187e5fb854d17162efc1f98291029e314c4ed80d50c2a123423384b48c2b16cc69885ce8937126c2c1cc931755126e14885c5093614f41f3817d0a7a0fbc2c145d188f22dfa2c1c13b024e13a677f84b689370fd427484791572223c5fb854d0b0624bc0bd809d0402126c6824583977e16cc4478ab9021e127430a8c38893b153412d85d1093a33f2274cb7f110e2a845d785b3171612546a1817502f63c3448a43f598de2eca0bec53d07de0ee41e4817c83c7078c195c3e30521091e5fa84791759078e0f18479048e2a745d68b7b092a0fdc5bd8d3318a626f2123c4790b8a32441958247153e22145be85b3092a0fdc57a83f51a4e05d40bd8f0d12250fd63678c53137d091e25f84790a9a13a428d83e50ad615a430f83f510f616cc24a85cf0d721aec338869d048e18241b185828c3f187c12d8a9287cb1534275846f07c9187e28d854d0b6612541fb85cf09d61ae4693856b0d0e3422274c47914de2bac43485b3092a350c0ba817b1e1a239a195cc5315460b144e141e38b8a32440f18bbb111a2ad45c38bf107e62c24198851b065602cc2038659038a136c32481751e1a24aa195c88d17c605d40bd813d1255078e0f18291065613a462985c519222adc16289d889d3153430f83310a3613a4583461f94e60b14685432b8b8a32441cf84a7023605e454a8b89041633542a68aed0a3615ac34a83e50ce21824195806283c717146488bc117ea22445c68abb17f20fcc58783310d4619dc11681e3080e02cc30f817b01fe24c2201c4031e3630866108479193d308663a8b8a974f308454a440385222e9c1f1840308f22a846298ca5858a2702201c291021e314c404892f0b4e100a5d3c291021e1684201c13b08062e9a638c33115d1308616289b487eb0fd46524be18aba04e25b4c3f507ee2dfa201c5c5080608d419183e9076e049c25184b693430b5c499490b859a0b5c45d475d88fe2a62149c29302010a4614882d718e10a46485828516d231c465d828b052216744d08be10eba04041d58335184131c678d8b6912160a14638893a997731945b4890b051632ec16089d1136d32ee5b4890b050a335a5b4cb6905ae32ea5e1c3c9178532ee485828505162da423b8cba96d33504485828b1e362da26a0c90b050a3c6c49b4d258a3623da5b4c47714c5242e6a08d251e36242c6298b689a8b167c340c4c90d01349e35c86bb0ce2091c2ef8d270aa5185604e81690c29350e2a6825b19fa173a6a0c2d7121534fe26581b909fd34be5b3801a8f770b343dd4cb98a3216bc68f490b9a5e34944858caf18a632e269cc335020134be6928f1b1a5e24ea69bc03f068e34d600c81a29a6716cc06a86cf1a631afc20f4d2f995e3192692c4771a491ec616f87b09a5708043438d048fc70b743f14d259a4a0b5c6954d2598a6349465d8d2a848b0914696c0971e8d31ee63d86050d4e19c430588ea996b2e8c65a4d2b88ee3c6c692892f057e314c4ed4d298a66152478e4d2786ce1072654cca9125d3496657890a938b16b42d789c49a4706040c8801a9a430b344bb4d1f893a344268ec2d1126131c61458b6898cb31c46324d1b8a7a0ef268cc479111d31f61ff826098e715346668f4d0a65319678d8c9c96f3300c23f8b9c92172de468c890b19ce314c23c8c7d18e5242e68c8b7919ce242c6298c649a332de478d8c7717292de623f8b7894d729ac1688a4294d729ac46b4d1793b223ec4d14d09843234125bccb7919ce314c67d82c11a1134561638a9c960f2c1c6824d13859a222a4e8c47913a12de678d8b789a2316f477785de98e33c6c63b4bd5858e26d2445c2dd12ed1a4e23c8bd48bdf17bc349486f90de222a0d7c51d04be06bc2ef4b9798e22e5a67ec4bf0d721af433882290d0e179c2a982250a6233f42b6487f911611e443f4c0d93a20bcc5ef485190a2303460b4d0f88fe2eb2686c2cf1219093e28d824e99fb0194194838d19f9342e629898e977b12442498bbc99eb338467a8ee89a1311fc6504d0788ee11fc43e47238e46341625f85329a070b3c5584cff88fe33fa680c47f08ee) (ReplayFast.packedGroup 6 0x376a639c3c707820ed2638c0d919dd31be0e38bdc98db06ec634c0d90569237616b88dc8d23290c3484c4586be156427d4c1f89862fd244fc5a30a76227a5fac1bb14f52e8e26283390245227e44f88e28fc732d45d187e297e3166c1594bdd80aa07ea2e8c5a90ba104ce0a7813295c7331423f848515c523ee1a088fa931b131c0c3813e91ff23fc4c68bdc9407280c56e479d87fe0c9a0e6ce5f1bb6073473c4621842a08f229bc5370c421e72531c19d14c52f8e16f82cd0f65098614182608443080c11045cd872217325eac3fd1de12f2e19c83fb0201289e5e58a4108f6289a5e5c477090228925e4c2f305e220ea5ddc2f105c914e61018538976f0b344b94bb58b4614ec2e4853b1912000a0b2c59b02ca33b25d3c2c9172f0b4c461467b8cf603cc0748d869713029c06d4313802a0c4a5c3c31900351ec616b87b096ff0e74262831902192dee29d85e496ef03145b7c10116d3167407f4b498202167453a816105612c262d18b090b461a4467445d18d5e17423cec2d705be1e72533ca671155280e53682ef14052cfe14182b096130a0c2cf4aef81060f9a576c39d00052bae1b38dcc8afb0f3c2be4ab78a76168c54fc5970b911f9623f87e494c73bc45228a62930f290c2cf47c58f8a261a4aec2f112b92a0e5418aa0952706d42994a87862e2912541c47f158129ce22a8c1e94e333445cb4a6b8156167a533cc3b040629b2531c0bb01fd17962f2813e948f02ec00d4a45850e0a2400d48fb867223ea521c28d051e006a4e2c44f08aa2bba47dc0c511f5261e50982f5130d26362498bbe889311246758b9492df19542e448fb8c0204f4143801a91cf311446f48e594ca154452f48e380061722456c401051e167a448ca75003602f409a488d80ee0ee22b6c891111a15b2448cadd05ae2392446c2d1190921f666085bc90f700f41a280cf050608d229bc5370c420b4c3ee485d90ba0b1416c87c290bb261c16487dc9013282417a89768f930b744c447c585e60bc44b741e583ca07ac0f381d51b49028e05180a50b3d1d4e14782b0893b0bc4384432b91ae125446a42f988f21f52093c32b18a60194218829105f214f41f788fb097212cc2c8813b024e10fe1e483b885f31d4c17c8cb1021d0be617c875300ca113c16b845711cd0be617c875300ca113c42d82c510810be63a9806505f210fc227845715e510fe227828508ae127217cc29105f20ab421f84570f8910fe21f865a8f8b263416088e885f30a146578291086210dc1f482f8886f10dc23c845708862baa21bc7c5089610dc57d47c596ee10fc57647538f8a1d4c65a47c580ca10c414883e90f8912765378af51316127457c46cf8d9e11e45bf844115ed1d4e3a980648f8b0a4425c8285169204f41ab83928d9f2e2c21c8bbe8d0738dc6c0836f1c65019619580648cef036c215440393060354554406580ca0b5c032840318a61f8a32cc6050b7a0b4455642938b5216bc500410f85ae1f8a04ec90108f624aa032c29300ca169414885c50cb20a2c08786770bc20fe430680c3020a08d434184cd02de027235dc2cf159d1a8e5b789528cef2ed432cc403196a3be4149c40300ca1694148845f052623ec2dac5b5059e2f222e8c5b1179516d6497847b120914de31088e2852701942d285c519e216d403282930522019422c810f013a05a406e82b70a6d16d6032829108be100c2da829100ca117c22c80bd01ba02740b48403056e32d22dac28b1969160e451817b129915b653389588a6f0194148845f080632d209cc4b30ae204e2298c31706c113ae6928956894312fc29842938b3a0a4a201ccb100c90fd62848c3087cb147c29085190fd90cce2d48d1080cb0cac275833305160a1429b806486670194199840305ba11e455a433389d611e4250806507ca0fd427583331a3a0b4463d44a189d6174403283e507ea13ac199847911ae2aec0bd85a909423442199c2dd0b4e23ec23c84bf15762a1419984a1188513ae03282dd18a634821fac3e500ca13ac62983f50a6f11e453544eb98a601941f28a4507eb0fd4275853708f2169c2b08485058e345a29bc3f50b4e23ec5ea847b058a267a275c3f51a42169c23c88fb090a2a12250c51f14e5126e23c892c87cb0f94032849b09420b4423c8c531485128616885b918a6291a24dc06507ca126c23c88d70582314c4bd449b91a60b04629897687cb01941f2849b08f20b7425044e99a463c32250cabb156a2adc2a685190c0a1a9c695809c89370f941fa849b08f22eda24dc3f505220f9423c849b09420b1c4ec44a188f20b1c27485ab138a27542508be089d3146468f449b88f22adc65c897a87cb0f94201c2dd15390f9625f840307ca21f444288890a321f142a6860508de31a21f2c2dd07c910862a685370c090f9654a8a9f15460f9428c85a90a9a1814688856b04322cfa201cd1307eb0a441568bb485730ccc63842258942155a032c0651e360cac1458285044a29c423c8808844b24bc23c891483c71214488417d88f224aa094c54b0f9101960f1806509d23082032c1e309d2160c094806507ea0a440be82b907de11e45fd8225161a2fdc27283310a9a146c1008b0685730a440a7810f1e9e12e421082b908f2298c497417d85222ecc5c5840307aa0fbc5d78af70a9a05f2201c291093e3d3a094c58300ca))))) (q (q (q (ReplayFast.packedGroup 6 0x35b628d8519166d2f865d7847f182915ce2b985c8899b244c2668f1500220322251c4a317c11fd66e283a51b851a2e2f98e3482e31a2c0b887f495a700f45698348802b004400a80ca82e305c4345832d0fcd35ae06080bb0d01358601e829c8d171a2c0b84d5f80720a726acc54d1a092a0617782f51501296e1018cb6814b029452d4d2f850609846974c1b873206645e446ab8142044a03dc03500f5158e47f8c1883bf07540ef43f58ac61aac1fa851f0a26306a1fac6ab07ea309a6abca7f13360aec47b4d5383be074c0e58da087eb133c35583f496bb2abc28f8b5c99bf005400781a2993714fc0c68c9a97df045c2cd813c97830cf4080414d829a0af25dcc2831e1a0acc0cb80d9003515765dc855d1e392ee62ae85a9177216a42d789dd057a16a42d68bc10b5e27742d58bef0506205466f81bb18d2348a66fc5a919bd2056264835d09f515762ae85a9102a2ee616b8930902b16a42d789dd0b562fbc14182df15b620522aec55d177135462a2823e9a97169c14182bd1e460c24158803b0bb12ee62d685ab17ae0ab45dc4913802e004c06440b9922602dc05c870292271d8405a89129a571e2c05a895697f32fe470180f31b092fe607480ed1ae92f462478bd097b72f6c5de8bf89a13342470c80ed1b35342607b80eb1b1117e62d185f889ef0d3c27b46478a0a12f468440f981f2191a111c27f02f634ac101822302420a6264ec3f90251322614480bb092d31de2a5850f0ad12f262a1810c85c7080c1714b95865232225a8c46902692abe28f84da94d7065c063813c911b2abc2438b948d0b006c53a8d388cf731dc64e45678a8a22320d4c54b098206a223ac543031e193a07ac67b01de03ec07a40d788ea035a2b1c5630ace1a14599422782c213ba053c28f014e04ea0b1c163044e083a126c363049905be0b7821494c3004c02a40a9815229aa277c23509dd296678d84688137026c21744498892271622b89c4941f00ec065490588fa2d42468c8d105ae0b3c54748d191a20b744824a038a7e09ac6a547918f222b1a4b4ca0f14c20bbc4fb496793de2b241778a5890cb21944bf82f51419219617982f112cd215e50782f305e225a2427c857107a213c17a886490af2f2442682ef10ad191e3238d9901da385a323c0fb0c8d1f163e28a0292bb0b1c4f742e989460ba20f0c3190691077e0ef8e5d03d6367a0efc1df03c236aa383c0b9016e1c1a321c2f312b919064e18a3b05de2a8a078c64101e2190a6a7c36f06c63722549c26f03fd229e2a188a68c3716e429b4097812e00322f6c00307cd069e13581a68a5b166c27d41a98442080c549861a80a306ec0fe401f803e14b402881a90bd919b61ba866c9a9b368c2978dac867f150419f4c5f8a82048a335c33b0cd6103a5efc51f0b5a2f6254bca9709061cd25eccb5d0c112d1e28f8d16955f317c3b147298e52290424187268e5311f423b87288ee71dcc2418bde8eef2d1c241847d155d061e2638187081d0c96192877708fa2f6265cc5a31971352e0c582389a17146c6854b9589062e526a4c38d0941135e77784d69a8f0b344cc4d43926211f43834d41829e12d2699c479161934c63b180b90e0934ae13f820305cd333612a8ccc9a4f0a0c56d429580220a52690c0350101347e2a181990c9d34760c786918a8604fa094c33b0209011e348801a8087143c09440418082010c0238d829a2f182c2258b5c99ef178422c8ad1807a0412171c2f505020b8a299c54d0a65286e2a0811c942f0fbc1da4a0f95a2283c17a8980810b080c50b839114350146042805090eb33dc2af483f837607da40ec32f09a514a6294883f10ea207c286881c90eb141c28c8822907f14542908527183514a629487ef1042146c41645298a522ccc322c523184d14a6294851081f303ac07b80f91b0d08360b7820c805b3d54016415d86de38020a3c00f10e903c607881470c821912030c03f00360ce441f405f80c2017c6f3400d82ba08640064875802e0d1a439ce630a5e39b239bc0a701b906860d0804b029b0a0c01d80fe829305340a4873690e33d440fa48678a7e08e2419c09f01bd1e5678d88770f2a0b5c419483f807e069a3cacd1f0f2a20fc43985070a1a21c443a85e9832614ec2f4813e907f345c3ca8193169e21d429288668f2b347441f87951e360b2c43b4d1d9a3a347e78d88769a3b34741418f331a2d34763ca8f1b10ee14ac4334d1989920d7427f4d1790e2147c4334d13818a3c8a130c5a704c1342e1ec832f1a1315a42fb84d299fb1464198844b09b63bbc50e424583760ada0a2c145048933be0ed86bc8d8f1b1c2104ced83260af2675c26f0afe0f142bc4ce98e123e743684ccd897e07140ee8ccd09a90b9631782e499ab00fc5c34991931e11dc4c8416b82d6070a309c2810c2533461b48eca999b34140ba820104711da62a1866b021903462d880d0860701dc181475b8ed21d6a464c5431191103e2a0840e931b150c4c64cc5813e03722c5c3c70005081600c858a80130814004415b854e056a65dc26b031607fa65cc5430c2132d601e8f0f01950e562d68394895b12b477c4caf83163c3264fc71b090e26f2649c03d0689324614480fe991305d426d4c878a7604fa642c2dd130531ee0c5809298eb1c6c4ebc47d13ad1e8616b82df0f412bae1b98dc715d6) (q (ReplayFast.packedGroup 6 0xae65998ae9057233dc58b417782ee049a696c487090a1d122f1c17b0bc52bc62a28f0695cf12145734ae595e212145724cf787b63b22458c2d7059a22c2675c5c3187d088611085de99b7151403b823c999b179c666856a99a3266428c899a8443088433c4cad87221342570c18b04d203947bb81fe92a3122423e8ae085732bdc15c8b20887b10f44a84c8f8a820ef20afc33502090116022815e948f03045234bb7837a13f250eca1d0a4a32b253fcc8f176e29fa647c2dd058a266a3d3c82105ae1e9a054c0a901b91fd63fa8d66808713040214c6b9b1603dc70d4c5988ce03d2628c2d700012d9e07680eb1b3917960cc85430bc9246e48d80fe872f03145b383969893031448d8396987f14f41f34c3184062c1a617ceef0b112f360628100970b152c6674b678b3a0402594c0c502112c9603b8d50963f03ac6c94b0f8a7e0f9a582c46901f1145e2a58568844712f428284d2841319bc33c862f040e0824111450b960a142c60e85231651142e28b850b16412c163f788210a1220922e8c5d11bae33447694b0392ce3af24f6ce6503a636c2492c2311e51248e2cd85970b3a18cc27f491b8b3a04d232fc32f16b9174632f85d11b9d220e75e8eb30a5e3a0240fc4c702c204fa347c88318462c9461b468d9246246c49246458b4a10cc6ad4221840e08821f2c64507ca1a3c58f852b103d19163468b330c8a20b2346c68d0d1e14743f748178a82193a340c47f1709097e60a847717ed035e06b8e2883df07bc7ba40d79d263a4474d8e951d2e39341d080d684af095c12f88a887c316b4340406d874a0f8440b806c8d1729d4080432399b6011a161c2c313da1ef416d897e85870c8c41082c3158d0c8e16582c70fad098619182608be717cc3458de10752390a3ccc82d0f32096c3ee4afb88163bf254bc93b04fe294a51eca2311c30b7416b88e094472b6416789568287050c6964a1781da03a46b84a0b9bfe03cc6bf487b83160392398c851181d0236046887b0e61246e49e84951235273e248848f16050d4e5148353196d27067678e850a5e3b1a3a3c489090a1d1a4d9cc3f090e31aa451c89d115222ac67488a2887326cc21c844f139926ce4d98443138110f620c8a73087a2c5a4b3cc311aa525561f7894092a716741fd83fd1a460e5a4a8ca731602114c5e349498b3613f24a0c3b91ffe0ed240ec509097a2072495c1290b32103a48bc6871a91235e3218a228ecb0b5c46b47078e0e1d9405a89168163036405848cd85ba233248fc5210a5629da488c7d70a3e1f3a480c74108fa2ae2479c47d0e15023643d808c91c705fc0c6801a90f721ec3a182f50e15237e1e183f9085102de69880b7016a2452466c2cf1199236e167893a89d72f34275487b85e20bbc390473b952e121c23f873a90cb219438282dd0de5219616b82cf0e8120de432883690cf0b74561486585b20b3c3d3483791b60b4c3eb48038e021fc616b88028f5721944b34701958e0b3c4a246cf8b2205be2cb859d02dd174e17a85d28d0316bc2d489ce8cc323fc5fd42438a0a19820afc24302bd17461b68d4e84ef14ec6754127899e049a032c4cf00c907c60f882768b9714f450b41cb84da219a0adc1cb02b504ae2e585d080f704ac03d405f824a1aaa02ec05d00bd19961fc8cf68b833c3c43d41e9801e07a221bc4370d9d155e2a18c48896f0a345b344b58a3e30ba256c53d0fe10c7e18b831f0201124e57d8b0f09262c121eac03b1e410e2e06180bd0d0109f62e18d4a843b14fc79441e382ee0a420bec0d51c8904e626183d109f500062e0813912a6000425681e3097204e40be895283c70004257821d027304e464741d18c6e0a2c505413992560f8c23e8700826f0d8c45f400183a200044a8813712aa078c13e84310716254c30286ad0bce15bc12a83d511be3e5409c41e380020e2c0f143d587160b744a9438b84fa05f622f817d122109f613e88df1a8204e213ec2dd043b3be44a941e398a2254a0e8c3d502fa244425984b708be254c2ab813882ef151430841398e0211f4495409d8cca2872000cf1b12a6323c09c88f3000214ac471826f0f550006000870103a2255404e81770912315c480400183a22554479809d176a053c4a084b50a3e10c400041d1813a04da0bbc43100021c04244821d1201000630286ad03a204e4479809d176a053c7a7894118b20f54480832f090a0e2c48880011e5104e6479853b0a7a14fc4a08901106e04e44aa827d1ade05dc0f1891e84fb027413e8701096a155e0a78c8e8273027409c853b128214f448088f3013a155c4a484bd0c0e071435684311e4d09f629e827c91c70fb42bf421d8e0208742438910843b0874465c5a5053d087638085c51eaa087446581031255078e24a892a813b28f41f7890103c6169451e809d077e238a51ec09d1dfd22fe25e850909e505de2188955123e16cc197851f16ba1e0433f8c4302ee1a942a48585097a1eac32e841f1292107406a834d147a22fa6b7c45903c5027629e809c988f150c1348c468bc713542f1827e986335bc6188551186d35be2a6854f1859354e61a8c3d0a9630ea330c4bd114a33bc330424f8a9a093c30446478a9e191a569c40d15a50a66215809f0ced033e01e840d1e1e033a13fc27f05312c261418b08993305ec3388629193213520efc1df1aa5) (ReplayFast.packedGroup 6 0x150c4c68d1f0d22048c02380a9174629ec6a381ef094a1a3404340a980a2130c00585430246219c054833714f902a62dc804708c210cc028800b0a862c6c04184c30d22066c4c685a30036261c05180ab01e9011e005805109861a440cd85430246168c02383f917460cec5768986808f002c02884c30d22066c2a18123131a168c2dc8b1b08d611243f48083066e011a030c4870db1002e02885b9001611a45398061050602a40b28f75031206740418a75198d02a60308283001629cc2dc846900a2168c15e8f750106331c054823515f63c8a054c00b00a2130c2d180610b720af40ce828314e611a47ba8083198e34b44338c5f06ae09cc03e80830152129479180a31dfa038c1ad82610232094406b81e7033f0e9c3f04061801629cc2dc846900a2130c03081651eea3cdc0418a7b037a27ec6a3810882cb130c09f8cc90b8e0d0419c8b1d1481018643380510986018453d81bd033e00fc62f8a7c80c3002c2dc846900a23324261813f0a823c3c2d185c70b823cd406e80f48017014426185b900160a0c030860d0b8e2e8c5db4061898611ac22482bd1eea020c584400b80a2130c43385a315a20c4c79b816507f2089c26e803f00c2261c40f800a844f168c09185c707a905965688f7510ce329c69685b908d60594128827305a20c243e7416595a23dd42dc846b0892020c79b831300a2130c2d18d5709ba00fc0b28987044e109435b4d5780a2130c62f886714f92b4602884c3027e33242e38ad1067218341468d4695a3219c02884c3027e150453ecad115c51f3e3e7852714f92b46295852515a220126a3c4c306822902696c05119c30f041e2869a98b70b5c62d4cd18ab2244262dc2dd11a5315606c82b2976f0af479180bf1de12e0e16f86d896373dd479a811c961707041584ac39de213145844a778baa0c22433cbb500a11fa61a2841308d620541ae834d87a2109a028ca77069a01443f485b910ce144c6ab4a778a3e141c1a6805105ba29e24a7c5c5187d1fa6561851314ed1f9e78a88ac8faf0b7c3eb47a98032004c0d147378e6e0ada3afcb8308fa1d7a326c2d7129d148616b87a8869b0d34184826f00a212d625a87e9096a2c6c3f3405180a20d3432684470a422bfe14182bd03420ac2346c2d70d192b4623f84850fe514863d3851f0a421e7e16b879e8f4f16e416f87a681c70a440714a81805e0402520c5a514ea261a102c0130409265e0638cd0928716641c581348c6f0a2c31b43b9876a357c1dc491f88f211fc520464d80a20b7432644f98b3213e421749118a7a3152414ca471e4513f633284fc8d7f2b4409a464d923e244228cc66508b213f61a382ea83f3052c0fc43d587aa0402028c34d00a2349c27e405184de20fc085805089fb16e4339851f0fe113ae2438c5a869b16e41a683f48017002c5db434d8b720f941a689430b7206ec68c882905ae13aa1a6c5b907ea16e41a683e4883b012c158434d9286146428f8aff0376250c28c851f0b722a042218b0b07ee0ac424a859b0b5213fc27e834d0a92107435f864c928716e41fa89970b720f940dd82d7167e250a668c0bf0035265e4cb85b907ca14940dd82d7167e23ba57bc48708f21daa3ebc2dd0fad1866117861895bf0b5c4a144df958a137c564482985063c8c4148972932f16e41fa49739a460af216dc2db12e60b2c3e742db858e0b6c3da41b595ee06d2386c41b050a3c340c081910b4e1714052870d1a8a35ac05f87488e1b02942cf41b59162351c3fa809302ea2b7c3868997097e177c33781b5072608042994997859a265a661c3ff1a892546353868719c235623a4c2851e1a064409d841b0142032a3a2c9510e8a1d223a3cd2d0e8d267604b85688e1b33e438647f589b61fd426d899d162e2bf623b8b0c933b0f8c53f46998a7a1a624c7c3f9131d264622c82ea931f178422c8cc289b7136c6ba8a7e8e1b0b344ce44918926124424a8afc8c5f031466844db8e1a136c3fa461384061c8a26dc70d1336263c26d83f514fe35dc0628b7701fe03941448287007e1a145438ae90d821ac47ca8d5a89b71c344cd8d77131e1c345108b21133633e459b82f5018a0b245bb80e501fe1fbc1948175007e0604144887b09b61a143378b810c5e184a386c2cd13221c32699c2031ab12646166899099a32fd409a499194fe0f8c4c84ccd884208646ac4a5d84d221c452e4af7859a2bda591c2cd131528162a68ccc931f2814166898e95ef33444c94a8199f22c8c6b68b34931f262c46bc479131d190e32188d712e528166998af691af190c5408a048c87235c1778643133935de15f88f69aeb318c6b74d71807e29d26a4cd49027508762e1821c9637145458d4d6f859a0b7c3da4d698592266a6b3c8751e391fd63fa874a96232c8422a8b108e8b11ec3a24d5785ba2c823fac47d161911c61fb8471083d1c36386847d131d03a607680e91af1098e1318d56874f17cc07683a18fea0e9c1d083a91ad104c608c813091d3376c0768e48919f23dc22188e884c7098c4b982c1119d356e2408b169aa70c7c3604d51829607ea6a7c12d085e11a2096cb8902592fd60628b68827b16645fa4015802a04f23f4c5210a0e1fa26a4c1130d56337c2454d3185ae23ba56fc2cd13251d1e3a38ade84c70b441314cf78d0e19f231bc6370e6e0aca11ec0750479))) (q (q (ReplayFast.packedGroup 6 0x26e423f89de908b265c69180e48f2f1ed400b835d0f2d1cee1ae873a8dcb1b94241884492470ab4482491f850e265c5e08a44920b0b743bb485f858e217a46bc2c5156917062e088d7191a080c48f48d791ae080c5188477146523be650847f13a123ae67f8b8e91af24fc5c845338b5e16f435685e70d4e1a1c68884bf0e561534210853305ea26723c4cbad090e1e222fdc54d0bf523062a68cce917b210424386e489bf1eac26f48bb859a30ca1fec59d07fa0fec27446d387a21b4a43cc54510f11d1e39d8f0d01fe06443a34663975a28ec55186631111221616e8aca845f2ea45d8888505c628da043c0c5072e04040ce808680fb08bc03e489981be20cc1fe813490f3169c0c5826918f632bc0b7823890cf2914274451f8a3e1224482485f8a1a2a8a3bcc443089e2df233ac4550ce91c664d384890e311d863bc876109062e4a3bcc47f090e1de2319c59d0c662522038c0711935215e42b89688b231644491475d8eba2af20f3c5ab03cd11162cc8cbd073106f60de844490b70b744c04823932e106a40fc2851a911fb643c848111311fa652a8481145d1f6e4d8848513850bbe320848513622a441778a2e8f830b3416e8977090a25d23dac71703220604385479787fe19da3a3c0a505311cee2ce82890ced1c5e78680e501822912385ca45148e03fa0dec2c7037a120c3a346b789422b5a2f4c2dd059a1496385848712ed145639d82c70fd226dc24187108a270b3416e870a8a1b216c50482e31539141e50382e31515098e78680ff19be283a00ac287002906f638784810e2d059654484890e79017e02f8165037a0b3428641bd82ca017c292851300160b344f94165837a098c2f4800b02ca35ba131c16500be0b3413141e78b5a16bc4e441bd80be1f6c0de805f03ce1f6c35b42638016264c283899483cf0b043ed81e70a2a002c3da87db04c514ae23d848117ad06f629581bc8d6f23c42838bb511dd098e00585b918c6098a295c05f0582143600589950a1a26620f3c05f00160b5c16688bc810f062453a405f810e14ac00585b900be06d40f38796893703145e58c4917aa04d20f3c1e71add017e043805f10220d045a78797031214ec5d1876a80bf14ac24d800b0a5616e426d87970d6e0a147f2841b00be04ea3cbc52b0f2d1dbe16687c08eab1fb43aa847b0edd1fb6244847d16ad1f0616e898482e706e410881728b77130c189452b82ca14942dd80870a56002c3ed81e7059a1f020f3c1e7082a3ccc3f2c339050e265a3edc52502ca002c336c2cd05ae23022ddc1650b75194633686511b820de46e547cf814204ea3cdc48908fa268a3a8c2cd0ea11dae522899701fd05965da81648ea30b5c3cd474789122692293c85f158a0b8c50641659296059228fc76b08f61d420b2c51f103d021e043816500162c8a0b2c0870f9e14940058ce4810f021c0b2849b80160b0e2dc8a7e82cb021c24d82c302ca149c3a387db03260f8c3f247db8e8e021c161864f0a820f8c5714747810e0594293849b05861d1c0c9800b059a1ed23a3c0870586193c2a0874682cb002c3e780871332126c161816503260b2c3f641658f9e021c161864f0a822b9a043c49b0f9e0b0c005852b0a4a021c0b2808705861f3c292800b0c9e150424289ad058e2a320b2c1930fb60b1c3e0408790460f8c292852b09361f3c1618165102e021a411c7cf0a4a121c23c876e902f064c40b449b8936208c23c88ea9047002c16088d689371f3c292800b09360b0423c89d88fd715dc1e085008fd3121c63347cf976a0b0a2ddc5250a3e002c3f442c3801616e416181b50a3e1faa161c5bb05850b6e4ae8ac885871f3c16d8447001616e441182c310cd208e005882312fe0b4443588ba85b71f3c4fd82db190527ee22387cf8f9e207c4a5cc630d6d1b7e24386de8f9f147c00585b909b601943e7800b0b72147c26d85c5187e1d1a36cc6d9137122c611f887f9ea207fa161c2c310d7169c0c58c7b140605bc78642db801616e428f81b509b6111c63d82da90cf0b04627482380161ef42958992903f002c166880585ba25fa3f5c5250fd30b344f547e1973611fc60047cf8a3e1e5a3e6c4870dfd1f1e4dc84870e311e5e00588b08f2711e455846d988f2274a35bc2df059a1ada2acc55906be140235bc00b0f6a147c3de469185ba2a6a2e0cd0710fd13ae19b8c5e8967028c065442589d6318437b43d5880231c2189c33b18bd01462d185411e0d002e67c82d70016219c0288ced183e06f60de850d1929079e0c981e6844f0ff402341bd9296144c47a418384d23e520b2c165172612045a1416588fe2d8a055cd011629011e0ca81830035002e433804700a2219c00580ab0b8e0c4c1418cc707f60ff4778816481570144261864f1746048c58d8a7b037a351c1ea8d1f044d002e43380470626002c02885b90156171c26182bd1612119c67084b3079a04e2055c0510626193c0c485a30506130c0918d1f10ce2c6c1ea8cc7161208d42778efd015616e462c43d58b8a163402683d50a4a149c3c987eb04061f1a1eac3d50a562cb450f820310d50f563e687968627219c113c2d7194d002e433800b008d079e08b8bef01c71314263899681af166c054ccc50565021e40c847f1009011e02385b90a221fb428a8b26808f14ac29285131045002e02884c30016) (ReplayFast.packedGroup 6 0x5ce00683d30f8205960068ae1001a169c0b28545153e32ba0b2c00d031605941cb83d308ea16e426d8caf0b3a0414218822f08b206f20b2c00d03160594501826b1ec607e20b2c00d08ea0a541e985b909b6062c30085a710f632bc6a88845081a05bc18b81390a5a07c41e282508273062c43f82368147169c5358cf2801b00340c98093001a064c32785410b8e130c66e85a702ca105479980a3007a05cc54383390d3604e415083c51e9e2cea0b9ca4502e6006a0b2c00d0326193c67685410986337479982870f82180419c834100350036693800c815b254c69c87b4801b00346318ce702ca00340568225028233441f0805f0b72119c21b84db068616f47668eb904521a9c3d58671048e0cc44cf4225844a33442dc84db00be0d0c22b82290fb616a440286050d4e19c4123899f1a2e26aa123c05f090a0cbc30489bc8453017c2d785bd0d4e18c411482c70a1a1214123422980be0b6c17787d90cc5059600680ad0b7205942e28285187e08a41258cb114fe08be166822e8497115c16142298b4e0fe42f08665017e35120b2c0ad001a169c02f85b9045205041f084db08ae16f435386710c6205940628bf502020ca40a58025053e334c07e824b100a2f6426989fd12d6260c2c38bba84970ca402f83e10b7a1a9c318824b058e3efc2938bd91421092e02f83e105b62f641628ad682cb017c0a083e108ae16f4353868702ca08bc29e891112aa15241c6824b1e721eac04684a113ad092e16d84a113f908be38c822f09120b744ba422f8e261c6c387832f17bd059602f83e108ae16f435386870c62059429e891112aa15241c682c7045e3ce429382f509422842117c6b705b5059602f83e108ae16f43538631058e0594117824709120cbc5ec873e848f141c42c422f8e86122454842298b4e0fe42f0845905320f1c1ae8003053e13f2056c0ad04520a442f44229815a003402f85b90a2a08a4219846502820f842de8eb90d4e1eac338824708fe092c26d422980be16e4114846b045e0d743da424b8c162afc4f082f304b9091e32082dd101108be69f82130b823a2a114c2cd0ce902b611485b9015a2412114c2290b8a132a114c05f001a05042dc84db08ae08a41fc8905018a040419483550f6a03fc0ba831f1a72205413d8d4f19a6152424680fd0cfe160416d422987f2357420881050d7e02fc299829884332e545bb400d9a4e003402f8cf90526086412387790b7a1a9c318876f04521d241f1824a845308bc23f848705c608a2123c219001a33e4149805f0b72091c3868281036a115c2de86a70c6208bc24382e387c60b8a140c7610f6a00641ae846b0e8d092e1488760845f08bc4df42198496003467c829300be0a042de86a70c62086406282e308fa0b344ec421987fa03fc072859705120f9c10c8d2285c71cb43c2871d0dda0b8c3c642818b72115c26d4247801a1dba114c895181e278c60b82e314a1044e089813a843334e42a340ad818a2fd45a8400d9a4e02b42dc81b519f20864006828508ae0a0411483e301fe1d24123813a8453017c1f085bd059a1a9c11482e7130633d442442e78d5a179c2a6895112fe333c42342818b7206d422b828104970a1407f813b018a091e05f8112801b16e40da81c900be115c123824b001a0f8c36382cd193d003602f8457001a321402f8457001a0f842de86a70cae19c426f8d15066233f426981750b0a17f4203424b87c2115c39483e30f120b344e18b4713dd091e02f84570392091c12583e30d8e0b3463a424b80be003464283e10eda017c2de86a50cba1a9c31882c71f7e2aa420184711569091e1f0805f08ae0b344fe89ef17b20ca45bb872108fa277210cc0ad0b7206d467c8a7308d20864148874919f216e40da80ad14e611a410c8291050a017c1f085bd0d4e19c41fe8f0d01fe04140ba81810652265c5578335071d086602f83e10b7a1a9c3438671048e092c16689e1127e10846ac860b1a220864420424b80be0f842de86a70ce2092c12e860b059a270a12ecd0f1825092e5cf847f1809091e0e4824704960bf41fe8135018a0c92125c3e100be16f43528aa5001a32141638abf1552174c508424787fa041435f8135018a02fc125833510cd003630286a70d0e16a4395854d08421eac4278d0504ba344412d8203001902b605685b9036a33e42ed870d048d0a0616689c313de121c0328720848f017c22b86e5048e18141f186a70ce21a1c1668c9f117a1f1c66685de848f091c4e1847913b9091e02f85af0b7a1a9c33886310d0e1dcc123860b14762224140820306a20b9c2398b8c8ee72e7c23c8be68dcb017c39486050d4e19c43728805190a182c44546e580be1ca430286a709be1b9446b476d858e284226fc05f0c0a1a9455285a9058e137a394c2db0f92017c2d785bd0d4e1b941638ad68dcb18c4338860b10bd176e22c83f90bc20d7c14c45338b4e2a1c6a240ad8b7202b423587970eb602b638683f90a6603145bb87b501fe34e40568cd28b031fb43f48b5d0b02176c3b6453399f216e40da84570392241417e832580be0c9439488bb0ee6181429986a70dca1a1c69947738ee611dc23e877c89970a1430684c90996208a388c711090e11e438a4711936a11f438849498f6a0cd45bb48d7858e235c23c8a9c91e70b74479897a8e7b1cf423e8ab0927f)) (q (ReplayFast.packedGroup 6 0x166c01784b28d273b346ed869315d50d161a283f1062e094234dc0170026032a349c37b07823b7201ac0350b7210dc233867780be19d4474466382a60c2a24cc541066e126210ec21d07e1137626e83e687d337a46f7852f1be90a861f48546806b3c6c33b8f0d057a024c072859b0542119c21b803d005e00d408b86628d17201c24386e08cef19dc2f281930d051a262888b328d0709cc184467782163c6c33a843708ce03e407a803b0196005c1a488e907ca062c3a48f67061207b415b86638fea2bac1e383c10cc519d60b982830a0519ae264816e82cf068c0b38a7a8cc70edc4d9464b886e2bba0f5c467086e020a0e9c1d30bd2075432541d383d6074c4f68e7b0a5e39c232bc1d31cf5124e258830e8923124424989cf1631194611883e68a4f1a84293464b9a9a369a2e8c6510ba118c6258830a8c1b03b430686828c47151c1f34617963e1a0a306c37b06d238f20aec0f301da0572305c03d007e03922fec5fd06f60e1c6f945fd9bee0e046f845e99ba636c42978ddc8bb72ccc67c8b210a8e2cdc1db854d122e17ea1b2c37306c9174e220880c8b6f151c03c83b68b5f1e2c5e7882d115227fc5b9804f00ce03546b245ad8216015406380e48b0f103410cc3350431114e2298441178d13a61f882e387fa041409a8335017e0b8c274450b8d6206fc786862301c9141e283850a8b0b166c19345819f0222821c8c7fb0722204a29cc50f104914ce4ca8505132514ae51a82031101010e0218cf714b5149e4298b348a2f080c4434515890e11e43b8450d87ae2dca285cbc5182e12545ed4507977a2f445ed45039e1a03fc01d8efa849718fc206824a845308a407244eb8d3e2cc226fc39914861832222c33b088900de01b866a89b714ac5a9847716bd00de19d8541077600dc345818700f10f2662b83c90b950bd63a1847d157508be17a8489045d132e265848908f61ba2265c6e708fa21b225ac4b5091211ec39344b5944a11f439243a387462a1423e87328943128437d84790ded1286243847d1211125e39a847d1529122e33886870c123364250443f8f262a62105caf70ebd05e61f7843f18ad018e0bc820b00c511ce36e847d101d105629f841488e316ac2d68aa6882b09ac0dd8871047d101e17f856a8807100c242847f16c10d4e225835287e70f7435685e70a2d0e8e244847b0e710e3e4758cff0d250bd637a847b0df50bbe381847d1259092e0cc82f5092e2f2c1a08a44843b0a4c77882c684330b8c07f4069849601a20f3c21906a901a616e82cd00d20b7c3d9414588d619da087cb77067208f2056c0c3017a0e6203dc64b170e159a034c2cd190a0b3447982cd00d2017c087800d00f615540568145055a21f435386ad0d4a1a1c2f38aa51116079c10e82ef08e60e3c52d825b080d0e3e426884f0e55079e2aa81e7071e11e44ec8415199d0e3e420847910850bbe1d1896c843b20f44c28981071e256a0a2c0ad00d2043c03d8555001a0b340e4805f042e0ab443e86ad0d4a179c552814518f6087424281f105dd0e8e4f98a0105e23102177c9ad12be26a424e89b0843b26fc4dd8961093a270a0a2c6c30d8a26140a2898883cf15541d18976815b0b34034810f00f621ac0568555001a017c445848508f2079c34486a90c1e21f467589a883cf169c4d18ceb053e210c00189d512ca27741c68538815b01a4087807b10d6155416683f308e101ee166807b05ba25f423f897680f70b34087800d00be021c0f38329015a06d403d821d1e4e216a10ec6a70d5a19c42f3860905de25fa056c05f059a043c006821d052203141aa87b5015a064400b8119170108760f38329010e08744028cc117b111ce41d88c112e111c603286d8882b27642a589d4880f10844fb41458a9a10843958b55028a15a2201cb4109022e421f9c193190e131429d8ef3129e324c24543a3850a11e45598b4b15750e5e16b8830871f080c1a943518bfe0e8c28b406980d20b34642406985ba01a219fccf915f10bbe4f58847170a279a173c53b1de501a65fe806900be16f4353867117fa017c087800d059a25dc4bc898107e6130434e827b1e1a05d40c984e112fd08de3cd870f08f61c520f3c953179901a62dc8a7f021e0b34192823703ce017c2de86ad03b61a9c33885a50b72254c0628087020204d4194853108d2052c19f82e70c12271c177834f00d2232c4d3847b13a50b9e35681db0d4e19c44e589e9069e0b9c40e8069053e26aa19fc9e70c1227c2043c193010d0c9628982cd05ba11f44bd40e3881e038c33542f58c02306c5e4859b14d50bbe4f589e713d2010c4e342e793e227e430b89cb097a226c4fe41378a9604dc63b42e38b3a247a0dac5b903690b6e25a850a858f0a4c19f408791f6021a161c3ef1a350a4e26284ea85030fec69c42478b4e34ba021c5b7008508f65318716846f0034087422f88fa23f2114c03d054105ce4198c9101bd04e643d80c718f609a40b98f6302710896227845714dd01ee0c58354801b00340c5809300f507e67568dbd06d23a920f8c545031621ec6578287037a0a8403ac0750c4106f610a8cda82e7062c02a81f482df0c9c0b2c3cb0a0501ee006818b0b4e059443d8f0d04d221e40b7823700f60c3a0b2c165001a062c2d3817310f632bc0b781bd19b6004c15041bd8a8a169c0b7823d1489) (ReplayFast.packedGroup 6 0x5478680050fca103477c87f5018e0a1c3b5831702e601340ef85910a760b6c47440058012007c0fd800480830edc1d389ae800b0c2400f801500960024786859d020a117c2cb80e5018e04e4143809304260af40b985a70c62010414f85d70ae602043fa863303be174416d83c70d8610f44418005054e14ba020c1390096002415e80151e1a1674082863108be166c2cb80e506160bec08b8040803f005402580091e1a1674082845f0b2e0f9c07280c70b36024c15e8139003e0134184826f022e072c3fa404d8a160c2200fc01500960024786859d0c620412004c00918c6007a015c5f30eae28b443b8b590406040c708401f8272002400a804b003e00fc0158233007e34dc03c8084805710340e18ab701fd007e015869f0012005409c85a7003e04142ca859907f63be42eb8a7b05b60d84026881f0fe9013634985d10a760a8c0f2401f8012012c09c801516de00ac0b985a708be01ac0a98309003e01343d485d700ae01bc04c836301290136161839d06ae1a7c00f845f058619542b980450d8610f400283910a5e017c15388828057002400a804b02723c8c05f815300561034042804d18c634da042c53d02f100ae14180090056204453b82b080570024631802a80db0e9c5b8401f877e124a004c015001200fc1198139002a012c004803f003e01b40c082e30ed6151c18c85ec80db00fc2d383010346102c2f883e5004a3c02026c3391de100ae09c81a0803f103407f8597148a161c1f383390a8d002600a804b02722dbc05f8153001204141fd83fd1de2041477c859507ce007c1508040803f04142ca8d4a801304e4025801516de054c063845f003e059c0048193009a0fd401283e7005616da026c015001206045b780c70ed6064c0b384090272013433583c70b6e1b72026c1ed061100260b38015003e05cc0258b6f0812117c09c815305360bf434f80410312323c107804d001201ae0358d6f0fdd01ae6b78d68801317441e383cf04e60794361800900be14e42d74009938217a41bd80091c8e0aac73a404d827201042d384c30246171c2cf404583a60b2435b404187ca00941f38547076e00ae1e385d1036a176c597401f802a012c5b7840908be04e40a9829b017e129c17e82a504fa059c02084cf03260624647804d0abe29dc00f83c7041e09cc06e81e50d86067c00483a10bd2017c3fd4009811e17f4004805f07020e1c1c88ec4801327041bd8e991cea3a240048044803f157c2e884eb003e01747678dfb1bba00ac1d486570121017602f8688803f376476f8df91cee075c02f8511003d01362618cc70b8e048a020c45f16de02fc25385a7034201041e383b70a8e18441f3858d004a015c0378031009a01ac347802b06f2022c042806c808309f42e88b3f03920bf40f6816903760c3c27283f50abe13ac25780dd1f963b7c6fd8e8d1d3a3b940208e4b00ba090410d81428343068459f41678c62012a0a9c7bf1f91012e00a85a700960af4786809301ca165c14380c70ed607340b3840d062e1f9477c87f504a20a8c0a9443d874e1eda0e6c01500963c3414380e5018e04e43b5859702ce1f9419a862282cf012c786859d002a296408241078cd2185c07586671b05012e0258c63020d054e0a9830e809700540258a59087a0674083819309d20fd40e68ddb0a4e14c4329410794b2005421e804b0272041c01f8233033a0b6c66f80dd11d1041e0838491018e059a21eca591df1072e2ba85b68097005452c8ef900960034171846c833b067421e404b827200540e5803f009608ce0c4822b86721daa0e5c0150272296408380c70096059e0c48a751e21012e0258166838700fc2068300827300542d381390396180415e8f0d0126039422381730b2e0a1c2bb81c30afe172430e85f91e36077c16d87f50a760c24474840d05fa08cc11588750616044425885d1078e1b0c4e088830bd20dec73a8e4f003a3a222bfcf0d050e039406382bd01261dac52c8ef90bca12443fa8531066a0fc41284577802a072c7868287057a04e42cd81bf14f515d61e385d08a77115c2e9452799f210f42af85239dc613ae29384ea89233be416d81cd839a067434941cd99f210f424884a51dc1072e1848199002a04e413682311e360f9401283e6833b29cc229410796d2041a027c5d10fe900560ce8015006b3ddc0724015806a318c0ce8093061200d40ce82bd002a072c0df8b7b009d072e10a81ca809f067478d82bd006a0054109843708ce1fd402781cd04a2148c1a185310a7a0f3c3f5452384a2138c0b8853d079e15da271cecd1d920e1c6e341cd81061b92027c1cd0a46017c52b8c23113a080c0278dae807b00f42594393807a0d220cec10b006a318c18586e90dda3be401a8575033a14ec131828505061fd43738250833b15d433a86e90dda3be421b8083006a169c2bf857706ae0e4c325819d0bb20adc27183cf04a219dc4cd464b84c60a0c3fa83cf04a115d601a864b0aea0c22325c6ed1df2192a376cf1b08cd1ba622380348dcf3cac0a943bf8aea17241df86548dcb169c15145f58bea36a236ec65507cd17d6737837b1ce514be43982a90bea14bc70f44e389c60aac1538e2e89c7138c73546d997560cb45b846c596ce31aa361c3a70fed1ade1d389aa8d4334d41a4469f8d620c2201ac5a7006a042c78680e50b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x13600e80350b4e3bb4032892506a9007600e80350c7a043c59d401d861200d4002809b00fa0074137804d01fe03043508f1b01320a443fa40998b4e0a8c04c404d803a026c137859d19be01f400280db1e3611ac7978144803b026c03e804d04e600d407f80c10176001417e85a703921ed46618f1b0d621124235816307ea39e44748e8b1712394400e8eb8809b026c03e804c8147262c19f8af30bd62862050c9df149e2ffc44985eb180901361428289009901f601a80c516ee32c407f860b01ae0a2403e8130813700d478680e50176024c1aa804d800a3c6c026408b871e1704538891d0a9a2c1a03fcc010e62294444a8c31181d01362ce87f5089211ac0a283c102ce022a01ac0050cc6117401a85971e1a013404d83d300fd026e02680350b2e3c3407f803b0cc6001422e80d90612028c0c480a10b1616541858efb0135028e0e1815280ff06642238152809b00d42cb80ff0b2a198c0028003078e0c2c7a9809a808b11644c8823509f900d61848005006a0a0c15e8663008a352c4c8861d0332028a022c283029a3c8c15e85a70966140c15a85d5093e13e201ac3090b4e198c01a829f000a09bc136807f0616142c24f898f009a175c1f681590b4e0a7c22e8d3704c61674142809b041a0f1c1e7835f05b601140b889c10d8501363318005006a09b4185849f131e0fb40ac85a7053e01fc137845d01263c34114859d01360f1c1af85d705b61fd40be804b02e210f41548ea4807b183408340358cc6001422e803d009a18740c581990d3e0f940b081e5006a05640cf83430399067e22c88df039609420b0c03d0ca201360268308814308ac4c8404d809a09cc002866301fe00f41448d230b3a0c2c0ac835901350136139803d0cc6064c0e4803b0d62001422e82fd06163d4c24f898f0196005c05083490d6616fc3fa8161009a10b20b0c3c106be0fd40d080ed009500f60cf85f90cc63c34185859d000a03947a9809b033e18742d381610b3611741f2817d039600f40e6c1711c7603b46e441cb88b2264418b84fc833f0c24139816181ca3c34331859d000a0c2c7a9809b06be067a06cc30918c6165c78682b305622bfc00180d902c2175466a88108387164c0f68655078e009427f83f4837f201c23f881a83470e6c19341338ba204cc12841a19b6236ac6c7801d1b79067e78681fb050e071a09cc1390f39013e1a1804e80cb11ac224806482fb3c340ef8287037d05e61ae859082e7140c15941678c162a1a0accf531922036a0a9c3e50049050e1908449010502660a1846b0131050e1fc8bcc82732f0c00b839c8267103465a410b84a20a5c04cc09901160e241be83831b89040e575837306e20d92073c77f08fa2f9200ac0e7002a0da41bd8ea881cf3a846da836f1d3d012e0258d8a80cb0fc41a180648133022c04c837f06ee375a04ccdc9070a3b2a048c0851bae383c0738e46811f206c23b8812810b02141eb83dd0ff1021640c83d90fe50196045808e806b06d43f7400d821600d2002c005001a042c0724005801a00140608054801b00140068065010a161c5bb4065800a0f8c002800d08c603145bb8355021e32c407f81470b2e0f9c0ac8130801b3be4006403f9c8a13c46c3400d800a0244006803f066e08f201fc0050122003406b83e3033a020c04c803f00ca0d2400b831b02063c8c12383f5022f3314474410382e603d404c829b0122169c002800d01ae0f8c0ce80831ac1035e06282188133001400680e501760b1c048860b000a312415e8093086e020c00683490fea0c5c12883ad07cd0036002809101ae126c006843701061372006c091000a035c24d8b3d1e1e10dc03282bd01be0f8c3058345013235bc00681c71aa102661f8809881af0d0c14a80c5189235c409a4091800a01945948091086e040c79180bb07c6087404580d718be2b8a081c091000a2ca421b806507c605cc11e8103002e0a4c0c9821d011635bc04c4103822e2fbc26384c5148d0266580899b010205f2047c1b5011d024600283e301220014594843700ca169c0f1809901161fd409982bd1a4e040a04cc0050122169c0f18b29086e019404c810307822bac3fa8d2702670fd42934103800a02442d381e3165210dc041861d00ca0f9434981a10fe902660488005165210dc2d381e3057a1fd41e08aea8123001404880959a820f0c78c4091800a2ca421b806507e2022c571408f87e20ae2045c4e301160de41bd8dda811737541c08edc81032ccc57483db162d019603280811e36001423384690b0e0314099814f061a3e3a040cef900ca00145da808b018a3124040813481172ed403284370686020c61f406580ca00145bb808587c6118a032cbb5088e0194042808b07820684137857c8117021403280051df22ddc21b808307ce14f422383e305222ed43fa83c118c6138c34f81710bea07543494085800a0f8c77c8b77086e020c1f3853d15d62b8a032c0051df22ddc21b808307ce14f42238bb5057a3c34032828715d60f042718a9302e206fc0ef40658fea019457240818b2a0fec01f88cb068d01ae14286ab0275013625885d08097391c1bd8e3a802b36dc1b18db8800b00542d68004803f23a407d80ef1b15002630583190ed5001600a813900123c340728597050e031c1f3876b000a0cd43f2854718c6002404982bd01ca) (ReplayFast.packedGroup 6 0xc6c18e84fb00622de4032809b014214244418c5c80cb3af474185090142032a018c0c5026a161c07f8cd304f603f402a809900fe0194284803081333af475783751b7d023600c8213000a01a45bb82e7014629fc3e28b790132023440a809b066202842848ea4811b10cc2308ea3011a39fa051c0d91df1028623f8c0a81372eac5d28551176502667538e83011b0cc4065407f985230742a88c2280cb01940f382e50cdd01964728a6c80632db42408c0a805700640138005002a00ac018808b0c720a4c046832901ae01fc0328ebd1d06028404d80a30156141423f8b1280ff215c3d5807f0a12190a046c02700560054018808d052600640458b770c7202845bb8019011618e404c84eb018e0cc47528e7d0137142428d858118550266002829316ee3af404d80ab0a0a14cc1628a78811b00545bb802700560a4c01880050c861eac046833101323b3c032c0c708fe1cc4428806504b9032e5d58517147102863f080a108fe28d45cf8b9909ce2202051c0a315e9031e063884b10c1028e05188688117062c0de407f811a022c23f807e8063009c40a802b102e005400280691e3629fc3e28031062e2ddc219846117c22de428d8eb8806314042968f0d01fe07b42298469018a3a3c75d8eb90aca2f82015c01500560c5c065402b800a036c001801500d2009c07b802b010e3c6c3e28967006100ae00a80db000600ac2d380ee81ef169c2968f33195e33c2015c0db0032009c00a800516ee03ac6578f0d0426064c07b83f101f200ac57140f98f56023432180990662270420140f7899213ea077c343018a21ec67840eb8b3a1612018c46b08923aea015c03100563a7c1bc8ea880633ab40188eb681b70c6400a80cb96ee2cea013c3cf004e032c0018c3f1e3600140658003004e0f9c034855f0f8a036c1d98015000a05543da8627025d036e00a8b77000a05543da801709921e7406d8465086638bc0758e5481973c6c00a87b5000a01a418c8b770cf5009e78d8005002a032c0778026807b00f47478ded043639fa077c62f176a29fc1a1800d020500f64278eb11d6a3ae46f683a50f29009e0028015019618bc22483f114fe003400280270079032e002801508d611a40628953025a0f4421740c797621f2c5d6409387ea2c0a048c515171611f43b1408d8c82202417882f312c102067518e7f0db20204046852a80cf2dd4033878e811b0cb41988b6a81030cbc1988b4480fb3b9c040406d994a2a82024c1e901bd0056006801480630d8c752402b86da0d9c7504015802a0a1420d8093032200ac3e780ca8057005420d80bf050a044a013c0690f89005678d8015000a1c4403e82c5090e125a00ac00502a20054013887b195e16740638105150e0a640154027802a00140138151000a117c43d84590061005600a891b002a00147a98ef900d21f14020c0411c5e03b46dd404181de03ec6bf403d9d6a36ec1b78eaa8057226407c4015804e0014218845908be005407280ff16de05d40c98191051229141948587062e29fc06f80f1096200ac3e2802d942e2fe40ae8d7e80570f845ae851e802b009c22f8459000a02fc2068833005a12c40888f6700d208443e2806914fe00541e38041076e00ac036403180d220cc3e280f6805b009c22c883308be001407b8069020d009e013802d195e0a140f8874c805b009c657818b001a0a1c43d800502ae031c4cb802d1df20a1c637873b012100b6013887b195e0a1c4cb800d197621ec063824b081a00b422d8caf050a00140ab828901be05642528144805b32bc143859b0b2e16740c5800502ae11a453f8c6f0c3a0d741f881390079009e3ad8ce7000a01a40138ef90ef5009e0028069029a06040c8876b004e0a0478d846c804f05340c88079029a0a6c0c081910ed6064c00281570b4e3ddc013816102b2296400b8cc302c5009e013802d009200c408f808c82c703dc04c86c4829b05340068f0d1e3603942068597000a169c0b18f4100d2346c2364163854607fa0a6cce7001a053400281810322058c0ab80f7011a11f42418c0d0eed058e3b58161802e036a0a6c00502ae03940a6800d1ea603e20a6c00d1e1a0a1c300814d108904e62118138829b03940028f53029a05660ab864301ed05360728f0d000a16747a9840d050e166c0638159029a31ba0acc3f10782068a0a6c40d02ae0d6c01e41459a1203dc36285070a361eaa083c08d08fa30e207bc10701ee03ac6bf41079c2a03b46c840d99e3611aa04dc51b0a1227cc1628acc8133215c28487aa8123005c06f8b0480fb144c38f82c50e8101962a78c06809b1d5c23e8b58805700ac1d380d5169900d605286d31029007e3c5847d17ed007647f85630cc2123c5e94005801a00d41f18005003a00d4689801f006a0074689804d187e2cea026c01d029a0a0c00280351a26169c15e806503320a7467c807d18fa0bdc78d804c80cb352c00e404d8abe112423583f50206148a00ec03507c600d4002801d0b2e03fc062801f9e3611ac0a1401d806a001400e8b0f003e043c0cc8c890a8618fc2c78717062e099c0a2401f9e36007401a804d1962106c63d846b07ca3d4c00f404d806a007403e8305009a019203ec717030a065c3854065806a05643fa801d000a00640328215047501961ff83e50b4e0fc403280c501fe05e40b581e50121)) (q (ReplayFast.packedGroup 6 0x366302860f0c99035e22787a080d3023403480d705ae03d206bc069011a035a034c0d907c601a207ac8b3090222e2077c86f090211dc43640eb979202b43b440e385be1d4206dc47d116d03660468237058208ba06bc2c11899031e16b88c4818b33e400982dd05be1f7a05fc0bb0506169c0c28a4709de098418140ab8182107202bc0570f31028e34d8bb8810f0a0c62a8ac280db004c2d3827080d7217416e8be280af095c56c825700ad013602682df0f790136165804c80cf1ff423f880e80af0964431404d859a1ef2024ca6b1e1a06143b5404585be1eea01ac4550886202a018c4770db5005640d84830dc1004e78d80131a4e0052009c013006225240248005006a2ae423c8aa0806b004c0188949000a0124035806c806300140248901058a1c7c015c47d13b5004e0248013031600c40754013802a004c0a080490b4e00ac7838547010e3082015c049000a035a00acf1b005602ac67683d3002a012401a8d13024e031a015c0150b4e00d402b8045017e004c1418ced057a0604015853d009a20a4235804102860fac051404d809a0052015c0050092015c05f8013057a05d41e98ced0055011602b80150092001405f801307a633b415e8175008a19ec026c2bd0506019c158404592ce011461e8ad914d222a46138c3702560bc43094045808a218c5638add159e284c56a86d1040612ac6ac404592ce013402280c501b230d4616812b05e21c8a06cc6d10cde19e45528207093a3ba445540c592ce01340228a6705e2228c67482031859011652f8855008a14142fb8cce817f015c00a81f1002a33ac02b8049000a02ac67682bd02ea00aa026ca57183a227405f8c228057013430a802b08f22fb4525888f17e602fe12d81a88157012402b800500da1854035c479058a276a026ca39174a01345504057802a252401ac06b00ae33e400983d30092005407b81930322223429e803480d7015c67c8013002a0f4c1f580aa80cf07b434c40578092024407b801500ae33e402489670abe0014009828307ea240415881ed1d3a0bfc04940578326038a026c887173a2ebc5d5825b0a0a0882022ca5f14ae1b4453440159e360052020c1ef0561005667c8013002a344c06d403186aa308200ac01500d6106a00acf1b01de00540b68cf90026005414180490b4e33b4022846c802b3c6c02489b3000a012467c80f7032603d400983d3030202fc691858d02ea348414185a7009a11b4020800d099612d43a280c50746015c00a85c90c4a04cc2b88067006103163a280c5088200b404184ee8083010406c86710d2a259c1fa83a30eaa333c265404d80821d14197804c80cf03e4178806707d103e661d8ad505e22992020c0f9008103d667c80f481ef33e407b40f98f2230a207bc2bd002503d6791801281df01244d940d78746013424480d681d70124072c04d091211ec3b840db8092308206cc4d90aa612f461640d7858a1c7a065cacf058a27d2063cc7f173903165a6847b177d0296377847d111d020600d80a5013e10a2024c08119da0122055cf23017e344c4b983351a363e6415e40a38c5a0ee2050c1b7056100d603c8034808b264448780030089026639b813a810302340c881810102012404c8d13086229d4791899702be026e22b874481330014040808b85ba0892040c04905062b6c002809900920204689800b011a05d416e82f50e7a16a404540998092170c0408d1300160a0c00285a7011a05d40c0819114ea167c25d809b1246026204dc2dd0e79026626a81c50d5a01fc2de408d857a0122040c04905062b6c040408b8b7a3444353867109c22212040c04905063c340ba80050016020416e843e810302042d586810aba11e434840818b7a3444353867109c22fa423c8ba080ff0b742384065897a13d2027c0050649012600280688083308c5b58c1d185217345f2403d88ae2c42016c40d005900d61f783bd03c22502018c1f9006236d41ba8e9e80630e041b38db6805b1a6c1c9402788620bac0ce402182a212e200ac3cd07821d62009c5a7002600546458ce6802b005401385a7002600d4010829f0b2e000c3da8f1b01fe0c6406284670791008600280150042064c0c5858d006a012478d80690f8a00c40628b77029600b201ac0150b4e004c01a829f00060e6c3da4035800a009c22e801500d215546104031868629fc23384370101008600a80131e1a165c1aa8f1b000a169c034829f1841004e010801500261ed2016ca171415004e78d80130abe005400280690f8a024c043819309323082009c01300430a146578ce68027001478d801500d21f140098f0d195e03fc06280311e6601242338f770081004e00a87b5051200c406f8f1b0042004c18f8467001a03d2009c02101ca3c6c01886c103de004a010c35b002a03141438f1b006200142968069042a0f141e587c501d6008440b8475086e119c13a8f8f0079008629680151e360f14143829b001a031400281ff04ea022c0274013800a005403487c510f60a2406f801314fe165c2d3811902622e04010802c806300540188f0d01fe06040c880bb0f6a0d7401a4031802a1ed42ce8289102a0d74369402b975e11e45fb4027802a009c1428caf0521009e00a87b50056009c65786cf1405009e002801500563c6c5da8a7f004e01a43e280130032084c0468319062e) (ReplayFast.packedGroup 6 0x34c15b81bb11cd018633885b90a6e002c0bd806109c2167456d88dc81030b7423d876480c319c464c874f0c91016e09782dd08ee1d9201dc435194500d603087d2805f16f4353867117b2192400040278b522ab2010c91908fa1be2006c021000a009c01082bd030a05d4791803b0506169c00580c5001a00940178323097613540e286ad01161812017c5b908ce10dc08b40278042169c005800d004a3bb401080051a26004c05d40218042009c1f1814d004200bc005803501f60c2201ac5a50b92016c0124027804202c4134802701ae111c0b88255001633e40af87b0804f02040108447016209a40b880cf004e171c62885a5001633e43d886c70bf610c401a8671128610441fc8609115a030c1948634804f00840588269184a1ec4223817104aa002c2dc8c51097e15342108963004e041c34a4081816203ec040815081f7151411880fa810316940108447016209a40b880cf0016133c67c87b10b5204941fc813101f6016c01284b718a21b1c502854d08621af42e78411012a1afc24680808263095400581a5082210c40af41258042111c058826902e20954005803502bd033e0108447001602c412a826902e201c42d580cf01ae16f435685e712c615242a78f1d0f61033e01080b104d201c425e844702e2095400585b91ace1ec42a789630d2a1a5c33886a909a60364194802681630c24010408d831a05fc046816b11c5023614081250c7501fe20080b080e30b7c290402f860a008600585b90a6e01c401780210376196c0678665031a316c20a8d510662238469d8d3d1dda056a010c02f00e216e429b800b11ba196c01088e100fe316c2258331026101fe2d584190b720ab44c8856d0652153c0a285890c8e19bc1b581b1117d00be03885b90a6e04bc03f81bb019e06340fd802f08fe316c09e8bc10119033e0dd8d1917ba290c63488e2811b01fc2dc8537027a169432d812f001606ec228814111c20f7426788d107e20cbc6aa8edd1d9612dc0a38d51019e05f203fc5b90cb6237409784511e4e1a9c338881d11a2151435685e70b5614dc005815500ee01fc470826b02d22c9203fc3dd0da21bac2b740718b7214dc00584cf00fe06ec32d845700e2316c23383311d9a35440c6882704a6132427f40718016196c22b85b90a6e01fc0dd813d015a05d4038808d11a101c62dc853700e201fc0dd813d015a05d432d84570946197c2d4856c815b35440fd8a8117b902360bc856d0b52059a03fc07111ba12f432d845700fe16e429b800b0a7e09ac34c857911a2156c1978c430ad901fe32d845711ba01fc4708a290d4e1ab433881db0bce088c09b8c5080e316e429b800b025e02b403881bb02822384234865b011a35741ee8edd1dda0fc20a0c5b90a6e09ac0a081f70ada31440ba833280e3002c0ae85b9025e2374056860f0d4e19c425e865b0c0e234423486ad0bce14dc04a83611daa0d3c0c088e104d60524038814b02fe2c920a4c157029239620c0c4bd07ba1b44269856f02ea0ca412a81ff1eee04220bec5a511c6354c27741798b4a2bc2004c53f057a06144c88f290012000a099c1eb0b9102ee09384890265028e1418f0d030a028c791407b817601ea0b8c2df05ae1eb2010c26b0a7e004c00588dd097a16ac0bc83ef122215240b8823f164a00847a8843103ea16f40d58cca82e3004c46e85ab097a16e4339800b02ea05c462d844b0662135c2de4179802616e4135853f11a205e411c823f1ea207d42428f651e52316a0bcc01311ba16ac2dc86730a7e05d40b88c5b0896197a0b8c18d02fe004c07b84591e523024001415b802616e4339800b11a20f6419782ad02b505760ae812e82d7290c62a416982ea059e6888c5082c7290c6344161890223420afc42118a1057623f8c5a82b715b41278c5082b319643c041558eee0b4437e415185ae10920a6c2d7094104be16e812e81430a3405040c783721b3202fc00500be031a0a5c0951121031e0638c6301c5031e67c80c70cda133c62886c708ae06d20a2c6050d5a179c0ed86a70ce216a425e84e10b122cac50a854f09ea13cc0ad8f890499050e67d8cd6827f1bc424388b4827711f43ea404f809e0b3416b813a81a3073c06840978c0a1ab42f386a70d0e16a4688854d084235642b481d9012d04ee06d86f082731524245403188e6120c01841358412177a099c2dd05be1f42098cc2f0c1d04be16b88d8825b115c339412785ba2e0a08fc48910c9046625e822d049228ac27041138026242a088c2d71279041e33883b081bb06ec122875301b9040e55288a4812b0fec0af406d80da0992046c5a10c8901a60468095020601a423a861a80d301a40818095011a16e429b8105969e09d441f4103812a02342dc88d111ba16ac5da865b11c2115c50e854b18a103fe1a884c117d613cc18a846f00c503be22b865a815b10ec1688caa806b32ac16a8034813716640568100812b03bc218809b0b72025403489c514e6009c2088341017a03f41cc85c7027d03f61a0833909bd026e04d80ef99f20c2407782690a8603f408e40ef81f603fc1848069011a017c1488103183e0364353868716b61b2c26d8a270aa213042ee80ee82072ed413940ff87c603ea07ecf350a86168c5bf896e81f7023407cc2d7045d03de2f0866507f2116463880c881eb0a2c27281690131))) (q (q (ReplayFast.packedGroup 6 0x2cc0ba8a97182218ac0ee8a5a814701f478d8001180611a433d807b16c901f678d807d08ee204c16b87a2812b0b743b2407d99f201b41ee8f1b183e11dc03e893708a224c42b080ba80fb3c6c16b847717f611dc60f807d17da0f74287854f0ad21a54314848108ee19ec3ba8b59082e0cec04d8541016604340d6817504fe292a03ec47707ba04ac00e801517d901ee04a892b044e04a2036c00118963c6c16b80658002241a02ac2d7185101261018e86802b153c0d940099a06249a003c0070eba11fc686400792660b3c55e40018012005403e82831e36001c00084cf0092344c15e8f23018201540c282b103de308403d80bf07de054a024c07d050605cc03e8065057a0a0c0048f23056207bc78d8001002a169c00384cf009208140a980e5066a0e6c2e5406580fa0a0c00384cf0152098a004c07d0506001c00482bd1e46030403281851615019603e8283000e133c20e4009800e01f40368283099e002405182628013001c03e801500da001478d8cf90002133c0548009057a14a40ba8064815300540368665000e01f414184cf083a0af2036c0b100fa0a0c0544065818a259c03280c9035e01b456e40658fba20bc0328824802b02ac00a40c985b22b5200acf1b00fa001c00080151a2606fc16c8a82802b3c6c0038001002a0b6441540c595b20b64416406d80da2b3a058cf2300f902ae002807c8127121c48a4027804e245203ec09300fa000478d80070a6e02861f1870508fa24ba03ec2d3000e3c6c29b800100fa0f8c370847d1025024e78d800100fa023423b808f85a624ba046c2d3127501f678d80070002023a039c0a91e45018616c806080db14742d8854f02321a5c2b581d901a1019603e84e080ab0a0c15e80ab1e45010e489831e804f121c382400d894a00741f88021033a11a476d40078086001c78d800118ca0f8c0484007808600342f88001003e0c14003401f802601ca003c3e301ca001c1378026800f037426783e319f2157c049801318a60fd402a812b003e259c17e81c9054a0454729830904aa08442b58e8d0d2e0b84003824914be288427b8a3e80ab22ac61d878f12b20314536400d99f23c6c021800101921dec050800d04d208ec592808d060d00366318c530ef6003405083f90756169400984cf04be01542af896707ea358c03687e717ba39840d581b70b061a142d880b300ca02c433e84770d0e30445298a5b112d015626781bb07f20eac2d2801300aa040c25b80fb0185040e2c98655078e059207dc3f90756169425b80fb15a60e2c4c3835d02dd03ee1fc83ab0502058c34240a188d2028406140c980022d92058c92f17da292c44784bd0bc501ce1f180f680873c6c00080130086019e096809e808703ec0098001099e169402185e113221a8c654806700e602c409385c5051606b411a84cd02ee1462058c013055a15b400081170aa22644194867301ee14246568b0709a22344101838d07de159c077407383761562033c0010026010c07d8ca90d460ab42b68991065219942f084591446019c08b80b10446180c337846f0205019e00080131446153425f83f90b4a019c33980c90a36342c30188d1071a030c00184b68087010c00080130b4a32a423e847b10ca05dc46840438002004c09280fb00e6128c17486a3022e170c09385a5144632a423d88d11dda19cc02180ee80e70004009812501f615b403981170d4615440988ca9092a11ec64088d10d720fbc29e86730a12122a098c0010026045c2b68125144632a424a8243069e19ca039c0130002133c0dd80a1026232a423e847b10ca23441f786990a7a04f40568073034d04c600080130d4612fc0dd81250ada16cc511854d195212541fb85cf0d721a7413d82b0825b11e46544127919a284a092c921059e2aaa08bcacf059e2532058ca230162141435d40c3812a224419e80c30211041e46d8ac081f700040098a4d00020b3c5608477157103be41c82cf10c5027e30f8aa080cf0a3c04f8066818b05ec09a407d8cde19c4552869500f902c64ab85051299025e2f78cce80fb153c2038708804f14f41f584ad1281008603e8c150a1a2cca006cc1908ee2fea000c027000a00040a6802707c602c2000c0b1004e00041f180f705ae110c01040018002009c05883e305ae0b7c36a847d0189000601380b105ae00341f180010dc611f441a4001804e02c467c82d707c603dc077800b0f021a9c34382fd045e000404b82ef04de0fbc29e81390af5025e699809681df0b5c6a140b1804e001405840d785ae050a058ccf90161034e16b86fc816302c416b8455197d02c605882d7018a11dc067c2df0f49031616f87a2817724a429a892c816302c416b800b004e318c06280bb12710316005802708ee24b405dc6c7000102c616b8c7881170b5c626406783760ad2018c03105aa1bf2030c06708ee11e43ff402785ba009c00982df00c204ec0934061804e004c68982dd05be0be43e9405b8b72219424380f718b5009e013802f98b60b74030402781de16e402d8027055a15b42d489910652003416e8397001600ba013c2dd004e316c030c4790ec9009e2dc812d001a0b741cb800b004e18dc16b88d5118e0e54353868718a212fc1018d28804f0b74006839700160564353806111aa16e4352865d154a009c2b685370eca0cac1fb8b39083e) (ReplayFast.packedGroup 6 0x263478d8537088e003401c803108d611241ea801b05260fc4008810b00ba3b72008c02f004202c41ee83d7008e0212006c06d1e3600340038009167618dc2198461002201640418022801b01b400f8f1b001233e45da8007005e0674234801d094a01441f8800d1db605c41ee80b080a3061c061403d88d6112400485430b46001c79a8f0f007a020c0cd82ed0036104c1ae8d19055e10aa024c96702e201c42a787b0804f290c00d83231eaa009a01ec5430c9d00e64c68543033604740e080390d92188201bc98d0036066c16340118a8600440cd80748063150c4c68ba3006205ac00d40318a86066c1a0811c803f001c78d801e805f02ac045401f80621dea00ec68d003900563d3807c800f001c5da8066800f007c004800708ba00dc0c18015005e063c23a806911c223740288cdb18b619cc628820106a500560048007006e060c00f845d147a002400380370306007c22e803d11a200bc23a807b0b46150c783856d0b620054339403d803e001c22e8009005e11d401b818300f6168c2a18f070ada153c0c78b2519b619cc35182550402143c2b58a49196d00de003801f00c6016c01b8063003e001c22e88d108ba047a01bc02f00c6007c003845d00a22194243809e805f007c003845d00c6000440140078012001c0058037031e11d4034802f00ee229c01e402f800e002401b802f08ea002c01ec12f11c2196c46e8c5108a20fcc7934037800e000456f80010b7233e402a85a9001631442a685b9006e34c401e83dd0139001e00480070092019478d8161020d0196004801f000e063c78d807f08d60f541634049831e311c2a18a5d036e32e410a402f8a86063c52e81b7188e074410a40078002018c401801f02da0004003401f8012007c29f826b005e063c458402f805e00043f8801f088e0022017c01f176a00bc00f8f1b00120004401826b1e3600047ca80e6805f00bc00f80091a3a131c464853f04d6063c11f8039098a006c0fb85571ec6029c5f8402f9e36019200fc00900ce168c0c784750a863c6c01780691e0e007c2b6867300f628f446881250256153c1ec850f0d6a1254654402f80ce3c6c004854308ea063c2d1801f0ce601ec51e850f005e01247838b250ada09542a78081086e119c2af8ed7069e057c0924081867603aa017c0671e36002400f8081005e0242040c009031e01fe19d8a1a80f7237408b401f8a86007a033c00100c63c6c4014063860a002201bc93305ae300a00fc5a3031e311c52e8f650b910026004801f0b7200dc04088d0806f002400f802f0012000400f87f1006e0cec04d8312806f007c00485b910ca11f404a401f80f60f8c00480f900f60f8c00f8009029a150419d80370775007e004807b07c6000416b86ff08fa249a004c01f00123c6c29b401f80f60f8c00f4003921e000a013c28f00fd007e0048f1b003e1a2c1698026803f01ec00f8063113e0fbc19d8c8f006f3d0401b406380121a0a023c2d31205007e0048047000201f403d80010be20f8c00f86df05a61f32023c001106d007e40082d31219002600f8009008e018c051810480c7011c03d82ad00122ed403d80091e36007c0238a23022e19cc2b685b100c6234400ac3d9002a12340338485013d019e22c83f91e5a109a031c06700a3116464e4047803e3c6c023806680930f1c1e085310769011e0048bb50012307c023807b001217c400f80510b69011e03d85f1003e0494339856d144603bc08b86af0a9e143c0238ccf012e1a5c1788249024e13dc14581ab0131011e00f807b0be2045c0048673144615b409286af0092011c547847b1951011e08d850f0be21014253839f0676026c2078195169202f4023831115aa0f7c047867d092a1a1c03185fe8093219423e8ca88013007c0248001014a11e400440a59a1a2a62024c001003e01ec2f88700803f01ec024801f04ee0f8c22e80f718420f8c60f80f7019a117405b82ad0b4615044b3855f192e172200fc07b00920f8c22e80010efe007c05d404980f6012413780a907da0d2a024c07b07c602a478d80911e36039407a8cf9183e3c6c2a0833b089a31cc4b3855f042602943a587870f061cbc3b380490ddd029623e8bbf08fa259c2af8c7317e602945f68b0d0092292a054c07b07c601ec05480b28177121c5ce40b38002082a054c0010be2039a024c34f009102363638c508117023440d407d80fa208203dc0a900f6022c058c2df0f3d02a6054808b00f60b5c47640a999f201b45da808b00f602a40368c1f0116002c03d80b111ea23c42a784550a6a12a433f40b185ae022a054c2d711f1022e03d8f1b162e01ec78d8afc80f7022c054807b01570b5c067407b8152022c0978c630152022c03d82d7127102a60548bb50155028e0ca80a28157022c03d847705ae24b2054c08b00020b5c23b892680ab01544a340a3837634645218c6d008d023e2d98c8119de0f7a045c0011e3601ec12f8bb5120d01ee03d82df00f63c6c046807b08ee3c6c047407d85a6251203dcf1b00fa01ec40d82d70f4901ee67c80a301ae028c045807d014602a460f81110156153c069811b0b521014005807b0862036433f86a70d5a314434381db0bce03fa055c2d7126902a600089a0814701f478d80011806028c33d8c1f18a6302c52983f9112e1dec5b283ab0a820cec20b8445021a)) (q (ReplayFast.packedGroup 5 0x5c00080150032004c00182d701b5000e00c8013002a003478d80170002230c05a8003019a000421c89cd003a266c233834f000e382a001c00d1e36005c00c80130002005446180b5139a0074010899b00060d3c0128e0d0a1e318c4ff40259e36007400a8001139a266c1a78441001a00640098003004220cc012840d1eee318c2e889ff0962143c36240259c7e03b47bb8dcc8033005478d80010032038c5cb87c28033001401040159e36008415f82cd0592005400287ae802b3c6c16682bf002623dc15f82cd1e36004c49080d5003a0034010800108820d3c00a8003003200946318d2b196603847204019801a0004009801d12420d3c00a8003106600647204025803a004c490834f1c1a00666318cb312ad005623380b7019a00547054017802e0afc16682c90e0a004c370401780021c7c16b82df0de2004c36b4007800214c400383c106c20f3c00c80e1038e2fe400b80ed01d20de46b94021801a002c2f880250026008416282c90069008601280130002008416c8524804b00940008027059e04fa013c0010a49009615f82c50de6121c469400d9e360f8c005c00d0015008e70e821f1c55008636b84870f71007e00f800502863c6c33d82c1000223ba00fc03b003e000415d88ee803f050c0098060803b007400080ca803b007400082bf13e90076002894c80370004026400d8026003200bc04b002e35f42768d8c802f0e1c1c08e36802b001c29883610782005c06f803e80231f0c15f87ae801b0004035400b80021f8a004c5e1075e04040848ce3096203c2003ca6106c1000e02183608003003400580090b26311400180130506002415e80410002001478d801104f2001a005c0010006004c14182bd03122c2a004c0030002003404382bc800f0094029800b00ad000600180130002001c78d80088023066415e400d80060a0c03940098fae208416c8ac6800f0014001c00d000e002400080110036117400a85370b46150c32780031f2a053c308861880070004003800d0036117400a80090a860044327819b0a6e111c58d898d0b4633e42618003019a009c1ff835d102a0d34066800108ba00542a185a30b920074019800b016d0076066845d0a6e000400a85430b4610c42e48033017202dc0468706803700040038f1b002a004400485431636168c09980038a86130c09185a30b9216ec0014011801200442a185a3000e2c6c78d853719f2111c2e480490abe0222008c00700023c6c00a400d801201b44c680071e3614dc223800d0a86168c58d801b0986048c00e83f1002201bc45680fd007900762dd829308d60f5401b401b800e01b400485431636) (ReplayFast.packedGroup 4 0x20afc1668f1b0016000c00280088007004c52680130142002a000c0030002001c0068f1b13c9003600082d7008a004c45c40078006007c2418477000e3c6c23b800113b5001e00085b905ae002c00b805f000e044c00d40078002043c45b40038006001c006845d0002127c4c78090801300040718ba70002038c0084003804200140038f1b0042005415f82c90f5e000c1828838800700540038f1b057e003400b8093042e00540038f1b057e248406a82c90f5e000c00680190b762514004869912ae003c00e88f7042e000428d80e11c56008c10d83571c4d003e7b681fd018e07fa004c00d00423c6c00a82bf000e248401380030b76251406a82c90f5e00041378957004a3d047b680790012003c19e88f701be146c02540278882233a012cf1b002a0afc003802105921ebc1378957000616ec4a2892101aa000400e80251132349472440259e36005415f800700420b243d7826f12ae251449080d5001a005c00088f70a3603840128e0701e604846c58e1303e600a405780ac804b00340168f77009612c4362401d802a001c78d82bf1242035400088f70a3603846f240199e36001c00a82bf001a22bc00b4015800e003478d8017000200aa003c00d0002013a001c00d1e36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28675 : (runProg 6 (evenMask 217) (s28675,get4 s28675 0) p28675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h69 h76 h94 h95 h100 h103 h109 h116 h117 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s28675 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5151,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5507,Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z5840,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩,⟨⟨(R Z298 u69 69),Z5271,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1248 57),(R Z5597 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6108,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3789,(R (R Z7658 u95 95) u116 116),Z3789,Z3789⟩⟩,⟨⟨Z606,(R Z5369 u117 117),Z606,Z606⟩,⟨(R u28 Z1612 28),(R Z5678 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6436,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,(R Z4948 u117 117)⟩,⟨⟨Z892,Z5438,Z892,Z892⟩,⟨Z1834,(R Z5761 u109 109),Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z6756,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5181,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5530 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2222,(R Z5857 u117 117),Z2222,Z2222⟩,⟨Z3534,Z7221,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z418 65),Z5304,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),Z5615,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2433,Z6192,Z2433,Z2433⟩,⟨Z3840,(R Z7771 u95 95),Z3840,Z3840⟩⟩,⟨⟨Z657,Z5388,Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5696 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,Z6512,Z2681,Z2681⟩,Z4965⟩,⟨⟨Z912,Z5455,Z912,Z912⟩,⟨Z1925,(R Z5779 u117 117),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z5078⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5212,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5559 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2251 12),Z5960,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3644,(R Z7276 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z483,Z5324,Z483,Z483⟩,⟨(R u28 Z1398 28),Z5636,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4201,Z7799,Z4201,Z4201⟩⟩,⟨⟨(R u7 Z722 7),(R Z5404 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5713 u117 117),Z1758,Z1758⟩,⟨(R u126 Z2815 126),Z6632,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4989⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5471,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5795 u109 109),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z6856,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,Z5099⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,Z5580,Z1203,Z1203⟩,⟨(R Z2289 u100 100),Z6028,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3722,(R Z7566 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5349,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1461,(R (R Z5655 u100 100) u109 109),Z1461,Z1461⟩,⟨(R Z2608 u116 116),Z6352,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4919,(R Z7849 u116 116),Z4919,Z4919⟩⟩,⟨⟨(R u65 Z840 65),Z5421,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5734 u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2878,Z6708,Z2878,Z2878⟩,Z5018⟩,⟨⟨(R u28 Z985 28),(R Z5490 u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2052 u39 39),(R Z5823 u109 109),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3322,Z6911,Z3322,Z3322⟩,(R Z5127 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5156,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,Z5511,Z1047,Z1047⟩,⟨Z2166,Z5844,Z2166,Z2166⟩,⟨Z3443,Z7087,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z337 7),Z5276,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),Z5602,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6124,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3805,(R Z7680 u116 116),Z3805,Z3805⟩⟩,⟨⟨Z621,(R Z5374 u109 109),Z621,Z621⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R Z5683 u100 100) u109 109) u117 117),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2669,Z6452,Z2669,Z2669⟩,Z4952⟩,⟨⟨Z899,Z5442,Z899,Z899⟩,⟨Z1838,(R Z5765 u109 109),Z1838,Z1838⟩,⟨(R u57 Z2947 57),Z6761,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z5053 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5188 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5537,Z1105,Z1105⟩,⟨(R Z2238 u123 123),Z5862,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3564,Z7244,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z427 65),Z5310,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1347 28),(R Z5621 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u46 Z2456 46),Z6216,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3860,(R Z7777 u95 95),Z3860,Z3860⟩⟩,⟨⟨Z683,(R Z5392 u109 109),Z683,Z683⟩,⟨Z1712,(R Z5700 u100 100),Z1712,Z1712⟩,⟨Z2685,Z6532,Z2685,Z2685⟩,Z4972⟩,⟨⟨Z916,Z5459,Z916,Z916⟩,⟨Z1937,(R Z5783 u117 117),Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z6814,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z5083⟩⟩,⟨⟨⟨Z141,(R Z5218 u117 117),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5563 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2255 12),Z5976,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3656,(R Z7288 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z487 u76 76),(R Z5332 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5642,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u121 Z2547 121),(R Z6288 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4453 u117 117),Z7808,(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩,⟨⟨(R u12 Z771 12),(R Z5408 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1762 u100 100),(R Z5717 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2825,Z6652,Z2825,Z2825⟩,(R (R Z4994 u100 100) u109 109)⟩,⟨⟨Z970,Z5476,Z970,Z970⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5806,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6861 u116 116),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R Z5107 u109 109)⟩⟩,⟨⟨⟨Z268,(R Z5248 u100 100),Z268,Z268⟩,⟨Z1219,Z5584,Z1219,Z1219⟩,⟨(R (R Z2293 u76 76) u100 100),Z6044,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3754,(R Z7599 u95 95),Z3754,Z3754⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5354 u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5661 u100 100),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2613,Z6376,Z2613,Z2613⟩,(R Z4929 u109 109)⟩,⟨⟨(R u65 Z849 65),Z5426,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R (R Z2899 u54 54) u64 64),Z6725,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z5029 u109 109)⟩,⟨⟨Z989,(R Z5495 u117 117),Z989,Z989⟩,⟨(R u103 Z2058 103),(R (R Z5828 u109 109) u117 117),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3351,Z6974,Z3351,Z3351⟩,(R Z5133 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5168 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5517 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2185 u110 110),(R Z5848 u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z341 7),(R Z5291 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5607,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2404,Z6148,Z2404,Z2404⟩,⟨Z3824,Z7708,Z3824,Z3824⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5378 u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1659,(R Z5687 u100 100),Z1659,Z1659⟩,⟨Z2673,Z6472,Z2673,Z2673⟩,Z4956⟩,⟨⟨Z904,(R Z5447 u100 100),Z904,Z904⟩,⟨Z1879,(R Z5770 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z6784 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z5060⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5195,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R Z5543 u109 109),Z1115,Z1115⟩,⟨Z2242,Z5866,Z2242,Z2242⟩,⟨Z3591,(R Z7264 u95 95),Z3591,Z3591⟩⟩,⟨⟨Z436,(R Z5315 u100 100),Z436,Z436⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z5626 u109 109),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z2498,Z6236,Z2498,Z2498⟩,⟨Z3868,(R Z7783 u95 95),Z3868,Z3868⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5396 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1726,(R (R Z5704 u100 100) u117 117),Z1726,Z1726⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6584 u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4978⟩,⟨⟨Z940,Z5463,Z940,Z940⟩,⟨Z1966,Z5787,Z1966,Z1966⟩,⟨(R u57 Z3029 57),(R Z6827 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z5087⟩⟩,⟨⟨⟨Z164,(R Z5227 u109 109),Z164,Z164⟩,⟨(R u7 Z1148 7),Z5569,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,(R Z5996 u95 95),Z2259,Z2259⟩,⟨Z3690,(R Z7393 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z492 u76 76),Z5341,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1407 28),Z5646,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2576,Z6304,Z2576,Z2576⟩,⟨(R (R Z4633 u109 109) u117 117),Z7823,(R (R Z4633 u109 109) u117 117),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5412 u117 117),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R Z1787 u39 39),(R Z5726 u109 109),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2836,Z6672,Z2836,Z2836⟩,Z5006⟩,⟨⟨Z976,(R Z5481 u109 109),Z976,Z976⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5815,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6869,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z5116⟩⟩,⟨⟨⟨Z290,Z5262,Z290,Z290⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5589 u100 100),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R u46 Z2299 46),Z6060,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3776,(R Z7621 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5358 u100 100),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1557,(R Z5666 u100 100),Z1557,Z1557⟩,⟨Z2632,Z6400,Z2632,Z2632⟩,Z4937⟩,⟨⟨(R u65 Z856 65),Z5430,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z5748 u117 117),Z1826,Z1826⟩,⟨Z2907,(R Z6739 u95 95),Z2907,Z2907⟩,(R Z5034 u109 109)⟩,⟨⟨Z1002,(R Z5499 u117 117),Z1002,Z1002⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5832 u109 109) u117 117),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3373,Z7011,Z3373,Z3373⟩,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5175,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R Z5522 u100 100),Z1077,Z1077⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,⟨Z3521,Z7199,Z3521,Z3521⟩⟩,⟨⟨Z387,Z5297,Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),Z5611,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2425 u39 39),Z6172,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3829,(R Z7725 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5382 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5692 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z6488 u116 116),Z2677,Z2677⟩,Z4960⟩,⟨⟨Z908,(R Z5451 u100 100),Z908,Z908⟩,⟨(R Z1897 u39 39),(R Z5775 u117 117),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2961 121),Z6789,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5071⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5206,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),Z5549,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u12 Z2246 12),(R Z5870 u117 117),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3611,Z7268,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z456 12),Z5320,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5630 u109 109),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6252,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3882,(R (R Z7792 u95 95) u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z713 7),Z5400,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z5708,Z1746,Z1746⟩,⟨(R Z2745 u61 61),Z6604,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4983 u109 109)⟩,⟨⟨Z947,Z5467,Z947,Z947⟩,⟨(R Z1974 u110 110),(R Z5791 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,(R Z6851 u95 95),Z3071,Z3071⟩,Z5092⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z5236,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1195,Z5576,Z1195,Z1195⟩,⟨Z2269,Z6012,Z2269,Z2269⟩,⟨Z3712,(R Z7484 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z535,Z5345,Z535,Z535⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5650,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6328,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z4908,Z7831,Z4908,Z4908⟩⟩,⟨⟨Z811,Z5417,Z811,Z811⟩,⟨(R u103 Z1802 103),(R Z5730 u109 109),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u103 Z2857 103),Z6692,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z5011⟩,⟨⟨(R u28 Z981 28),(R Z5485 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2042,(R (R Z5819 u109 109) u117 117),Z2042,Z2042⟩,⟨(R (R (R Z3260 u95 95) u123 123) u128 128),Z6877,(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,(R Z5123 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5267,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1234 u72 72),(R Z5593 u100 100),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6084,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3783,(R Z7628 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5362 u100 100),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1569,(R Z5671 u100 100),Z1569,Z1569⟩,⟨Z2655,Z6420,Z2655,Z2655⟩,Z4943⟩,⟨⟨Z879,Z5434,Z879,Z879⟩,⟨Z1830,Z5754,Z1830,Z1830⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6746 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z5039⟩,⟨⟨(R Z1019 u116 116),(R Z5503 u117 117),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u121 Z2112 121),(R Z5836 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7030,Z3382,Z3382⟩,Z5145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5153 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z5508,Z1032,Z1032⟩,⟨(R Z2131 u109 109),Z5841,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3390,Z7048,Z3390,Z3390⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5273 u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u121 Z1265 121),Z5598,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6112,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3800,(R Z7659 u95 95),Z3800,Z3800⟩⟩,⟨⟨Z609,Z5370,Z609,Z609⟩,⟨Z1614,(R Z5679 u100 100),Z1614,Z1614⟩,⟨(R Z2665 u123 123),Z6440,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4949⟩,⟨⟨Z894,(R Z5439 u117 117),Z894,Z894⟩,⟨Z1835,(R Z5762 u109 109),Z1835,Z1835⟩,⟨(R u57 Z2941 57),Z6757,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z5049⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5184,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5531 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2224,(R Z5858 u117 117),Z2224,Z2224⟩,⟨Z3545,Z7223,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z421 65),Z5305,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5616,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u103 Z2435 103),(R Z6200 u95 95),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3854,(R Z7772 u95 95),Z3854,Z3854⟩⟩,⟨⟨Z663,Z5389,Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5697 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,Z6516,Z2682,Z2682⟩,Z4966⟩,⟨⟨Z913,(R Z5456 u109 109),Z913,Z913⟩,⟨(R u46 Z1926 46),Z5780,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6806,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5214 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5560 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2252 12),Z5964,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3645,Z7278,Z3645,Z3645⟩⟩,⟨⟨Z484,Z5325,Z484,Z484⟩,⟨(R u28 Z1399 28),Z5638,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u121 Z2535 121),Z6276,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4317,(R Z7801 u116 116),Z4317,Z4317⟩⟩,⟨⟨(R u7 Z723 7),Z5405,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),Z5714,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2816 126),Z6636,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4990⟩,⟨⟨(R Z967 u67 67),Z5472,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5796,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6857,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z5100⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5245,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,(R Z5581 u117 117),Z1205,Z1205⟩,⟨(R (R Z2290 u76 76) u100 100),Z6032,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3742,(R Z7569 u95 95),Z3742,Z3742⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5350,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5656 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2610 u116 116),Z6356,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4921,(R Z7851 u116 116),Z4921,Z4921⟩⟩,⟨⟨(R u65 Z843 65),Z5422,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5735,Z1819,Z1819⟩,⟨Z2884,(R Z6712 u116 116),Z2884,Z2884⟩,Z5019⟩,⟨⟨Z986,Z5491,Z986,Z986⟩,⟨(R Z2053 u39 39),(R (R Z5824 u109 109) u117 117),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3326,Z6912,Z3326,Z3326⟩,(R Z5128 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5158,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z5513 u109 109),Z1049,Z1049⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨Z3447,Z7154,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z338 7),(R Z5285 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z5604 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2370 46),Z6128,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3806,(R Z7683 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z623,Z5375,Z623,Z623⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z5684 u100 100) u109 109),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2670,(R Z6460 u95 95),Z2670,Z2670⟩,Z4953⟩,⟨⟨Z901,(R Z5444 u100 100),Z901,Z901⟩,⟨Z1844,(R Z5766 u109 109),Z1844,Z1844⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6762 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z5054⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5189 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R Z5538 u117 117),Z1106,Z1106⟩,⟨(R Z2239 u123 123),(R Z5863 u117 117),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3568,(R Z7246 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),Z5312,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1349 28),Z5623,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2463,Z6224,Z2463,Z2463⟩,⟨Z3861,(R Z7778 u95 95),Z3861,Z3861⟩⟩,⟨⟨Z689,(R (R Z5393 u109 109) u117 117),Z689,Z689⟩,⟨Z1715,(R Z5701 u100 100),Z1715,Z1715⟩,⟨Z2686,(R Z6572 u95 95),Z2686,Z2686⟩,(R Z4975 u117 117)⟩,⟨⟨Z917,(R Z5460 u117 117),Z917,Z917⟩,⟨Z1957,(R Z5784 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z6816 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z5084 u117 117)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5219,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1143 7),(R Z5564 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,Z5980,Z2256,Z2256⟩,⟨Z3661,(R Z7292 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z488 u76 76),(R Z5336 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1403 28),(R Z5643 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u121 Z2548 121),Z6292,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4457,(R Z7810 u116 116),Z4457,Z4457⟩⟩,⟨⟨(R u12 Z776 12),Z5409,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1764 u100 100),Z5718,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2826,Z6656,Z2826,Z2826⟩,(R Z5000 u100 100)⟩,⟨⟨(R u28 Z972 28),(R Z5477 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5809,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z3211,Z6864,Z3211,Z3211⟩,(R Z5111 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z5255 u100 100),Z269,Z269⟩,⟨Z1221,Z5585,Z1221,Z1221⟩,⟨(R (R Z2294 u76 76) u100 100),Z6048,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3756,(R Z7601 u95 95),Z3756,Z3756⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5355 u100 100) u109 109),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5663 u100 100),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2619,Z6380,Z2619,Z2619⟩,(R Z4933 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5427 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨(R (R Z2900 u54 54) u64 64),Z6726,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z5030 u109 109)⟩,⟨⟨(R u28 Z990 28),Z5496,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u103 Z2059 103),(R Z5829 u109 109),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z3353,Z6987,Z3353,Z3353⟩,(R (R Z5134 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5170 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5519,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2186,(R Z5849 u117 117),Z2186,Z2186⟩,⟨Z3501,(R Z7186 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z342 7),Z5292,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5608,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2407,Z6152,Z2407,Z2407⟩,⟨Z3826,Z7714,Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5379,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5688 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6476,Z2674,Z2674⟩,Z4957⟩,⟨⟨Z905,(R Z5448 u100 100),Z905,Z905⟩,⟨Z1888,Z5771,Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6785,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z5061 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5197,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z5544,Z1118,Z1118⟩,⟨Z2243,Z5867,Z2243,Z2243⟩,⟨Z3594,Z7265,Z3594,Z3594⟩⟩,⟨⟨Z440,Z5316,Z440,Z440⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z5627 u109 109),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6240,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3875,(R (R Z7785 u95 95) u116 116),Z3875,Z3875⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5397,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1729,(R Z5705 u100 100),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6592 u95 95),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4980⟩,⟨⟨Z942,Z5464,Z942,Z942⟩,⟨Z1969,Z5788,Z1969,Z1969⟩,⟨(R u57 Z3030 57),(R Z6837 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z5089⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z5231 u117 117),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u7 Z1149 7),Z5570,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2260 12),Z6000,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3691,(R Z7397 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z493,Z5342,Z493,Z493⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5647 u117 117),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6308,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z4707,(R Z7825 u116 116),Z4707,Z4707⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5413 u117 117),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R Z1788 u39 39),(R Z5727 u109 109),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2849 u39 39),Z6680,(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R Z5008 u117 117)⟩,⟨⟨(R u28 Z978 28),(R Z5482 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 Z2024 103),Z5816,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6872 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z5117⟩⟩,⟨⟨⟨Z291,Z5263,Z291,Z291⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z5590 u100 100) u109 109),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u46 Z2304 46),(R Z6068 u95 95),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3778,Z7623,Z3778,Z3778⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5359 u100 100) u117 117),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1560,(R (R Z5668 u100 100) u117 117),Z1560,Z1560⟩,⟨Z2634,Z6404,Z2634,Z2634⟩,Z4939⟩,⟨⟨Z859,(R Z5431 u100 100),Z859,Z859⟩,⟨Z1827,Z5750,Z1827,Z1827⟩,⟨Z2908,Z6740,Z2908,Z2908⟩,(R Z5035 u109 109)⟩,⟨⟨Z1008,Z5500,Z1008,Z1008⟩,⟨(R u57 Z2086 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,(R Z7014 u116 116),Z3375,Z3375⟩,Z5141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5176,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1079,(R (R Z5524 u100 100) u109 109),Z1079,Z1079⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨Z3527,(R Z7200 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z392 1),(R Z5299 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5612,Z1322,Z1322⟩,⟨(R Z2426 u39 39),Z6180,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3830,Z7727,Z3830,Z3830⟩⟩,⟨⟨Z652,Z5383,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5693 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2678,Z6492,Z2678,Z2678⟩,(R Z4962 u117 117)⟩,⟨⟨Z909,(R Z5452 u100 100),Z909,Z909⟩,⟨(R u103 Z1898 103),Z5776,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u121 Z2962 121),Z6790,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5073⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5208,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),Z5550,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2248,(R Z5871 u117 117),Z2248,Z2248⟩,⟨Z3613,(R Z7270 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z472,Z5321,Z472,Z472⟩,⟨(R u28 Z1395 28),(R Z5631 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2507,(R Z6260 u95 95),Z2507,Z2507⟩,⟨Z3883,(R Z7793 u95 95),Z3883,Z3883⟩⟩,⟨⟨(R u7 Z716 7),Z5401,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5709 u109 109),Z1755,Z1755⟩,⟨(R u126 Z2809 126),(R Z6622 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4984⟩,⟨⟨Z952,Z5468,Z952,Z952⟩,⟨(R Z1975 u110 110),(R (R Z5792 u109 109) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u28 Z3091 28),(R Z6852 u95 95),(R u28 Z3091 28),(R u28 Z3091 28)⟩,Z5095⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z5237,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1197,(R Z5577 u117 117),Z1197,Z1197⟩,⟨Z2271,Z6016,Z2271,Z2271⟩,⟨Z3713,Z7493,Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5346,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1412 28),Z5651,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6332,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨(R Z4913 u109 109),Z7843,(R Z4913 u109 109),(R Z4913 u109 109)⟩⟩,⟨⟨(R u1 Z814 1),Z5418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1803 103),(R Z5731 u109 109),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u103 Z2859 103),(R Z6694 u116 116),(R u103 Z2859 103),(R u103 Z2859 103)⟩,(R Z5013 u109 109)⟩,⟨⟨Z982,(R Z5486 u109 109),Z982,Z982⟩,⟨Z2044,(R Z5820 u109 109),Z2044,Z2044⟩,⟨Z3318,(R Z6879 u116 116),Z3318,Z3318⟩,Z5124⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5268,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1235,(R (R Z5594 u100 100) u117 117),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6092,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3784,(R Z7632 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5363,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1574,(R (R Z5672 u100 100) u109 109),Z1574,Z1574⟩,⟨(R (R Z2660 u116 116) u123 123),Z6424,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,(R Z4944 u109 109)⟩,⟨⟨Z882,(R Z5435 u109 109),Z882,Z882⟩,⟨Z1831,(R Z5757 u117 117),Z1831,Z1831⟩,⟨(R Z2928 u128 128),Z6749,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z5040⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5504 u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u121 Z2117 121),(R Z5837 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,(R Z7036 u116 116),Z3384,Z3384⟩,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5154,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R Z5509 u100 100),Z1038,Z1038⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨Z3425,Z7049,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),Z5274,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R Z5600 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6116,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3801,(R Z7665 u116 116),Z3801,Z3801⟩⟩,⟨⟨Z615,Z5371,Z615,Z615⟩,⟨(R u28 Z1623 28),(R (R Z5680 u100 100) u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2667,(R Z6444 u116 116),Z2667,Z2667⟩,Z4950⟩,⟨⟨Z895,Z5440,Z895,Z895⟩,⟨Z1836,(R Z5763 u109 109),Z1836,Z1836⟩,⟨(R u57 Z2945 57),Z6759,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5185,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5534 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2230,(R Z5859 u117 117),Z2230,Z2230⟩,⟨Z3546,Z7226,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z422 65),(R Z5307 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5618,Z1341,Z1341⟩,⟨(R (R Z2450 u79 79) u109 109),Z6208,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3858,(R (R Z7774 u95 95) u116 116),Z3858,Z3858⟩⟩,⟨⟨Z679,(R Z5390 u109 109),Z679,Z679⟩,⟨(R u65 Z1704 65),(R (R Z5698 u100 100) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,Z6524,Z2683,Z2683⟩,Z4968⟩,⟨⟨Z914,Z5457,Z914,Z914⟩,⟨Z1928,Z5781,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6807,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z5081⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5215,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5561 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,Z5968,Z2253,Z2253⟩,⟨Z3649,Z7283,Z3649,Z3649⟩⟩,⟨⟨Z485,Z5326,Z485,Z485⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5639 u117 117),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u121 Z2541 121),Z6280,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4319,Z7803,Z4319,Z4319⟩⟩,⟨⟨(R u7 Z725 7),Z5406,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),Z5715,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2818 126),Z6644,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4991 u100 100)⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z5473 u109 109),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5799,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6858,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z5102⟩⟩,⟨⟨⟨Z247,Z5246,Z247,Z247⟩,⟨Z1206,(R Z5582 u117 117),Z1206,Z1206⟩,⟨(R Z2291 u76 76),Z6036,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3750,(R Z7576 u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u12 Z547 12),Z5351,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5657 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2611,Z6360,Z2611,Z2611⟩,⟨Z4922,(R Z7852 u116 116),Z4922,Z4922⟩⟩,⟨⟨(R u65 Z845 65),(R Z5423 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨Z2885,Z6714,Z2885,Z2885⟩,Z5020⟩,⟨⟨(R u28 Z987 28),Z5492,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2054 u39 39),(R Z5826 u109 109),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3328,(R Z6915 u116 116),Z3328,Z3328⟩,(R Z5131 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5163,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5515,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2177,Z5846,Z2177,Z2177⟩,⟨Z3449,(R Z7156 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5288 u109 109) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5605,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z6136 u95 95),Z2401,Z2401⟩,⟨Z3809,(R Z7687 u116 116),Z3809,Z3809⟩⟩,⟨⟨Z625,Z5376,Z625,Z625⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5685 u100 100) u109 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2671,Z6464,Z2671,Z2671⟩,(R Z4954 u100 100)⟩,⟨⟨Z902,(R Z5445 u100 100),Z902,Z902⟩,⟨Z1871,(R Z5767 u109 109),Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6763,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z5055⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5190,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5540,Z1108,Z1108⟩,⟨(R Z2240 u123 123),(R Z5864 u117 117),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3570,(R Z7259 u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z430 65),Z5313,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5624,Z1358,Z1358⟩,⟨Z2485,(R Z6228 u116 116),Z2485,Z2485⟩,⟨Z3862,(R (R Z7780 u95 95) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5394 u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1723,(R (R Z5702 u100 100) u117 117),Z1723,Z1723⟩,⟨Z2692,(R Z6576 u95 95),Z2692,Z2692⟩,Z4976⟩,⟨⟨Z926,Z5461,Z926,Z926⟩,⟨Z1962,(R Z5785 u117 117),Z1962,Z1962⟩,⟨(R u57 Z3021 57),Z6817,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z5085⟩⟩,⟨⟨⟨Z160,Z5221,Z160,Z160⟩,⟨(R u7 Z1145 7),(R Z5565 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2257 12),Z5984,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3663,Z7349,Z3663,Z3663⟩⟩,⟨⟨(R Z489 u76 76),Z5338,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5644,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R Z2556 u117 117),Z6296,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4595,(R Z7813 u116 116),Z4595,Z4595⟩⟩,⟨⟨(R u12 Z777 12),Z5410,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨Z2827,Z6664,Z2827,Z2827⟩,Z5002⟩,⟨⟨Z973,Z5479,Z973,Z973⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5810,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z3231,Z6865,Z3231,Z3231⟩,Z5112⟩⟩,⟨⟨⟨Z270,(R Z5260 u109 109),Z270,Z270⟩,⟨Z1223,Z5586,Z1223,Z1223⟩,⟨(R u46 Z2296 46),Z6052,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3763,(R Z7604 u95 95),Z3763,Z3763⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5356 u100 100),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5664 u100 100) u109 109),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2620,Z6384,Z2620,Z2620⟩,Z4934⟩,⟨⟨(R u65 Z853 65),Z5428,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z5745,Z1824,Z1824⟩,⟨(R (R Z2902 u54 54) u64 64),Z6731,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z997,Z5497,Z997,Z997⟩,⟨(R u103 Z2064 103),(R Z5830 u109 109),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z3359,(R Z7005 u95 95),Z3359,Z3359⟩,(R Z5135 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5171 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5520,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2187 u110 110),Z5850,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3505,(R Z7193 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z343 7),Z5295,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,(R Z5609 u109 109),Z1288,Z1288⟩,⟨Z2413,Z6160,Z2413,Z2413⟩,⟨Z3827,Z7719,Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5380,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5690 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2675,Z6480,Z2675,Z2675⟩,(R Z4958 u109 109)⟩,⟨⟨Z906,(R Z5449 u100 100),Z906,Z906⟩,⟨(R Z1893 u39 39),Z5772,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 Z2959 121),Z6786,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z5062⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5200 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,Z5545,Z1121,Z1121⟩,⟨Z2244,Z5868,Z2244,Z2244⟩,⟨Z3609,Z7266,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z452 12),Z5317,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z5628 u109 109) u117 117),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6244,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3880,(R Z7787 u95 95),Z3880,Z3880⟩⟩,⟨⟨(R u7 Z707 7),Z5398,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R Z5706 u100 100),Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6596 u95 95) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4981⟩,⟨⟨Z943,(R Z5465 u109 109),Z943,Z943⟩,⟨(R Z1971 u110 110),(R Z5789 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3031 57),(R Z6848 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z5090 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5233,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1182,Z5571,Z1182,Z1182⟩,⟨(R u12 Z2261 12),Z6004,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3696,(R Z7457 u95 95),Z3696,Z3696⟩⟩,⟨⟨(R u12 Z503 12),Z5343,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 Z1409 28),(R Z5648 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6316 u95 95),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z4905,(R Z7828 u116 116),Z4905,Z4905⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5414 u117 117),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R Z1790 u39 39),(R (R Z5728 u109 109) u117 117),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2850 u39 39),(R Z6684 u116 116),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z5009⟩,⟨⟨(R u28 Z979 28),(R Z5483 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2030,(R Z5817 u109 109),Z2030,Z2030⟩,⟨(R (R Z3258 u123 123) u128 128),Z6874,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩,(R Z5119 u109 109)⟩⟩,⟨⟨⟨Z292,Z5265,Z292,Z292⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5591 u100 100),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2310,Z6076,Z2310,Z2310⟩,⟨Z3780,(R Z7625 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5360 u100 100),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1566,(R Z5669 u100 100),Z1566,Z1566⟩,⟨Z2635,Z6408,Z2635,Z2635⟩,Z4941⟩,⟨⟨Z864,Z5432,Z864,Z864⟩,⟨Z1828,Z5752,Z1828,Z1828⟩,⟨Z2920,Z6743,Z2920,Z2920⟩,Z5036⟩,⟨⟨(R Z1017 u92 92),Z5501,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2089 57),(R (R Z5834 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7015,Z3378,Z3378⟩,Z5142⟩⟩⟩,⟨⟨⟨⟨Z35,Z5178,Z35,Z35⟩,⟨Z1082,(R (R Z5528 u100 100) u117 117),Z1082,Z1082⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨Z3528,(R Z7213 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z398 1),Z5301,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5613 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2427 u39 39),Z6184,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3835,(R Z7732 u116 116),Z3835,Z3835⟩⟩,⟨⟨Z653,Z5384,Z653,Z653⟩,⟨(R u65 Z1695 65),(R (R Z5694 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2679,(R Z6500 u95 95),Z2679,Z2679⟩,Z4963⟩,⟨⟨Z910,(R Z5453 u100 100),Z910,Z910⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5777,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),(R Z6791 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5075⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5209,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R Z5551 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2249 12),Z5872,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3620,Z7273,Z3620,Z3620⟩⟩,⟨⟨Z473,Z5322,Z473,Z473⟩,⟨(R u28 Z1396 28),Z5632,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u57 Z2509 57),Z6264,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3884,(R (R Z7796 u95 95) u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u7 Z719 7),Z5402,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨(R u126 Z2812 126),(R Z6624 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4985⟩,⟨⟨Z958,(R Z5469 u117 117),Z958,Z958⟩,⟨(R Z1976 u110 110),(R Z5793 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6854 u95 95) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z5096⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5239 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,Z5578,Z1198,Z1198⟩,⟨Z2274,Z6020,Z2274,Z2274⟩,⟨Z3716,(R Z7499 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5347,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5652,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2605,Z6340,Z2605,Z2605⟩,⟨Z4914,(R Z7844 u116 116),Z4914,Z4914⟩⟩,⟨⟨(R u1 Z817 1),(R Z5419 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5732,Z1805,Z1805⟩,⟨(R u103 Z2868 103),(R Z6696 u116 116),(R u103 Z2868 103),(R u103 Z2868 103)⟩,Z5014⟩,⟨⟨Z983,(R Z5487 u109 109),Z983,Z983⟩,⟨Z2047,(R Z5821 u109 109),Z2047,Z2047⟩,⟨Z3319,(R Z6883 u116 116),Z3319,Z3319⟩,Z5125⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5269 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R Z5595 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6100,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3786,(R Z7652 u95 95),Z3786,Z3786⟩⟩,⟨⟨Z599,(R Z5365 u109 109),Z599,Z599⟩,⟨Z1606,(R Z5673 u100 100),Z1606,Z1606⟩,⟨(R (R Z2661 u116 116) u123 123),Z6428,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4945⟩,⟨⟨Z885,Z5436,Z885,Z885⟩,⟨Z1832,Z5758,Z1832,Z1832⟩,⟨(R (R Z2929 u116 116) u128 128),Z6751,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z5041⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5505 u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z7038,Z3385,Z3385⟩,(R Z5149 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5155,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,Z5510,Z1044,Z1044⟩,⟨(R Z2160 u58 58),(R Z5843 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3441,(R Z7051 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z336 7),Z5275,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),Z5601,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6120,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3803,Z7672,Z3803,Z3803⟩⟩,⟨⟨Z620,Z5372,Z620,Z620⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z5682 u100 100) u109 109),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2668,Z6448,Z2668,Z2668⟩,Z4951⟩,⟨⟨Z897,Z5441,Z897,Z897⟩,⟨Z1837,(R (R Z5764 u109 109) u117 117),Z1837,Z1837⟩,⟨(R u57 Z2946 57),Z6760,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5187 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5535,Z1103,Z1103⟩,⟨(R Z2236 u123 123),Z5860,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3550,(R Z7236 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z424 65),(R Z5309 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1346 28),Z5620,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2454,Z6212,Z2454,Z2454⟩,⟨Z3859,(R Z7775 u95 95),Z3859,Z3859⟩⟩,⟨⟨Z680,(R Z5391 u109 109),Z680,Z680⟩,⟨Z1706,(R Z5699 u100 100),Z1706,Z1706⟩,⟨Z2684,(R Z6528 u116 116),Z2684,Z2684⟩,(R Z4971 u109 109)⟩,⟨⟨Z915,Z5458,Z915,Z915⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6812,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z5082⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z5972,Z2254,Z2254⟩,⟨Z3651,(R Z7285 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z486,Z5327,Z486,Z486⟩,⟨(R u28 Z1401 28),Z5641,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u121 Z2542 121),Z6284,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4393,(R Z7806 u116 116),Z4393,Z4393⟩⟩,⟨⟨Z758,Z5407,Z758,Z758⟩,⟨(R Z1761 u100 100),Z5716,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2821 u117 117),(R Z6648 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4992 u100 100)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5475,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5800,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u126 Z3197 126),Z6859,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z5103 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5247 u100 100),Z267,Z267⟩,⟨Z1207,(R Z5583 u117 117),Z1207,Z1207⟩,⟨(R (R Z2292 u76 76) u100 100),Z6040,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3752,(R Z7586 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u12 Z548 12),(R Z5353 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5660 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),(R Z6368 u95 95),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4926⟩,⟨⟨(R u65 Z847 65),Z5425,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z5737,Z1821,Z1821⟩,⟨Z2888,Z6723,Z2888,Z2888⟩,Z5027⟩,⟨⟨(R u28 Z988 28),Z5494,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2055 u39 39),(R Z5827 u109 109),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3335,Z6920,Z3335,Z3335⟩,(R Z5132 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5165 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5516,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2183 u110 110),(R Z5847 u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3488,(R Z7165 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z340 7),(R Z5290 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5606,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,Z6144,Z2402,Z2402⟩,⟨Z3823,(R Z7701 u95 95),Z3823,Z3823⟩⟩,⟨⟨Z631,Z5377,Z631,Z631⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5686 u100 100) u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2672,Z6468,Z2672,Z2672⟩,Z4955⟩,⟨⟨Z903,(R (R Z5446 u100 100) u109 109),Z903,Z903⟩,⟨Z1876,Z5768,Z1876,Z1876⟩,⟨(R u121 Z2952 121),(R Z6777 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z5056⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5192,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5541,Z1114,Z1114⟩,⟨(R Z2241 u123 123),(R Z5865 u117 117),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3589,(R Z7261 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z431 65),Z5314,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5625 u109 109),Z1381,Z1381⟩,⟨Z2487,Z6232,Z2487,Z2487⟩,⟨Z3866,(R Z7781 u95 95),Z3866,Z3866⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5395 u109 109),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1724,(R (R Z5703 u100 100) u117 117),Z1724,Z1724⟩,⟨Z2735,(R Z6580 u95 95),Z2735,Z2735⟩,Z4977⟩,⟨⟨Z938,Z5462,Z938,Z938⟩,⟨Z1963,Z5786,Z1963,Z1963⟩,⟨(R u57 Z3022 57),Z6825,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z5086⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5222,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1146 7),Z5566,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2258 12),Z5988,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3689,(R Z7390 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R Z490 u76 76),(R Z5340 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5645,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2560,Z6300,Z2560,Z2560⟩,⟨(R Z4631 u109 109),(R Z7817 u116 116),(R Z4631 u109 109),(R Z4631 u109 109)⟩⟩,⟨⟨Z800,Z5411,Z800,Z800⟩,⟨Z1773,(R Z5725 u109 109),Z1773,Z1773⟩,⟨Z2830,(R Z6668 u116 116),Z2830,Z2830⟩,Z5005⟩,⟨⟨(R u28 Z975 28),Z5480,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5814,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6867 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z5115 u100 100)⟩⟩,⟨⟨⟨Z271,Z5261,Z271,Z271⟩,⟨Z1226,(R Z5588 u100 100),Z1226,Z1226⟩,⟨(R u46 Z2297 46),Z6056,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3775,Z7608,Z3775,Z3775⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5357 u100 100),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1554,(R Z5665 u100 100),Z1554,Z1554⟩,⟨Z2623,Z6392,Z2623,Z2623⟩,Z4935⟩,⟨⟨(R u65 Z854 65),Z5429,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5746,Z1825,Z1825⟩,⟨(R (R Z2904 u54 54) u64 64),Z6733,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z5033 u109 109)⟩,⟨⟨Z999,Z5498,Z999,Z999⟩,⟨Z2070,(R Z5831 u109 109),Z2070,Z2070⟩,⟨Z3372,Z7010,Z3372,Z3372⟩,(R Z5136 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5174 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5521 u100 100),Z1076,Z1076⟩,⟨(R Z2188 u110 110),Z5851,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3519,Z7198,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z344 7),Z5296,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1302 28),Z5610,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2423 u39 39),Z6168,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3828,Z7723,Z3828,Z3828⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5381,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5691 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2676,Z6484,Z2676,Z2676⟩,Z4959⟩,⟨⟨Z907,(R (R Z5450 u100 100) u117 117),Z907,Z907⟩,⟨(R Z1895 u39 39),Z5773,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u121 Z2960 121),Z6788,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5070⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5204 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),Z5548,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2245,(R Z5869 u117 117),Z2245,Z2245⟩,⟨Z3610,Z7267,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z453 12),(R Z5319 u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z5629 u109 109),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6248,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3881,(R (R Z7789 u95 95) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z710 7),(R Z5399 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z5707 u100 100),Z1744,Z1744⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6600 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4982⟩,⟨⟨Z945,Z5466,Z945,Z945⟩,⟨(R Z1972 u110 110),(R Z5790 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3032 57),(R Z6849 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z5091⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5234,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1193,Z5575,Z1193,Z1193⟩,⟨(R u12 Z2262 12),Z6008,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3708,Z7463,Z3708,Z3708⟩⟩,⟨⟨Z519,(R Z5344 u109 109),Z519,Z519⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5649 u117 117),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2584 u58 58),Z6324,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z4906,Z7829,Z4906,Z4906⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5415,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1791 u39 39),(R Z5729 u109 109),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2856,Z6688,Z2856,Z2856⟩,Z5010⟩,⟨⟨Z980,(R (R Z5484 u109 109) u117 117),Z980,Z980⟩,⟨Z2041,(R Z5818 u109 109),Z2041,Z2041⟩,⟨(R (R (R Z3259 u95 95) u123 123) u128 128),(R Z6876 u116 116),(R (R (R Z3259 u95 95) u123 123) u128 128),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩,Z5121⟩⟩,⟨⟨⟨Z293,Z5266,Z293,Z293⟩,⟨(R (R Z1233 u72 72) u87 87),(R Z5592 u100 100),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6080,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3782,Z7626,Z3782,Z3782⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5361 u100 100),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1568,(R Z5670 u100 100),Z1568,Z1568⟩,⟨Z2638,(R Z6416 u95 95),Z2638,Z2638⟩,Z4942⟩,⟨⟨Z877,Z5433,Z877,Z877⟩,⟨Z1829,(R Z5753 u109 109),Z1829,Z1829⟩,⟨(R (R Z2925 u116 116) u128 128),Z6744,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R Z5038 u117 117)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5502,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5835 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,(R Z7029 u116 116),Z3380,Z3380⟩,(R Z5144 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5180,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R Z5529 u100 100),Z1088,Z1088⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨Z3530,Z7215,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z415 65),(R Z5303 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5614,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u103 Z2432 103),Z6188,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3837,(R Z7769 u95 95),Z3837,Z3837⟩⟩,⟨⟨Z654,(R Z5386 u117 117),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z5695 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6508,Z2680,Z2680⟩,Z4964⟩,⟨⟨Z911,Z5454,Z911,Z911⟩,⟨Z1924,Z5778,Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u123 123),Z6793,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,(R Z5076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),Z5557,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2250,Z5956,Z2250,Z2250⟩,⟨Z3642,Z7274,Z3642,Z3642⟩⟩,⟨⟨Z476,(R Z5323 u117 117),Z476,Z476⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5634 u117 117),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u57 Z2512 57),Z6268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3885,Z7798,Z3885,Z3885⟩⟩,⟨⟨(R u7 Z720 7),Z5403,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨(R u126 Z2813 126),Z6628,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4987 u117 117)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5470,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5794 u109 109),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R Z6855 u95 95),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128)⟩,(R Z5098 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5241,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,Z5579,Z1200,Z1200⟩,⟨Z2280,(R Z6024 u116 116),Z2280,Z2280⟩,⟨Z3719,(R Z7562 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5348 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5653 u100 100),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2607 u116 116),Z6348,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4915,(R Z7848 u116 116),Z4915,Z4915⟩⟩,⟨⟨(R u1 Z823 1),Z5420,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z1808 103),Z5733,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2873 u87 87) u117 117),(R Z6704 u116 116),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,Z5015⟩,⟨⟨(R u28 Z984 28),Z5488,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2048,(R Z5822 u109 109),Z2048,Z2048⟩,⟨Z3321,Z6909,Z3321,Z3321⟩,Z5126⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5270,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1242 57),(R Z5596 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6104,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3787,(R Z7656 u95 95),Z3787,Z3787⟩⟩,⟨⟨Z602,Z5366,Z602,Z602⟩,⟨(R u28 Z1611 28),(R Z5677 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6432,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4946⟩,⟨⟨Z891,Z5437,Z891,Z891⟩,⟨Z1833,Z5759,Z1833,Z1833⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6755 u95 95),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z5045⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5506,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R Z5839 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,(R Z7044 u95 95),Z3386,Z3386⟩,Z5150⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28675 ok28675)
