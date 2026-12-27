import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 118759605043220) (lf 155653)) (node (lf 12953313433) (lf 1080983766665396314) (lf 12953313433) (lf 12953313433)) (node (lf 5033730115) (lf 8264961099116549947444) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 9150666049822886068324) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3408241) (lf 1071957876719599642) (lf 352267)) (node (lf 127005875298467) (lf 7822239225953552613400) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 8855473082258443518004) (lf 13758980291) (lf 13758980291)) (node (lf 16040681643) (lf 134704671309866) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812111379) (lf 85770967367708) (lf 891817192172601406) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 8264952078723155656732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7584096337) (lf 1144026463994478650) (lf 7584096337) (lf 7584096337)) (node (lf 2007267) (lf 7231817306008113594376) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462613) (lf 1035927978913873974) (lf 8191291226307494019142) (lf 101715094462613)) (node (lf 12953526455) (lf 9372062967922403770396) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 9372026958916594040896) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 118756383457288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3293515) (lf 972891878654083092) (lf 1597575)) (node (lf 1008911880251736208) (lf 1080989264223535204) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 6778626117) (lf 1144013269854797876) (lf 6778626117) (lf 6778626117)) (node (lf 1603336999258325028) (lf 1103492968507588616) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 3539321) (lf 118758262505508) (lf 95118293049477)) (node (lf 101166882275464) (lf 8412580072309605793816) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920055308) (lf 864791189785149494) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906480301) (lf 134703328591940) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 864785695783780396) (lf 108864000032838) (lf 46732801155093)) (node (lf 12953460881) (lf 85767678803996) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 1026943867054456890) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 7453232278088559411208) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822186296669536392) (lf 119856096297018) (lf 1071978764487688286) (lf 7969822186296669536392)) (node (lf 9150449853405433594008) (lf 819749695953223724) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101304989) (lf 9150666036628746534988) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 666609717644263436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 882806692101259286) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 6641530511643681980440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 8486421107193269551156) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798918) (lf 1103478675661520916) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302673) (lf 810731504870522904) (lf 7674728331454972461094) (lf 1302673)) (node (lf 97318390292621) (lf 1008889885857857560) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 8486484158687564480566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 828739306377019400) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525670533) (lf 98965375107124) (lf 7674728344649111994430) (lf 117108525670533)) (node (lf 3557072917) (lf 7822338307344378200092) (lf 3557072917) (lf 3557072917)) (node (lf 121510599237781) (lf 918839882871832640) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 909828288926007304) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1035933476472012864) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 864785692227010604) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 1144034160575987798) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 909828289194442764) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3391845) (lf 972888580253368342) (lf 319495)) (node (lf 15369412773) (lf 9371720692151699734552) (lf 15369412773) (lf 15369412773)) (node (lf 7047012361) (lf 1080962874132316212) (lf 7047012361) (lf 7047012361)) (node (lf 9076870067985174806694) (lf 1103489671851704356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 1035911486507892760) (lf 891813893100847152) (lf 5435957261)) (node (lf 4228243499) (lf 7084324429206577840156) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 954868679756480570) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107217) (lf 6124994647185017716744) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517546408279781031942) (lf 1026919680415924276) (lf 8191246189211708604484) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1026906483659030556) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 1080969471202082880) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884563640414) (lf 972885280778911752) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228112407) (lf 119855827861590) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 1080958476085805100) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 7674701299961603538964) (lf 286731)) (node (lf 12953297049) (lf 1026943869671735392) (lf 12953297049) (lf 12953297049)) (node (lf 14161584323) (lf 9150404814656219037748) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 9372063008604333998182) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 3506545) (lf 882790196339834906) (lf 1400971)) (node (lf 11208532105) (lf 918817891968040984) (lf 11208532105) (lf 11208532105)) (node (lf 14698504387) (lf 9372026952319524274228) (lf 14698504387) (lf 14698504387)) (node (lf 130857723052202) (lf 1103496269726875696) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013707411) (lf 1008892084880637963) (lf 104465953521726) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 9150395794262824747036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353743) (lf 1080980466318344250) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 972862191034384392) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 1116992772475125814) (lf 1071975471858434118) (lf 14563877015)) (node (lf 16711622839) (lf 7527082324569524437036) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 9150539935839179931724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 6051198665889813790732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3457357) (lf 118757188763668) (lf 1335443)) (node (lf 2617548835) (lf 1080990363735162982) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 8043645206227906461748) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260036) (lf 1103512759717183496) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 882806693175001126) (lf 7526974222789667537028)) (node (lf 10994466657705893576714) (lf 7822338305145354944536) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 8855301946572114755638) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143398363182) (lf 1103512763877933126) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 83418980840616371454885892) (lf 981879286095626284) (lf 111063023288394) (lf 83418980840616371454885892)) (node (lf 8855301943827497320592) (lf 1035913683047759900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 1144037459110920250) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 747672311913824264) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 126450682773515) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532539) (lf 864785690750566444) (lf 532539) (lf 532539)) (node (lf 8265136760400524181660) (lf 9371954912317672259668) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227925) (lf 828747003226963980) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 118759605059606) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 702645110525100056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 954862082821095476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 134700107366420) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 83566776221707) (lf 972886382303821862) (lf 1433739)) (node (lf 130303739076749) (lf 8486484142194890063896) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 9371954895824997842998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 972854494452875272) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822122132367603810436) (lf 954862086109429812) (lf 972886383914434622) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 9150503880653881835548) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 9150503900445091135552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924200) (lf 101164197412872) (lf 25233924200) (lf 25233924200))) (node (node (lf 10537361549) (lf 1116998270033264704) (lf 10537361549) (lf 10537361549)) (node (lf 69823216705583) (lf 8486367059599694495788) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 1144037459110920278) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326235) (lf 101164465848332) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1368199) (lf 3359079) (lf 118757322981398) (lf 1368199)) (node (lf 125906229436549) (lf 7527082313574408159256) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047094281) (lf 8412697181293080428596) (lf 7047094281) (lf 7047094281)) (node (lf 66528037642343) (lf 134701181108260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 1143997877296545816) (lf 7305766433879904206896) (lf 9731940489)) (node (lf 7449600047) (lf 8264916049926136627228) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1026926274868150330) (lf 13893198023) (lf 13893198023)) (node (lf 132507124990160) (lf 7231799291609604079624) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6715326495144419672198) (lf 1080962874132037643) (lf 909834883848290372) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 8412724189696705167388) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007636) (lf 8412724209487914467392) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204310388927) (lf 7674737322161552801800) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302679) (lf 125353386082390) (lf 1302679) (lf 1302679)) (node (lf 9371810785588483047582) (lf 9150611975841031946284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 193520556818512) (lf 8486529217773582450784) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 15101075613) (lf 1080987065200279648) (lf 15101075613) (lf 15101075613)) (node (lf 15235342531) (lf 954862082686664756) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103472077786349576) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217707533) (lf 3506547) (lf 792723701350400036) (lf 42334217707533)) (node (lf 12416589989) (lf 1008889885857628184) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 954863182198292534) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 134703463465030) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 1035913685262712860) (lf 118760410644548) (lf 14161207443)) (node (lf 16174686383) (lf 7822239228152575868956) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898670284) (lf 125351037157434) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1728691) (lf 7453223270889304653832) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 112159246352442) (lf 936859780147445834) (lf 12416393365)) (node (lf 136902151184565) (lf 8264952087519248678956) (lf 136902151184565) (lf 136902151184565)) (node (lf 990912328639266970) (lf 8265123241897275113548) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 828743704692031500) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3424597) (lf 8191048005539336503318) (lf 1089541)) (node (lf 11476967587) (lf 1144040758250029158) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 8855301945472603127860) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 1103475376589717516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 139275) (lf 3473791) (lf 118759605190694) (lf 139275)) (node (lf 783720904639398026) (lf 8855355973274968883224) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 9150503894947532996662) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114734831) (lf 134705074339934) (lf 17114734831) (lf 17114734831))) (node (node (lf 117108525670547) (lf 1035922479140667403) (lf 1071971072872398928) (lf 117108525670547)) (node (lf 3959873587) (lf 7527136358968959959068) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647172) (lf 1144039658134208570) (lf 186922681647172) (lf 186922681647172)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 136348502523962) (lf 120407194837147) (lf 120407194837147)) (node (lf 532533) (lf 1008900880973905964) (lf 532533) (lf 532533)) (node (lf 69825498701915) (lf 9371972926716181774420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 7453232280287582666764) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 7674701301061115166742) (lf 11074117765)) (node (lf 12148056227) (lf 9150287705672744402968) (lf 12148056227) (lf 12148056227)) (node (lf 126457193447558) (lf 8486457135990288580660) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805726941351) (lf 134704671146006) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 954846692946640920) (lf 999890383721447462) (lf 1695879)) (node (lf 1062944631225090188) (lf 9371954879332323426328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 9371972910223507357750) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7010429355525432049672) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309060) (lf 98961818288139) (lf 8191291221909447508030) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 8265096193911231774748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470487) (lf 8265096213702441074752) (lf 52232641470487) (lf 52232641470487)) (node (lf 1121531563521802424) (lf 7453340364479616499720) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832345237) (lf 1035940071326973963) (lf 14832345237) (lf 14832345237)) (node (lf 96114251527134608588390430) (lf 7822338316140471222316) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612367) (lf 1144039658134208598) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 972885281047347212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1677860873) (lf 3539303) (lf 828759098794573850) (lf 1677860873)) (node (lf 10847144907794593103878) (lf 8264952076524132401176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 8486511179185817124916) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 1103490771497566246) (lf 7584161893) (lf 7584161893))) (node (node (lf 1187977) (lf 810733698323546123) (lf 972885283463266352) (lf 1187977)) (node (lf 16040468655) (lf 9150359765465805717532) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1144019866924613690) (lf 16040714439) (lf 16040714439)) (node (lf 132506990543024) (lf 972859992011096072) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 819742003734659206) (lf 1144013269854748683) (lf 999917877686157380) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 9371954881531346681884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007576) (lf 8486529200181396406336) (lf 136354476007576) (lf 136354476007576)) (node (lf 140204243140798) (lf 8781541966586139164680) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819095707) (lf 131950455947350) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028272) (lf 9150666019036560490540) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 8855473106447699329120) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 828755799856988180) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7674737328758622568468) (lf 1335429)) (node (lf 15101075601) (lf 1035953267681312868) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 1026919677798334516) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 134702523547656) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 7674701308757696561188) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 1116976278525132824) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12248998395249496195084) (lf 1035927976698921014) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177933) (lf 134702925938750) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 810742500255236140) (lf 909835988728627270) (lf 1220629)) (node (lf 16174686381) (lf 9371765730346996776988) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653840) (lf 1008926169741606970) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007253) (lf 828753600028393480) (lf 2007253) (lf 2007253))) (node (node (lf 119309428007061) (lf 116557561364538) (lf 1071975472529522768) (lf 119309428007061)) (node (lf 12953526425) (lf 9150395803058917769260) (lf 12953526425) (lf 12953526425)) (node (lf 14832853197) (lf 8486529206778466173004) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 828755799991205910) (lf 4630585349)) (node (lf 12013854883) (lf 1144046255204073483) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 918833285802065972) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 1103490769752735756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647199) (lf 702645113813434392) (lf 7305766428382346068006) (lf 647199)) (node (lf 24741897609229) (lf 8855392002071987912728) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 1035927976699150390) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058063) (lf 5460866824533992112136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516071190661) (lf 1116987274916986924) (lf 122058139566174) (lf 99516071190661)) (node (lf 12282388643) (lf 8412580074508629049372) (lf 12282388643) (lf 12282388643)) (node (lf 186922681532436) (lf 1117024657037197370) (lf 186922681532436) (lf 186922681532436)) (node (lf 17114783975) (lf 792708308187611144) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 139647305891898) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 434205) (lf 1116987273641410604) (lf 434205) (lf 434205)) (node (lf 69825364451415) (lf 1026940568519524438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424537) (lf 7010555458514021908492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 882787997316579350) (lf 13221798021)) (node (lf 12148121765) (lf 7084324427007554584600) (lf 12148121765) (lf 12148121765)) (node (lf 7047012421) (lf 981883680853770292) (lf 7047012421) (lf 7047012421)) (node (lf 1108016365720846502) (lf 134700510019610) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7600842271574581133446) (lf 1008889888475185176) (lf 936849888971980842) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 9371972893730832941080) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 9150666024534118629430) (lf 7449731147) (lf 7449731147)) (node (lf 62129454063665) (lf 972858892499451912) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 1008905279020367879) (lf 118760007335998) (lf 47830836387863)) (node (lf 34638307680279) (lf 9150539909450900865052) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248672278) (lf 9371900858127027437632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1941725) (lf 855758702970912776) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1026937272601968724) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 8855392013067104190508) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479582) (lf 1144046255204073558) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 909804097522712588) (lf 3227943) (lf 3227943)))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 936849887898239002) (lf 684626317392527492)) (node (lf 15503515811) (lf 9150395792063801491480) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500754599946) (lf 8486529193584326639668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960171) (lf 1103478677137915946) (lf 16040960171) (lf 16040960171))) (node (node (lf 1712273) (lf 85771235573788) (lf 972891880533131312) (lf 1712273)) (node (lf 12819226791) (lf 7527082315773431414812) (lf 12819226791) (lf 12819226791)) (node (lf 7583965263) (lf 1008918473160097850) (lf 7583965263) (lf 7583965263)) (node (lf 811059) (lf 6272586614173472079880) (lf 811059) (lf 811059))) (node (node (lf 153933305790472) (lf 954863185621057590) (lf 7674755370644922777670) (lf 153933305790472)) (node (lf 9076653868811560468630) (lf 8855473069064303984668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 8855473088855513284672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 972891877848776712) (lf 3293443) (lf 3293443))) (node (node (lf 14966841503) (lf 139647305891926) (lf 14966841503) (lf 14966841503)) (node (lf 12953526449) (lf 7084369478396991160372) (lf 12953526449) (lf 12953526449)) (node (lf 15101305049) (lf 9372063005305799114848) (lf 15101305049) (lf 15101305049)) (node (lf 3522871) (lf 882806691967041556) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 999900282278887444) (lf 286725)) (node (lf 15100797081) (lf 1117012563684425818) (lf 15100797081) (lf 15100797081)) (node (lf 5033746499) (lf 8412535051706494795828) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 9372026978707803340900) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3441009) (lf 7674701303260138422298) (lf 614411)) (node (lf 8486322024707295297670) (lf 8486322012608304431128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698520779) (lf 9150620987438333214772) (lf 14698520779) (lf 14698520779)) (node (lf 15235375275) (lf 134701583761450) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812127763) (lf 85767678558219) (lf 936853188446388286) (lf 1812127763)) (node (lf 11216124835161333678124) (lf 8412526031313100505116) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510223377) (lf 1008922871206674490) (lf 6510223377) (lf 6510223377)) (node (lf 2007251) (lf 7305604282303086018568) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507029) (lf 1035927976698888203) (lf 936857581124190278) (lf 119307280507029)) (node (lf 106115288719513) (lf 6715425585324827770924) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287405265141786) (lf 9372062987713613070400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 999873891047030792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8191291198819703324692) (lf 1204363)) (node (lf 1008911880251703440) (lf 1117018061242564708) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 6778691653) (lf 7527136372163099492404) (lf 6778691653) (lf 6778691653)) (node (lf 1603338648727093284) (lf 1103496267042521096) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112711552835717) (lf 3187075) (lf 828755801064947750) (lf 112711552835717)) (node (lf 101166882259080) (lf 8486367048604578218008) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082885) (lf 8265006136212335362102) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1103496271203270726) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 918828891312324652) (lf 1071965575314260038) (lf 46732801187861)) (node (lf 16174817457) (lf 981870486714007580) (lf 16174817457) (lf 16174817457)) (node (lf 14698586323) (lf 1035951066443415610) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7674593206973476683784) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 123154631229498) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 8486322023603420708908) (lf 4228341787) (lf 4228341787)) (node (lf 14832804045) (lf 1026937269984608340) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 891813891356016662) (lf 4630683653)) (node (lf 1351717) (lf 6715317487938654404632) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8855355988668131672116) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 134702523645972) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 810731505138958360) (lf 972885282792177702) (lf 1433745)) (node (lf 95119232770189) (lf 1143997876692238360) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9150566945342316298294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 7010393326728413020168) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136348821) (lf 864790088797028363) (lf 972885284402790462) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 8043699236229295472668) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 8043699256020504772672) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161192) (lf 936849886690279432) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 8043645201829859950636) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424395685918) (lf 1026943867054456918) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 936849886958714892) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3424613) (lf 972891878788300822) (lf 581639)) (node (lf 15369281669) (lf 6715425574329711493144) (lf 15369281669) (lf 15369281669)) (node (lf 7047094341) (lf 1116991671688151092) (lf 7047094341) (lf 7047094341)) (node (lf 62129454243941) (lf 1103490771363348516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 1080947482513244184) (lf 936849889374634032) (lf 3288473609)) (node (lf 7449468971) (lf 7527046286976412385308) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 105558888153146) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107185) (lf 6272568599774962565128) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615582834835) (lf 1035926879402246196) (lf 891820485338775620) (lf 100615582834835)) (node (lf 105015777091751) (lf 1080949679992782876) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493337) (lf 1116998268757917760) (lf 123709622493337) (lf 123709622493337)) (node (lf 1720444884563640382) (lf 8191237149027105013768) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375596055) (lf 119856096297046) (lf 6375596055) (lf 6375596055)) (node (lf 1144019871287656622) (lf 1116987273641639980) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 193520556818512) (lf 9150666044325327929434) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 828744804740546580) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 8191210134026410508308) (lf 548875)) (node (lf 15100780697) (lf 1035951068658057312) (lf 15100780697) (lf 15100780697)) (node (lf 15235326147) (lf 9371765743541136310324) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1103458883646619656) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 3359091) (lf 936833391868379162) (lf 1663115)) (node (lf 12416589991) (lf 954846689523875864) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 9372062981116543303732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757540335786) (lf 134704671359024) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161191059) (lf 1008892087766876188) (lf 891820490707484740) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 9371756723147742019612) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353741) (lf 1117009263874179130) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 693629116385280008) (lf 2023603) (lf 2023603))) (node (node (lf 119307280507017) (lf 1144014370239397942) (lf 999907975907491910) (lf 119307280507017)) (node (lf 136901614297241) (lf 7822230229749414133804) (lf 136901614297241) (lf 136901614297241)) (node (lf 999920078253867210) (lf 981896874993303628) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 6124985642184786214924) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3490125) (lf 999880488116797460) (lf 1597587)) (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 8265006135112823734324) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260004) (lf 1103463281961631756) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 891813892429758502) (lf 7527046280383705464964)) (node (lf 10994520702000933650442) (lf 8043699234030272217112) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 9150449851752004452406) (lf 121509793849541) (lf 121509793849541)) (node (lf 110621361578709332299202606) (lf 134704671621200) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516071190675) (lf 1008900883859898412) (lf 118761215950928) (lf 99516071190675)) (node (lf 1466419) (lf 1080949679992553500) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1035953265466703930) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 8781397851398063046664) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 126453166161978) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483381) (lf 918828887084318764) (lf 483381) (lf 483381)) (node (lf 1826911) (lf 8486529211176512684116) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7010501415318493364236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 999900282413105174) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 8412417942723020161048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486173379) (lf 8043735278220454035508) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 1103478675795738646) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 83572212318232) (lf 8191246172719034187814) (lf 1695883)) (node (lf 792728653582860428) (lf 8855419023669752184856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 8486529194683838267446) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 630578721601978376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7822230220957885309074) (lf 954862082686615563) (lf 891817186803892286) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 9371864809538799108124) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 9371864829330008408128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 1071957875511640072) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14832345243) (lf 1144019867797536832) (lf 14832345243) (lf 14832345243)) (node (lf 69823216705567) (lf 8855301941074556616748) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195679) (lf 1035953265466703958) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 7674701295563557027852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3408231) (lf 1071939182069088278) (lf 1630343)) (node (lf 8412526040113556504708) (lf 7822230218754297856024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477237857751449668) (lf 9150566944242804670516) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 7584161895) (lf 1103478676869480486) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187981) (lf 1143997877564981272) (lf 7674701315354766327856) (lf 1187981)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1035933474257109050) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990128) (lf 7305586267904576503816) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 711652314142883974) (lf 1080962875944468532) (lf 972891881875308612) (lf 711652314142883974)) (node (lf 105015642841255) (lf 8486511165991677591580) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 8486511185782886891584) (lf 123159866671256) (lf 123159866671256)) (node (lf 140203773386943) (lf 972886380290555912) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1564831) (lf 126452897726550) (lf 1564831) (lf 1564831)) (node (lf 1144019320927797406) (lf 9371972904725949218860) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 23623114832) (lf 8855464099248444571744) (lf 23623114832) (lf 23623114832)) (node (lf 3244337) (lf 828753600833699860) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 7674728321559367811092) (lf 1106053)) (node (lf 12953264273) (lf 1117015861950873696) (lf 12953264273) (lf 12953264273)) (node (lf 14161633475) (lf 98961818337332) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 1103473177297993736) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3252619) (lf 936849888569327652) (lf 42334217805837)) (node (lf 11879620745) (lf 1026904284635545624) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 100061329965110) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 134704134553680) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 1035913683047514123) (lf 999906881764573252) (lf 12013756563)) (node (lf 132504104607919) (lf 819740899860201500) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008921229322190992) (lf 126450683002938) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1108019663920054450) (lf 972867688592605192) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563877013) (lf 112155286781963) (lf 999917878088810570) (lf 14563877013)) (node (lf 12416622745) (lf 8412526040109193527340) (lf 12416622745) (lf 12416622745)) (node (lf 999919527894007962) (lf 9150566957436944203852) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3473749) (lf 828753600967917590) (lf 872488965)) (node (lf 12013838499) (lf 1144040757645852683) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 9150449850652492824628) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1103478675124649996) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 3506559) (lf 999900283486847014) (lf 647185)) (node (lf 1417261) (lf 954846689658306584) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 9150539923744552026166) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 16443441256) (lf 16175194319) (lf 16175194319))) (node (node (lf 117110136283283) (lf 1035922481624170540) (lf 122060287705182) (lf 117110136283283)) (node (lf 12282405043) (lf 7822284264148849655836) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647124) (lf 1080990361923141690) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114800375) (lf 8191120055436793167880) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407060603027) (lf 136347495383051) (lf 120407060603027) (lf 120407060603027)) (node (lf 532525) (lf 1026915279751823404) (lf 532525) (lf 532525)) (node (lf 69825498701911) (lf 9150621005030519259220) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 972881983183503382) (lf 13221601413)) (node (lf 15369281699) (lf 9371648634557661675544) (lf 15369281699) (lf 15369281699)) (node (lf 126457663250566) (lf 8855392017465150701620) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407143297191) (lf 134700241584150) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 954846693215076376) (lf 8781650069469870669862) (lf 1433759)) (node (lf 1062946280693858444) (lf 8486529178191163850776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 8855473083357955145782) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 7231790284410349322248) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 98965375336500) (lf 936853183077679166) (lf 1237015)) (node (lf 1098977826827436180) (lf 8412670146501176623132) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 8486457142587358347328) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905573990584) (lf 7674701293364533772296) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14832345229) (lf 1035940073810214988) (lf 14832345229) (lf 14832345229)) (node (lf 106115691372719) (lf 9150503889449974857772) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612319) (lf 1117019159478976598) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 8191237151226128269324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 882806692369694746) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 8412526029114077249560) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 8855446060660679245876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032805) (lf 1103496269055787046) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456905) (lf 810733704162213916) (lf 7674737344151785357360) (lf 11879456905)) (node (lf 11745452199) (lf 6715425576528734748700) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 954875276826345530) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 100064618299446) (lf 118760409989188) (lf 1253401)) (node (lf 9076653869361651925142) (lf 8486529180390187106332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554264) (lf 8855464081656258527296) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140203706269886) (lf 7674755336560062316552) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966579355) (lf 136348502523990) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 9372026947921477763116) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321433) (lf 9371981940512506298464) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 828759098391920660) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 972886381095862292) (lf 1597573)) (node (lf 864778000343957648) (lf 1035953265466703883) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 5704818755) (lf 1035926877187293236) (lf 5704818755) (lf 5704818755)) (node (lf 57731139018789) (lf 1103486371437723656) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95117487743109) (lf 3449251) (lf 855774096133701668) (lf 95117487743109)) (node (lf 101166882275492) (lf 1143997876692008984) (lf 101166882275492) (lf 101166882275492)) (node (lf 12248998395249496195084) (lf 1116992771199549494) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177901) (lf 1103490773510832196) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004497941) (lf 819749699509993516) (lf 936857586492899398) (lf 29139004497941)) (node (lf 106114751766673) (lf 864776894657544220) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1026940568519524410) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 7010510420318724866056) (lf 2007221) (lf 2007221))) (node (node (lf 12416393353) (lf 5771837451) (lf 999913473465630800) (lf 12416393353)) (node (lf 16711688377) (lf 9371756731943835041836) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 8855464088253328293964) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 8191120063133374562326) (lf 1409392645)) (node (lf 15235080355) (lf 1144046256076603504) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 8043699249423435006004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808365639) (lf 1103496267310956556) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044590002182) (lf 702645106632753163) (lf 7674701309857208188966) (lf 81605370723245044590002182)) (node (lf 3288703013) (lf 9150539907251877609496) (lf 3288703013) (lf 3288703013)) (node (lf 121509793800333) (lf 1116992771199778870) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 5534653800828964536328) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 819754097288069172) (lf 1071978769453793374) (lf 117108257235077)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1144046255204073530) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 855785093397463048) (lf 17114783927) (lf 17114783927))) (node (node (lf 981871590655615114) (lf 105562445103168) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 368669) (lf 1144008871808286764) (lf 368669) (lf 368669)) (node (lf 69825364418639) (lf 1035947767908483158) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490073) (lf 792710507210866700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3490145) (lf 7674737329858134196246) (lf 1105927)) (node (lf 11611185285) (lf 7822194189957278826520) (lf 11611185285) (lf 11611185285)) (node (lf 4765294601) (lf 1008905279020646452) (lf 4765294601) (lf 4765294601)) (node (lf 1071983720075411622) (lf 1103475378200330276) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187857) (lf 1026904286984699928) (lf 118759605223466) (lf 1187857)) (node (lf 4228259887) (lf 9150666008041444212760) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 9372026953419035902006) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662138960) (lf 8191020976244990836744) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47832447000599) (lf 1008905279020367883) (lf 999903577860980798) (lf 47832447000599)) (node (lf 34638307581975) (lf 9371900838335818137628) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 981890277923536960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16376496348) (lf 7305793433487435923464) (lf 16376496348) (lf 16376496348))) (node (node (lf 2080595991) (lf 1035944471588290644) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117023) (lf 9150539918246993887276) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 1144050653250650198) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 936825695286984716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3309935) (lf 118759605092378) (lf 1138699)) (node (lf 12282355879) (lf 9371756720948718764056) (lf 12282355879) (lf 12282355879)) (node (lf 120410416455883) (lf 8855464075059188760628) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906463915) (lf 134702523826218) (lf 15906463915) (lf 15906463915))) (node (node (lf 14027202705) (lf 954848891969896476) (lf 118759067811888) (lf 14027202705)) (node (lf 16040452263) (lf 7822230220953321111580) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 1026932871938015290) (lf 6510223437) (lf 6510223437)) (node (lf 679987) (lf 6493947543058389352456) (lf 679987) (lf 679987))) (node (node (lf 153933305774088) (lf 100064618528822) (lf 972888583474593862) (lf 153933305774088)) (node (lf 106115288719541) (lf 9371981903129110954012) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275530) (lf 9150620994035402981440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 8191291192222633558024) (lf 3318163) (lf 3318163))) (node (node (lf 10671595673) (lf 1008926172627337306) (lf 10671595673) (lf 10671595673)) (node (lf 106115624272048) (lf 7527091336166825705524) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305041) (lf 8855473108646722584676) (lf 15101305041) (lf 15101305041)) (node (lf 3391803) (lf 891813891221798932) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 101165002719252) (lf 548869)) (node (lf 15101075615) (lf 1144034161448697946) (lf 15101075615) (lf 15101075615)) (node (lf 13356277955) (lf 8486322028001467220020) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 9150666050922397696102) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155211) (lf 3457393) (lf 8191210137324945391642) (lf 1155211)) (node (lf 11879637157) (lf 9371765728147973521432) (lf 11879637157) (lf 11879637157)) (node (lf 13893198019) (lf 9371981916323250487348) (lf 13893198019) (lf 13893198019)) (node (lf 130857723248842) (lf 1103489672657010736) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10134659219) (lf 981870486713761803) (lf 118760007991358) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8486313007608072929308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7583965201) (lf 1026937269984591930) (lf 7583965201) (lf 7583965201)) (node (lf 2007219) (lf 7453178234893030866952) (lf 2007219) (lf 2007219))) (node (node (lf 10268893321) (lf 1035927979182309430) (lf 999917877820375110) (lf 10268893321)) (node (lf 136902151184567) (lf 810742494819418156) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 8486457149184428113996) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 5534689831825006821388) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3391821) (lf 936830093333495828) (lf 1335435)) (node (lf 1008911880117485712) (lf 1144039659006836836) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 55531042086981) (lf 7822284277342989189172) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 134704671031304) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552966797) (lf 3219847) (lf 828759099599880230) (lf 112711552966797)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 8412580088802280210486) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574823) (lf 134704671539270) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 954857688331354156) (lf 936859785516154954) (lf 83417800140907063963435012)) (node (lf 16174686353) (lf 1008892084880883740) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 1080987063388209210) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 972868788104249352) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 125351036928011) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 9150404810258172526636) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 1117009263874195540) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 828744804203675660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 909828289865531414) (lf 4630814725)) (node (lf 55528894341157) (lf 702645108646051864) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912860231) (lf 9150503893848021368884) (lf 6912860231) (lf 6912860231)) (node (lf 108203214755541699262988326) (lf 1103489670777962516) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695889) (lf 819738704125280280) (lf 882796793409601574) (lf 1695889)) (node (lf 97318390243469) (lf 8265123213309972791320) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 8855446061760190873654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 7305541231908302716936) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283269) (lf 864790093830291508) (lf 882809987549134910) (lf 117110136283269)) (node (lf 101716973740197) (lf 8412634117704157593628) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 8265060184905422045248) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161192) (lf 118759604944904) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279038238836817932) (lf 1035933476740448320) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 8265006130714777223212) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658223678075989245982) (lf 1080987063388209238) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 118759604977676) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3457381) (lf 936831192845123606) (lf 1122439)) (node (lf 99517413499013) (lf 810731499703140376) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436383241) (lf 1144013269855027252) (lf 5436383241) (lf 5436383241)) (node (lf 66527500755045) (lf 1103496268921569316) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 1116976279532273688) (lf 118759605272624) (lf 5435957257)) (node (lf 4228243495) (lf 7822194192156302082076) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 981890277923356730) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 828744803935240200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985504407) (lf 1035926877187244043) (lf 8781541999571487998020) (lf 100615985504407)) (node (lf 105015777091735) (lf 1116978477548617756) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026649) (lf 1144019866924793920) (lf 136903762026649) (lf 136903762026649)) (node (lf 1720444884563509310) (lf 882780300735184904) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375858207) (lf 123154362794070) (lf 6375858207) (lf 6375858207)) (node (lf 1144019871287656606) (lf 9150593961442522431532) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 23623114846) (lf 9372026973210245202010) (lf 23623114846) (lf 23623114846)) (node (lf 3309867) (lf 7453160227091591118868) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 855765300040679444) (lf 286739)) (node (lf 12953297041) (lf 1035951066443415563) (lf 12953297041) (lf 12953297041)) (node (lf 13624729795) (lf 864790088797077556) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1103463281693196296) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3391859) (lf 765702103586127908) (lf 1155085)) (node (lf 11879637129) (lf 83568655548440) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 864791188308705334) (lf 1679437) (lf 1679437)) (node (lf 130857051963562) (lf 134701986414640) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 1026906483658555403) (lf 909834889216999492) (lf 10403111059)) (node (lf 11879702701) (lf 819740897981153308) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 1144030862041055290) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 7010501413119470108680) (lf 1859795) (lf 1859795))) (node (node (lf 119309428007063) (lf 105557411708939) (lf 8781650087062056714310) (lf 119309428007063)) (node (lf 12953526453) (lf 810742496698466348) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867162) (lf 1026932871938097228) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 6272559594774731063308) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3375445) (lf 828747003898052630) (lf 1597603)) (node (lf 2886000675) (lf 1117019159478976523) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8412580087702768582708) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 1103472078054785036) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 909828290939273254) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 8265060162915189489688) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 9371810780636921724982) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538181550126) (lf 134704133898320) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108257235091) (lf 1026915279751708683) (lf 999913478834339920) (lf 117108257235091)) (node (lf 3691421747) (lf 1116978477548388380) (lf 3691421747) (lf 3691421747)) (node (lf 981901281160872082) (lf 1080989262411497530) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 7010528434717234380808) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897477251082) (lf 131948912001035) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 483373) (lf 954857684640153644) (lf 483373) (lf 483373)) (node (lf 53332690034775) (lf 8855464092651374805076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 738667311682322444) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 101165136936982) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 8486204919017992585240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113263053914246) (lf 8265096207105371308084) (lf 113263053914246) (lf 113263053914246)) (node (lf 127008828350631) (lf 134702523662358) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 864774700399067160) (lf 891803992664358950) (lf 1302663)) (node (lf 1062946280693907620) (lf 9371927857734559154200) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 8855464076158700388406) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 6124985639985762959368) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 954862086377865268) (lf 7674755366246876266558) (lf 7822230218758660702340)) (node (lf 1098979476296319140) (lf 954848888681562140) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 954868679890862144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437720) (lf 7231979435594699227144) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86322065875085) (lf 112159246434380) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 9150449846254446313516) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862863) (lf 1080989262411497558) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178789) (lf 855760901994168332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3424615) (lf 828753601236353050) (lf 1122313)) (node (lf 1368103) (lf 810731501582188568) (lf 1368103) (lf 1368103)) (node (lf 1477237857751449608) (lf 9371927873127721943092) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 8121032807) (lf 134702523793446) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 774704907143184412) (lf 855780693203468336) (lf 11879456909)) (node (lf 11879702695) (lf 8486276978811053899804) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1080969471201902650) (lf 16040714443) (lf 16040714443)) (node (lf 1085498367919390896) (lf 7453160220494521352200) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 819738705199775878) (lf 1116991671687872523) (lf 8191291225207982391364) (lf 819738705199775878)) (node (lf 135802505322663) (lf 8855446047466539712540) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454554264) (lf 9150593972437638709312) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140204243271902) (lf 8191246156226359771144) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1826975) (lf 126450683002891) (lf 1826975) (lf 1826975)) (node (lf 1581121) (lf 8855473077860397006892) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 9150612004428334268512) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309873) (lf 7010510426915794632724) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 972885281584218132) (lf 1138821)) (node (lf 15100747921) (lf 1117015860944044043) (lf 15100747921) (lf 15100747921)) (node (lf 15235375299) (lf 981883680853540916) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 1103475376321282056) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 118759605174308) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 1035911484024504344) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 1008906378532044854) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 16443441336) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 1035913685531148316) (lf 107764488405060) (lf 14161240211)) (node (lf 12953460909) (lf 8264961085922410414108) (lf 12953460909) (lf 12953460909)) (node (lf 1080978823360118928) (lf 136347495612474) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2040053) (lf 738665112659066888) (lf 2040053) (lf 2040053))) (node (node (lf 101715094446217) (lf 112159514787898) (lf 118760812642378) (lf 101715094446217)) (node (lf 16711622837) (lf 8486313016404165951532) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 9371927886321861476428) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 7231790286609372577804) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 7674593214670058078230) (lf 1409359877)) (node (lf 15235063971) (lf 1117024657037197319) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 9371810779537410097204) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 134702523580428) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253963) (lf 83571943604235) (lf 101166210678822) (lf 253963)) (node (lf 26941055131685) (lf 8412670144302153367576) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 9371900852629469298742) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 134706148081774) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339658901) (lf 1080958476085461003) (lf 14497022056) (lf 99516339658901)) (node (lf 12148170915) (lf 864776896133988380) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 1117019159478976570) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 7305703361494888349704) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 136348770959418) (lf 120407194820755) (lf 120407194820755)) (node (lf 532509) (lf 1035922479140782124) (lf 532509) (lf 532509)) (node (lf 69825498701903) (lf 9150666041026793046100) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 765688909446594572) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 8191210135125922136086) (lf 11074183301)) (node (lf 99517413499043) (lf 6641602569237720039448) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 9150539922645040398388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 134702523695130) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 83571944112152) (lf 792726999885283370) (lf 1695903)) (node (lf 1433647) (lf 8855464059666025971736) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 9150620988537844842550) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 7305577260705321746440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238247673875) (lf 981883680853491723) (lf 8781587032269226901566) (lf 30238247673875)) (node (lf 1098979476296204436) (lf 8486457122796149047324) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426780905495) (lf 8855392024062220468288) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007277) (lf 972881982243979272) (lf 2007277) (lf 2007277))) (node (node (lf 121506572181645) (lf 116557292945492) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691372703) (lf 954857684774584364) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621479630) (lf 1144040757645852758) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 7453376395475658784780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268778629) (lf 3162479) (lf 891813891624452122) (lf 10268778629)) (node (lf 88859811120685952352403462) (lf 8486313005409049673752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 9150593965840568942644) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121098345) (lf 134701315325990) (lf 8121098345) (lf 8121098345))) (node (node (lf 14026940553) (lf 819740903148535836) (lf 972886382974910512) (lf 14026940553)) (node (lf 12819226795) (lf 810733698726395932) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 112155958018106) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 675614717875765256) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 100064886734902) (lf 999906876395864132) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 8855464061865049227292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 9150611986836148224064) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 972888579313844232) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 136348770959446) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 9372062976718496792620) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 9150666047623862812768) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 7674638249566820237332) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 8191246162823429537812) (lf 1204359)) (node (lf 1008893188419813520) (lf 1035953267949748324) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 55531042021443) (lf 1080962874132086836) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339076) (lf 1103489669972656136) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 95118293082253) (lf 3473785) (lf 7674728330355460833316) (lf 95118293082253)) (node (lf 96768164659336) (lf 864774697110732824) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104460) (lf 1144014369366425654) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676941) (lf 1103496271069052996) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190542357) (lf 94561892663307) (lf 118760544862278) (lf 46731190542357)) (node (lf 132504104607917) (lf 918820090991296540) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1117012562409111610) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7231871349203642138632) (lf 2023543) (lf 2023543))) (node (node (lf 14563877001) (lf 9328836666) (lf 122060287049822) (lf 14563877001)) (node (lf 136902151184537) (lf 819749694074175532) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305045) (lf 9150611993433217990732) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 972858892767887372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 828759098526138390) (lf 2483134469)) (node (lf 12013887651) (lf 1144050654123114616) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 8265060178308352278580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808365607) (lf 134699570495500) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187979) (lf 702645114081869848) (lf 855775195645329446) (lf 1187979)) (node (lf 26941055082509) (lf 9371900836136794882072) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1144014369366655030) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 5682227753418909384712) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136316053) (lf 819754091852234763) (lf 130854232637544) (lf 117110136316053)) (node (lf 819754100241744018) (lf 9150449837458353291292) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 119311307530389) (lf 1144050653250650170) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 882806691161735176) (lf 16577781943) (lf 16577781943))) (node (node (lf 981870491076804746) (lf 981890281211904064) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1080983764853276758) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522841) (lf 882806691430170636) (lf 3522841) (lf 3522841)))) (node (node (node (lf 73735) (lf 3514795) (lf 972886381230080022) (lf 73735)) (node (lf 15369347237) (lf 8855211858086892765208) (lf 15369347237) (lf 15369347237)) (node (lf 7047094343) (lf 1026919677798563892) (lf 7047094343) (lf 7047094343)) (node (lf 1108012517094375590) (lf 1103478676735262756) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1140957193) (lf 1035911486239457304) (lf 101166479114282) (lf 1140957193)) (node (lf 7449485359) (lf 6641602571436743295004) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 9372062982216054931510) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138928) (lf 666607518621007880) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84022336846697872777953286) (lf 1008905281906409524) (lf 7674737355146901635140) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 981870486714236956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248573974) (lf 1008911876090413120) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089087) (lf 7453367386077380771848) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 1035944469373550603) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833775) (lf 9371900847131911159852) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621381278) (lf 8855446081551400173658) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 999917873928060940) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106507) (lf 3342703) (lf 999900282681540634) (lf 106507)) (node (lf 15503581351) (lf 819738698957897752) (lf 15503581351) (lf 15503581351)) (node (lf 13893214411) (lf 9150611980239078457396) (lf 13893214411) (lf 13893214411)) (node (lf 16040878283) (lf 1103489672254357546) (lf 16040878283) (lf 16040878283))) (node (node (lf 1204243) (lf 954848888546885643) (lf 1071975470382039088) (lf 1204243)) (node (lf 16040583343) (lf 810733700605444124) (lf 16040583343) (lf 16040583343)) (node (lf 7583965261) (lf 1080976068271767610) (lf 7583965261) (lf 7583965261)) (node (lf 1666396739890462770) (lf 828747002958528520) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268893333) (lf 100061329932299) (lf 8191264204709729747014) (lf 10268893333)) (node (lf 12416639157) (lf 9150666010240467468316) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 9371981922920320254016) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3449251) (lf 936823496263729160) (lf 3449251) (lf 3449251))) (node (node (lf 12953313437) (lf 1026940571136852058) (lf 12953313437) (lf 12953313437)) (node (lf 1597507) (lf 7822239241346715402292) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 9150621013826612281444) (lf 15101272273) (lf 15101272273)) (node (lf 3162431) (lf 909828289731313684) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 1071957876316946452) (lf 155659)) (node (lf 10537345169) (lf 1026943869403299936) (lf 10537345169) (lf 10537345169)) (node (lf 13624713411) (lf 8855256909476329340980) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 9372026979807314968678) (lf 1876195) (lf 1876195))) (node (node (lf 1269899) (lf 3482023) (lf 7674728324857902694426) (lf 1269899)) (node (lf 12416508069) (lf 864774695634288664) (lf 12416508069) (lf 12416508069)) (node (lf 14698537163) (lf 9150666023434607001652) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248810) (lf 1103490772168654896) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403094675) (lf 1008892084880637959) (lf 999903583229689918) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 8855247889082935050268) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178595533) (lf 1035944469373550650) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 7674539163777948139528) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 1116992772206690358) (lf 118760544206918) (lf 12416393367)) (node (lf 12416639129) (lf 7084360466799689891884) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 8855392030659290234956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 5682263784414951669772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3440973) (lf 8781587009179482718228) (lf 1597579)) (node (lf 1335331) (lf 1080990361923141643) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 864790090273521716) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497435301) (lf 134699302060040) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 855785095410728998) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 9371810764144247308312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 8486367065097252634678) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574767) (lf 134703462809670) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980732527781374738436) (lf 94567328825388) (lf 118760813297738) (lf 83418980732527781374738436)) (node (lf 132504104607889) (lf 1026906483658801180) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 1117015860944044090) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 8191102041038283653128) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 125353654517818) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834533905444192282) (lf 9371765739143089799212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832738461) (lf 9150566961834990714964) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 936849887629803542) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 7084252369413516525592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6912925767) (lf 9371864822732938641460) (lf 6912925767) (lf 6912925767)) (node (lf 108203214782563297027211302) (lf 1103490770289606676) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1302667) (lf 83571943882776) (lf 7674737338654227218470) (lf 1302667)) (node (lf 130304007577741) (lf 8412697165899917639704) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 9150593966940080570422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 7453115184498247565320) (lf 17114718415) (lf 17114718415))) (node (node (lf 6641530511650192507012) (lf 918833285130780683) (lf 7674737351848366751806) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 8855355975473992138780) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 8412634137495366893632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233924214) (lf 999900281473581064) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537361557) (lf 1080969473014235200) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705591) (lf 8412580083304722071596) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 1117015860944044118) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 999900281742016524) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3506533) (lf 8781587010278994346006) (lf 1237127)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 7046995977) (lf 8265123228703135580212) (lf 7046995977) (lf 7046995977)) (node (lf 7047274597) (lf 134704671260708) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436219409) (lf 1116976279800709144) (lf 101166881767472) (lf 5436219409)) (node (lf 7449468967) (lf 774704903586414620) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1008911876090232890) (lf 16040730831) (lf 16040730831)) (node (lf 132507057660081) (lf 7010438362724686807048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488019) (lf 1035926879670681652) (lf 7674755369545411149892) (lf 100615985488019)) (node (lf 101717107859607) (lf 9150566931048665137180) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930329) (lf 8412697187890150195264) (lf 136904298930329) (lf 136904298930329)) (node (lf 140204310388959) (lf 7453376393276635529224) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302683) (lf 123154631229526) (lf 1302683) (lf 1302683)) (node (lf 1144019871287591070) (lf 8486529189186280128556) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193520556818512) (lf 9372063002007264231514) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178801) (lf 7010501419716539875348) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 8781505944386189901844) (lf 548899)) (node (lf 15100780689) (lf 1080987064931844192) (lf 15100780689) (lf 15100780689)) (node (lf 14161600707) (lf 918833285130829876) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1103464381204840456) (lf 15504007363) (lf 15504007363))) (node (node (lf 24740957921293) (lf 3424627) (lf 7010555471708161441828) (lf 24740957921293)) (node (lf 12416508041) (lf 981868287690752024) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 918834384642457654) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 134703329247300) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 1026906486276390940) (lf 936856486981271620) (lf 12013723795)) (node (lf 12953460911) (lf 7084369465202851627036) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353681) (lf 123151745466426) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 7305649318299359805448) (lf 1859763) (lf 1859763))) (node (node (lf 10268876937) (lf 105562444922938) (lf 8191291228506517274698) (lf 10268876937)) (node (lf 106115288703129) (lf 8043591158634331406380) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920078253801626) (lf 1117004865827684428) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 6493920523659648335884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7010456384819777716246) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1117019160754192486) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 8486367063997741006900) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1103473177566429196) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 936849888703545382) (lf 7527046286980775231620)) (node (lf 11611234467) (lf 8412634115505134338072) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 8043699250522946633782) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 1103512764549021776) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626131) (lf 1026915282369413164) (lf 114361558171728) (lf 99516339626131)) (node (lf 3959857203) (lf 1144000075715264540) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1117018059967332410) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7305676339897124077576) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 131950724382778) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483357) (lf 981879282807029804) (lf 483357) (lf 483357)) (node (lf 53332690034767) (lf 9150611997831264501844) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 828753600296828940) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 1071957876451164182) (lf 10000375941)) (node (lf 11611185315) (lf 8855139800492854706200) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 8412670159695316156468) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 1103489670912180246) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 918817895927611416) (lf 118758396723238) (lf 1433735)) (node (lf 1062946280693907596) (lf 8855446045267516456984) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 9150611981338590085174) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 828743704423596040) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957683957892) (lf 98961818288135) (lf 972891881472655422) (lf 7822230220957683957892)) (node (lf 1098979476296319124) (lf 8043735265026314502172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834291348) (lf 8043735284817523802176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905708437688) (lf 7305766411889671651336) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537312397) (lf 1026932874555457612) (lf 10537312397) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 9371810775139363586092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 1117018059967332438) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 7674728317161321299980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677795333) (lf 3457383) (lf 828755800259641370) (lf 1677795333)) (node (lf 10846928735012479320070) (lf 8043591147639215128600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477237857751433224) (lf 8412724202890844700724) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 66528037642341) (lf 1103489671985922086) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940557) (lf 810733703893778460) (lf 7674728336952530599984) (lf 14026940557)) (node (lf 12819243183) (lf 8855211860285916020764) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1116998268757737530) (lf 14966972615) (lf 14966972615)) (node (lf 132507124760752) (lf 7674521149379438624776) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 819742003801809030) (lf 1116991672963498036) (lf 936856481612562500) (lf 819742003801809030)) (node (lf 7010591510958326464662) (lf 9150593952646429409308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006204568) (lf 9371954901322555981888) (lf 136354006204568) (lf 136354006204568)) (node (lf 140204243271870) (lf 891787499989942280) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671579287) (lf 126453166162006) (lf 10671579287) (lf 10671579287)) (node (lf 4362592305) (lf 9150620983040286703660) (lf 4362592305) (lf 4362592305)) (node (lf 123710025212113) (lf 9371972933313251541088) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391797) (lf 7674593213570546450452) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 882786897804951572) (lf 1204357)) (node (lf 15101075609) (lf 1144037459983581280) (lf 15101075609) (lf 15101075609)) (node (lf 8338874188302428700867) (lf 1008905279020417076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1103478674856214536) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 101166076461092) (lf 81000833945388945089052676)) (node (lf 12416589961) (lf 1080947480969297944) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104516) (lf 1026920777309962294) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177957) (lf 16443179112) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 810742494416699403) (lf 1071964475802632260) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 9150404801462079504412) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898670224) (lf 139646433148986) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007269) (lf 6272640657369000624136) (lf 2007269) (lf 2007269))) (node (node (lf 119307280490633) (lf 116553870163979) (lf 118761215295568) (lf 119307280490633)) (node (lf 136901614280857) (lf 8855247897879028072492) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853205) (lf 9150593979034708475980) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 7305577262904345001996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 972868789043773462) (lf 2483101701)) (node (lf 11476983971) (lf 1117024658312331376) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 7822338320538517733428) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616103) (lf 1103489670241091596) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385035) (lf 9060401163) (lf 1071957877524906022) (lf 385035)) (node (lf 26941055131661) (lf 8486457120597125791768) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 1008906378532274230) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203907735783) (lf 134706147213416) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525703317) (lf 1080958477897957420) (lf 130856380727406) (lf 117108525703317)) (node (lf 12148170899) (lf 8265006121918684200988) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 1144040757645852730) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 7453277314084833198088) (lf 16712130743) (lf 16712130743))) (node (node (lf 711654513434574986) (lf 139646432919563) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 434221) (lf 1080958476085575724) (lf 434221) (lf 434221)) (node (lf 69825498701855) (lf 1008926169741606998) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408153) (lf 828759097855049740) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 855766399552307222) (lf 13221666949)) (node (lf 125906229436579) (lf 774702702684110872) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436399685) (lf 9371900851529957670964) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365720846534) (lf 1103489671180615706) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695919) (lf 981868287690473483) (lf 891813892698193962) (lf 1695919)) (node (lf 3288719403) (lf 9150611964845915668504) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 9371981917422762115126) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 7674512142180183867400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 981883684142137396) (lf 999917877283504190) (lf 30238650343447)) (node (lf 1499191) (lf 8855392004271011168284) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 9150539929242110165056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 8191210127429340741640) (lf 2007261) (lf 2007261))) (node (node (lf 990878240020267148) (lf 116554004594699) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200686117047) (lf 8486457131592242069548) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008928926708908190) (lf 1117024657037197398) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 972886380558991372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10268844169) (lf 3260783) (lf 909828290133966874) (lf 10268844169)) (node (lf 12282290339) (lf 8855247886883911794712) (lf 12282290339) (lf 12282290339)) (node (lf 12175256455500821782538) (lf 9371954894725486215220) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13282196226605860044900) (lf 1103512761730449446) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1450129) (lf 85765799510027) (lf 891809490222497840) (lf 1450129)) (node (lf 16040452267) (lf 7084360458003596869660) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 981896874993221690) (lf 6510223439) (lf 6510223439)) (node (lf 811091) (lf 6125012661583527231496) (lf 811091) (lf 811091))) (node (node (lf 153933305790484) (lf 864791193341919286) (lf 1071964470836527172) (lf 153933305790484)) (node (lf 9076653869361651826838) (lf 9371972895929856196636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 9371972915721065496640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 909801898499457032) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 139647037456470) (lf 14966579351) (lf 14966579351)) (node (lf 12953575601) (lf 819754092120686644) (lf 12953575601) (lf 12953575601)) (node (lf 123709890961617) (lf 9372026976508780085344) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 855785094202769428) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 891794097059708948) (lf 1335431)) (node (lf 1008911880251736216) (lf 1080989262411497483) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 5704884293) (lf 1116991671687921716) (lf 5704884293) (lf 5704884293)) (node (lf 1603338648727339044) (lf 1103490769484300296) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552868493) (lf 3506553) (lf 972886382169604132) (lf 112711552868493)) (node (lf 101166211170440) (lf 8265006119719660945432) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495237412451287052) (lf 7822284278442500816950) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 134704671522884) (lf 15906676909) (lf 15906676909))) (node (node (lf 29138736029701) (lf 94567328596012) (lf 999907981276201030) (lf 29138736029701)) (node (lf 132503030833297) (lf 954848888547131420) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 1144034160575987770) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 7305658325498614562824) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 119852807700491) (lf 130856380121192) (lf 14564139161)) (node (lf 16711622809) (lf 7084369473998944649260) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 9371972922318135263308) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 855785094336987158) (lf 4630618117)) (node (lf 15235113123) (lf 6346382606463792283672) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 8412634130898297126964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 1103472078591655956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 774702708119928856) (lf 7305793449980110340134) (lf 1187975)) (node (lf 97318390292645) (lf 981868287690981400) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 8265123229802647207990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735727) (lf 6124949611188743929864) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626117) (lf 98959939239947) (lf 7305793463174249873470) (lf 99516339626117)) (node (lf 1482805) (lf 9371810766343270563868) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 7822338327135587500096) (lf 121510599237829) (lf 121510599237829)) (node (lf 1144050661371723958) (lf 891813890416492552) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 981871590588432522) (lf 1026926277485690944) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1117012562409111638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 891813890684928012) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3375461) (lf 891795196571336726) (lf 188423)) (node (lf 12148056197) (lf 9150359763266782461976) (lf 12148056197) (lf 12148056197)) (node (lf 5436399625) (lf 1035926877187522612) (lf 5436399625) (lf 5436399625)) (node (lf 1108016365720617126) (lf 134702523777060) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473613) (lf 1035911484024225803) (lf 855777394668585002) (lf 3288473613)) (node (lf 3154468903) (lf 774704901707366428) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 918839882200645690) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792259289136) (lf 5682272789415183171592) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 84023517438318590189256710) (lf 1026919677798285323) (lf 972886384317087812) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 1008892084881113116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038389123694614) (lf 1026926274868330560) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826438225983) (lf 7674728314962298044424) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596059) (lf 1080980468130512980) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833759) (lf 981879282807259180) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144036915530023070) (lf 9150593986731289870426) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326247) (lf 118756651892748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 221195) (lf 3375473) (lf 101165405372442) (lf 221195)) (node (lf 15503646887) (lf 7084369463003828371480) (lf 15503646887) (lf 15503646887)) (node (lf 120410282221763) (lf 9371972909123995729972) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878251) (lf 1103490771766001706) (lf 16040878251) (lf 16040878251))) (node (node (lf 1543675923) (lf 954848892238331932) (lf 882809992917844030) (lf 1543675923)) (node (lf 1450033) (lf 8043591149838238384156) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1117004865827602490) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 7010456377123196321800) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 1008906381149601846) (lf 972891882009526342) (lf 84122774184073)) (node (lf 101717107974297) (lf 9372026939125384740892) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224209946) (lf 9150666030031676768320) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3482023) (lf 999917873659625480) (lf 3482023) (lf 3482023))) (node (node (lf 15100797085) (lf 1035947767908483083) (lf 15100797085) (lf 15100797085)) (node (lf 4765294659) (lf 819754093999734836) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764496) (lf 9371981942711529554020) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309887) (lf 936849887495585812) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p36393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74015844ea62717f428b53118bf21d6a987c1ed0be60872986c5f3043d11560358454a61703e428b53098be64c1e0f685dca60b481c2ee53038d2a0b3a980c6b10ee54bfe07c85148fff213c3ff48239002208a3dfc8a30f7d1f7603e80df057a00f404a477980221de43ee52fd810e07cc97452fb8056005c21e52f983d203623f1c7e30555472e02691caa5ef13bc33052f581be497a138c06104e14bce1d68b1aa5e303c403cc06500f14bbe335921aa5db03ec27180d8a5d706140b452e981f64b9e27280d8a5cb4a4c04c52e3961a0f0c58d52e18622036296fc7c110111e6e1c38370817702ec40d879aa5bb100c23c47ed8fda02ea930c2df24c14b6e404881b914a206a96cc08905d6036296bc0f701b14b5607b821ca5a701a417680d8a59b077403f92cca5a3091c1d88300a59f0d6c93552cd82060d6c93b52cb86ae0faa964c03301314b1e28680d8a58b03ac06c47a38f4602ea3ccc7990175498e9318270911b229c44686fca507017494152c38f161faa941c03700e549ae02e9283109e1f74137800d000649aa941c05d0f1a1ecc94147ed8fda09ca960c75f07a11f9642787e4a57f019c0fb816aa57b08c4167481190022042949d29301754aee3cd80baa4e30e9405d927103514ae617886e8a56f1e2c3c942a7874a0a9a95ac5210b5a15f2959c2ef07cd4ac604082a68ff7229c3fd52af8fca213c3cb4779909e1de2927c51f249d1e063c08834a55b14642f252ab8e3e1d12421c8a71085226644d88988f431e8405d520b907e2174459482f914e20ba3f0c7e124160c02954c38107f54a9e1428370a54b142c37652758e5216cc3b251bf8cca46fa924c0eb24e922a645588a924914a3627380d8a4df03a494652578182031c92b47e3817649bc3f152a383f20362950c22d0c7e09d23ecc8930fb11e2e449878aa537018494d527780be02ec93b8160a53f03e42fe8222a53b03541f5527d8fc649f4182529b806a01ca3c8c8a50f21497692e8304a53346bc42f52978c3e49a637e926910bd4a5645287e28fdb1fb43ec528980c24a22949c79911461e3a948c5fd0a254a3e06f82bd06094a360428047014d4a2e023804903ad1e763ce80ba9017224c4055289845a09c2933c04700ce499a943c4030aa61122942c0d9004605aa902c04924094a0e039800102b90c1e18380baa5030254180927f8f2249f645287e8a4f7022c93cc4e101b11e7e3cf80ba8f5f224c3d752778f5e1fb6449879c8f3f1e7c900815c860f1e84183877b8ef61fb293ac085039e495a3d5c8a30f55496e03980bb24b61e1a3e2c8790f8949ce0ed815c8fab228c3ea47c1914a1f02938c7c124df22943cd526d85de1f6e1fb83e68377021c0dd47b18f6221e43ed526b82ba01cc3d588a30f0d1e9e45287a6a4d322ac4455267830a01e2932c77b0fb9498e3ee80bb0ef61e82930c22d04dd497e180925d81761f9c92dc8a30f3149660f583eaa4af013c05348858182030c1f5477f8efe221292ac0e900f146c68d88742a4a7098490841bf810e06fa8dac71f23690f9627785fe87c70f9406983e28ff31adc3b747838a0219d490c423b8f061fe211cc23904761c4a928c7330e9f1c541cd874ea49f14cc926c8350e8e1e063c0889e8f0b1e14454524b8e4219b43a152498e3e1d923f7c8a70fdd490e38d92428f0b1e1444a8746a48f1cdc38a83850e9d491639684470aad490e199834ea483035c2ee523f978e0ea45d9523d8e2a1d3a3a6c7150e9948ee38f8746a47320c429952378e561d923f9c8ab0fe548d62f19233905e229c42a5231888e4622917c15b06bd48b638a839b0ea1223e44786fc9063226c418522b8e661dba3ddc7810f75210645588408efb1df43fb835ea453155c913c82d107322ac41c52258e62488e0ad8558a4430bd4158521f8e0e1c042b0874ca43b1a4c2cc8483097d486e3b086db115222ac43f52198e86485e2f185199132226c42b45118a22031428c52158a3a14c2909c017005610e28ecc40d23b1484638d838d0699483e7bc845d1ed5483618287d52417228c3f35209818203142eb47fd91461ff2903c0c501aa0872226c06b0899481603280f1031e01e2901c80d240321e43d84235819603440174233846608d438951ff80d613a422651fd8e6617528fdc34b028d47ae03280f923d547e607881e9030a086a8fbc4f301b147d62cf84c4a3e713948f8c1ed0bad179e2d885e6a3df03c40f48185043947b6078806523d7067403c51e9832615ca8f3c105029108962cf84c8843f0894060821ea3cb1a843ad47538e2a1d4a8f1c7150e661d428f0c5f523bf139428b51dd81ee0ca28edc2f10d9d476604584e90915475e2fd875aa3ab17bc3ad51d38e36098431851c98116101c8e451d189c617660358405089d17562ec80d50ba9473e2718516a39b07b42fa84e50bb5472e03280f500f1472625184e10915471e271844ca38b09a412b802ea3871c0c8e0c5a70eb508de11b82b0a37f1d1430f91bd912e21864538860a377167c3ad51b98e221c240f781f106e546de32991a8a36b1d148d9c763236322548d7c8ab11510e2e38487030716159c3a851ad8e4a1d1a59dcb3b07520ed45954b3b96760ebc67651ab8a4a149c01751a9846e0bcc14151a78b5a14842bd51a389f6468a8d2c4fd0a02365a8d1c44708d5) (ReplayFast.packedGroup 6 0x4f7e4b283ab13514f6e03f808300fa4f6c48985a50b36169c4ee89ff13a24f1c423882927bb13ec24e53dba7b60ed44e153db93524f5403f808300fa0eb41d78931122616942cd85a713ba27fc4e893c7108e20a49eb849d144e13d435893d9863a1bb29e8ca270d364f429ebc08300fa4f2a9eac69527a14f4e35093d192624f3e1d689a8a79b0c541fd53cb89fe12729e4c8990e8d4f1e28f8580a58b0184407880b24ca1e740048270a10b021496250558b321642818c053015140be81781db20a940be818902f03c64212818c1e103ba0794818538781f24e1a82ac1df03ba4152973c1ed01f24b9a901c05f0aa621f49018160a78b183434253c381be124c01f8098a783011c05453bf83de04340db53bd8d42131a9ddc113036d1ea60f0835b02b9107608381e7038e06da154c6910839092e0db81bb022a162a094c2b504560aa2008c7a90fa200441258128a75f4ebc92481cf009e0b1c162821f26f61c648eb53b983d6088a1b0c16d06c2471a9dbc1f502d54ed62fb875aa7671b9428b53258c2a4c928c7c5750bad45f627285dca2f345f426884db22f145f68c784cf22f91926324864f0e254ec63718328a75f0fe407b9249039e013c16382c501524dec9d6c5a327571c643ad53a98b4a1d6a1b4c1eb04350d861b08369274f10442078712a4e3020417092708fc7020417083a50fc549f60e9875aa3f349f48fc53a58d7a1db29d1c51f0af54e86199834ca73f1e1c2688798a73b10148e3539b830e086a9ccc6930d154e5e363876c87e70fcc1f053958c0e18a29c9c68f27231ac434452f980ce4be29c7c48d012d1b9e373875aa71b03740198072a717035c289538981ee144c28a86e723ad4e1e2fa8220a70b07e41f053838d321d6a9c0c3a503ba06a29bfc69b05a14ba617781f925d147de0fc91f6a6fb03cc03c537b82920544084834ca6f31b3c9bbc60d0d154dd635980d8a6e704140b8537180b210e29b7c02b08991e9627987a4a6db13bc22a536b85b218dc36a86a8a3ef0bf48fb536989de114a20ec6070d15092e20e824aa6cf183432e53658d1e1a2a9b1c10502d54d86202935189de11323d2c76b26a104963d281249fab3f5431c8fd8a6bf061c0b7535d89c6144a9adc40508994d662028438a6af00b421d53558e2a1d6a906c2d90c6e1b5490682708f4b1eac3d253538aa605829a8c2fd0d9d4d3e0978251005d4d360fc85d6a66f4cdc1f0534b8d16181c30a826aa6930d5c1f053478eba0f8a9a2c365268707d40b742c985921d6a9a0c5a30eb54cfe119826aa67b13c42ec533b8e361c541d05339809601e299bc2fd0ed94cd62718454a6671a54166533185fa4cbe27880d8a4fb088c2d081d685530b5c93e82a8a5db1a4c3ad52e5907e1bf23c5c78b00e54b7607784b501554b36202843c8fc30adc16b80811146000c3f052c981f20872950c59f04414a1e20584090e254a0642d85e2a4c70b64455c0df007a0af445148a781f2144a452c0df05b200f411482bd04de1f5c3ea87910fce025418081c107da47e21bbc7d904dd0dbe1b7870b06ed1f8616b87e0914701f4940489b80fa4b92449c06124c51fb603087ec9123012403c42a781020a9a447c08325b9222e17292cc910f018c950487d89ae4a1a43dc06b25d921e603e92c880e7017403941a980fe06a2137c06104dd026603e80988553020415441ab80fe06aa0d7c07f035d025603e809488eb020c23a444980c611220d6c07f035909d6030827484e70184139416180be05820afc05f02bd057602f815c88e7020c2394477810611da04bc07d012d21d627f8496855702041554479810611e2436c89b111d218e44d886c907b226c41e47f791361fda3dcc89b0f71217644d8862904b229c41247cb914e1f2a008c89300211f4644987d08f53224c3d4479991461e6240cc8a310e9201e4518818900b201c40247f1900e1fc23dec8070f79216e42e885a90932174424483f90ba20fa41ac85d106920ae42e882a902f217440b486f910e21ba414c88710512056443881490cb221c432477791561dda434c8ab10d12006400887c90e72004439485190022142427c84f10f51f4e42787d2909b21e44264775914a1dd23e7c8a50f9d1bf644886fc8eef222c37e40118eee00423bac77500210f3e1d281dd05c20f3a930c06124c149ce081805f24e548860449220a38f01ac8e351cf81ea473a8f0c0f923c1122e045848a815f021405740ab810a02aa315c7170c550d4638d835086a71c6c1a951b780d246da141c06905050ac604482b0846f022411b45498e3215220b4c06702d105c603381708153021405440a7810a029a056c085015905ae033816a8c531c5c31446318e2e18c2316c7170c5918be38b862e8a9f1c642a7454b8e32152a2a3c7190a8d153638c854c869f1c6c1a743558e360d521a6c71b06991d4638a87508373021c0dc41b7810e06da0dec08703791146035845088a701ac229532d8e6a1d328ffc40d23fd4cae02691eca35301a48d447e18fc20aa2994c69d0eb5499e07592668303060499153278c12105a992c613005d4c8e082816d80ce05b294dc0e325354c8634786f0a63f1d6c34e838d04d54c760f4816f80ce05ba975c06703d24baa98dc6a105994c6635084bea3e717d48f9531782e64956023806524a94c562fe821e889f)) (q (ReplayFast.packedGroup 6 0x4e1c2fa851303824e3aa1bc08905ea0362a1ac113037d50ce02c802ea86308ac15c92b0a85f183c39e8712a85b49fc182444189d21102a15c1f105ea0f82a0ec5e310aa215c41788990a7214cc22c86f50e85504e0e8875aa8170bbc1f553fd89e6476a9fdc397069d4fde8d78760a7eb0ec461053f398420edc5dd5297873a4a5a9f3c39d27c715943a953e1963e0ed467053db8c06187a9eac51d0a654f3e434885ea52f159c3a94a338c064a5a516c5b324ea289e2f28a1b90b622ca506c831115d20de41b87bd02ed27fe1cd875293db0e5c4eec135069d274612c834c935304f41c7834e926316743ad438b8b3a151a0a8c107036d052e0a88017029507169f181c5071521263868628838b24c44ff93db146601fc04181c513a228320e2c93113fe4fd40e28a2d27b628cc03f8083143628342b089ed13ba1ca42dc93c7109222cc3b283c11351286e9ed8a3300fe020c4e8c5b10afe210c42a85e492cb148c2a349318b364f5246fc5610b051266347875a8883103422a438ba7b628cc03f808300fa1104506838b093227742d1859713a2237c4ff438b88824f3c498838b038a28b438a875b0d421a7c34d89d10a22286c513842109fa45aa220d3f70882071451689138e2a5032220c59d093227721c5c441122627741c58545279e24c435093e0922711049e789310d4212649f048478d2e1bc2220c38b088215140e28a2d0e2a211ca068930908f0eec1db891302862592220c9d10832020c03e884713b910de21b801b08814f962548510a7a712bc220519381de02aa7eec053095e260e203843887170e2c4ee8499038a28b438a89830eb5270e387862e93070e2c4ee808300fa4f4c4e8841f108f270c24f4499893228349f3859f108a2744418841f1305126603f808300fa211c9e389ff0b32274427d841f0932270e4138831130748544f64847810601f44238829130627fc2cc89d109f6107c24c4983908a20c43ac81c5145a147c29884190846286c31487070e990e2e9ed8a3300fe020c03e858313fe0e2c2d1859d13a2283446fc4fb0afe211c414849c8717160c4ff93db1466020c03e854f0a92146c9f989ed108a212442187290b7220f445988550ab21d941c58a0d0baa178c8c98fdd09f612bc4e8438b8e1207145168751038a28b41c588df02b60e244c1438b838a28b49ed8a3307160e744e18982a7bb16c42f245838b2e148c2a441c5838a225ca0541c5838a1a3c421807f0106160c50693e70eb61c64a0e93e48b07071434793e1108620949ed8a3300fe020c2c141c5908620949ed8a3300fe020c0e293e7141a160e9ee9412838b4ff450d8a270cde210c4128861038a4f6c519871f010601f42c18a0d27f627749f9854d083221d430e874313a2180444e86930efe140436d86a30d0a12bc2518fdaa7f74ff450d866f108620949ed8a330e3e01fc04193c727ae1d0c4ff89d1113e216ca13841927f64872a13c82f10c2187437b85308b074ff450d8a27104a0714041807d0b062744a1389dd2853109424f542790862094041807d27e6153420c84fd0935160e9fe8a1b144e19bc4218861038a4f6c519807f01061a4ca1389dd27e6153420c861d13da180437b858313fe120c34586850b160bdc2e386ce8b0716e42c15427a7fa286c21189ed0a3a20bc29854238a4615329fec6912816225c42193fd141a4f9ca10c7170eb54ff6a058897108620940e2942113ba508c9fe841f13a14ff6a1184190106502c44b884300fe0714412942113ba4f1c4ff8691113e216c2cc93cf12624f8c05293fca84b0e3c1aa54238106502c44b884300fe0714412942113ba4f1c4ff8691112a46bc41793db146614c428d942313a24f7e2cc871f0c0e120c2c593df0d09508ea058897104a020c03e849ea8434f6c519807f010601f49f9857f13fe165c2a68419085e274427d8498a83f0c8c375541984c20d529efc6a30b561d829e8c42f0c5d07169f193df038a27fc08c8143247227720e2c1c528324f420e2c1c5141a50764d4859507562594a0dc71b0eb55066a0c882b010601f434986910d2a274450d8931093e0eec1db8425122625940a189dca8334f6c519871f113e1a4450d866f0e895056303868493870f0c4e153e98b324fa2a05d3db247628caa04c82f0b661f2e42a85e2838b07149ed8a330e3e17ac28c8746838b4f6c519871f28161d0c44b940913ba1f2c08c807f00fa0714489814327bd502e9ed8a3328165052a0bc60b005d505627a93db14661c7c3a38895235e1d8435186d3144e1a3c374541393fe15fe2d8857ea7e701fc041851b0a464fcaa04c119247250244ff5411913e1d1a91cc07f01064f1c28f92391089502608c9408a81f1c6ca06c6950eb550269ed8a330e3e502427a882f0a721064a06921d13a1503620c84ff084a289c50d86972729502e2d989eca813225c3a354078b32501638b9328a807215442b882f113214cc37a8746a803182c304802ea7ff14c420c93fd89924fee27a85eaa7f3148c2c553f792620eec1d9891327eb08444e153dba7b628349ea85a127c54fce2c089fe8d7f1afc06c53f1841e07fc06c53ef82860d4a9f6c1370a914fae130834ca7d3120c2c553e780fe020c2ca859d27cb27fc9e389dca7bb020c03e859927ba27429f1c913075e26a29edd3db27ab4f549f0c75b0e36) (q (ReplayFast.packedGroup 6 0x159491e870b0e3a1cd44fb84471416276c2f18855105e08240c993d512224fec091896293ef033406885dd00d227dc4f289eb0bc6214c8d787610c7e18d4868550f80d6447a463d2810ec92316a8480d1019a2364474950f2a2623142ee88c7077a5452463d107078e231aa8ad23725034a0445955138e6e48f2a87c74b2a1d5446a88875aaa1f0e543a7950eaa23004c00f869d0d4209aaa87c8cd11830ec44605509a9fe1ccc3a79508aa1b1a649a0550b80d601a435b865eaa13033405f8222aa0f53f421e550589621d6a477d4fd11b522e647788b8aa07166c3ad550191ba111c46a49c38d3e099c4e1834ca9ff1ccc4bfc39f247925ee4bf897b29ee25e2a7ec06b00d253ee302865c8f97530c3e554f98e5a4b9492254f78a3a49142f194f59072214a913c51d29e6489c91254f382424f52a78c2d9112553be11494ed85ce09c2a75c4f108a953a6306868ca9cf1b0ca72c60d0cad538e203848aa9c303dc1fb8221043617cc0d041a98e761dba000c3a5056e53840d48001001a4abaa70c7c70f8a1f943ca82a700060252a6fc577035d4abe16b92aea9bb076c0818160a9b7105438954d9817e02f42038057005d05f60be816aa9af0b7c13a54d5822205c2525c1cd02a1252638d91e491f723ec4a48a4b02422d4a4a4c11b02462ad247dca731606047462748b99172234409188c091df2524477812111f5252608e811b12914a160339284a9a7225c430861ca9a31adca67c7390ed9533637c8342a9970dfc92154c98e760f5c3b854c7884219cc30e54c583d650daa61c6712983108ca1354bf8906131aa5ec82b10cd260e315862900b2260aa5dc33702660d4aa5cc5b10af552de35080a5059d52d62b18582a6ef022c0449376a9630fec17f86dca9473c64854845b2155220e42e8882a93b528c47554999fc223aa7f2c08501121a7c13382d09fc30214044831504b20b2a493c25906a9248e2b2875091d723ac49389b512ea1c943a3891f077623e410889a3113e216c7f0892313393f8610885e5134524a686e8fc9056e439a493c7f1124b41f491e49238b5616b481d89a091db20e42ac48eb8fe251eca5888eb0422248c1d6892711da41f43a848ed91da022c0118015010e15842b38149124a22fc28e811d02b652647f08fe50b5615dc2fc858f125141f606580c90116022438387350e6625324fcc11d27a9248e491949691d7248c47594968ff31ce43fc48eb91d627e24fdc4fd0db527e61d6892693cf0fac1fd49e393c6279c2d889f891d71fc4a4e88eb0b5640ec50b89faa077022c043859b0b1d23aea4e87f1296223ac50bc733247923ae3f8947b0196032406383eb0bba08244754a058e6a48f2475c089010e41f488383c7074a23ac0ad903a93f7285c4fd85b31409285e2d685b9142d52761d6949ca967032c063808b010e1c2439985dd0b2552c61d6891a92470eb449154958b3e5252a56d1af0ec5529604580890552021401380150d2652929c8c68f272152ae37e88350a6152a634b875aa94f169c262502d86461bc24a6c68b0d1a1a3c36749238fe2246c816892512465272495c5951299248e39282111256248c28f94a70b3624a2491c08b010a021c3a38897113e20bc42d85330a6204642f581d70b4e248c24a848f1f8140b648d87f128f652aca5688d31252021c45f94a911da069481694af82b6249aa54c085010e075c0a194a8a95b52ac0428087075e23b409b81d6a9571694a4ec3af11d91fc6a4e87f129460e34a54c3ab1231529e04580870a36147c2c88928a92b1a64a4a54a5887a131aa51c315293f02140449302a8fb19d43a2547784ba0b2a3f8d49d123e0e6ca3e89750fe251dc47c5493810a022418e9490a8ef0e34a3b47f1a926090ca4f81190696250419683430fe2528645091aca93f0214044808703ae0fe43ac82cea93b0eb41c683b71281526e355884f0f41423e1e391b49f730ae415a8fb89f573eac15b908ea92b022c042850b0989253604580870b92163a47fc725249d23ce28f853291a7022c0438597292922f645e88f31186048c46948f3823a046c4a648bd917a23cc09088fea45f1cc4917547da8fa26d2a4cc73102b604742ac92270a65525e1d68938a8fb0e34a3e54958a461642a49c08501120fe416554918d360b3aa47c8650c3952360c383faa917522c4c583c112ed522e1df83c713955226044808529114e4604580892721522618a82cea90f096416854858e4a52123bec77d115d520ea41835ea90b0d7c3a3948384762282a40c517098951fe1d489c8a8fb0eac4b7547b8046031c0b854798d621bb2a3bc3b9128151d6800907b03863f1211ec23d047e1c4aa39c08105ae1e8296dc4d50806112496d8478a8e3020c26b8798a8df0b940f2879ca8db08a4123546b871e51a609c8354a8cf1c9c3b1546581ee518e0f580d8a8c303dca2fc1ed01b1517688884652255516e2788452a8b30bac15f945784620ac2a2ac1eb05de0fdc1f050e987f20fd487454539ae20ecc5f348a991522252a28c66f289f188c8ded1bd0e8951368d4829ca8971b74a24c77f1139511e07c80eb1f35511636b8128a88700cc2488096a88315dc23952af856e4aba958c05502994abe04a92af256150fe3298282a87b076c08181a8a87724841d889188f171e2c3c95439a56e02529c7c0dd0066) (ReplayFast.packedGroup 6 0x1194aa14edb8cbe28ac460806b00ca54a479f4a2b80d601947b58a0701a2033405f806b230a457c232917f0a26168ca9b8546940f049c4608a130cbe01ac76d8f13140e13d4460806b00ca15a45154f13824e230478985691182284c0359187219619b45054f13824e197c4608a131db601ac503c543085e281c33991869db7034405f85130042004c21c854300d60194515cf6b11df54fc8bf465f80d6019432f8ed511de406450cc469203d23be32f812700d6407406880cd017e407c80d85f11182284c28b866d2a2e282a32fc0d1017e197c22f845b08c243848149025202e40ac2f8952c8cbf019476d865f11de23042b88ed891df01942f98ed88cbf0194767819f1db1049e06880cd017e01942f081270cbe23044778ed71db63b6428b85130ad2175c2d185230a9a10bc03280691d9a01ac76a8edd2a5618e450c8a2a91df1784460865f024e01ac03288ef1ed23cfc51895531ed523be093865f2a8a23bca0e88c100ca3c4ca9785730a824d04877555588b23d7a9a0ca3127553c4e06880bf00ca00747bc8e251e26144c518834b26824ac2a0ec8ef1182197c03285711e8923be32f8065283a23bc7a4541d8cbe049c46080d1017e01a403281991ef23dfc79295550a2e144c22c86391ec254ac515941d143210bc4ed55558cbe01947c048ef80ca197c7a288c108b20c1479e48dd91ca1d1c92587490e3a237433988eeaa8b197caa255498c0a18aaaa2d5491462034405f8513048601a4032829f11825514aa9c1990ae61c648014a198cda19cc50c554580ca5514aa8ce250eb5551600e80130b46169caa2954f803a004c0a681492a9b1c6c8e0554b902e227aaa4c12700ca3de403281271e862304a9790ef9ebe11647be50c18332033405f80692182538410e83f9039e43bc1f681c124c63f3aaa3c81b0fad550606880bf232e4674a9585168f1b1e34460952f033215cc38c85412a8e116caa0916eaa8f23042b9871900d6550e8c1954194621d6a3c6c46708c21e32865c0d1019a02fc035918522fe545c28b478d81a202fc03590ca8cbf197c3c6812701a202fc03595412a86119c865d0cb1d4a457ca96917ea1972304035952f03323a6c8ae90cb0ae555161c9814eaa8701ac8c18a311d4e23048c38199200615caaa0c65f0f1a049c46080d1017e116c230954122e63a848b781990a2628c49a08572aa8323043c6865f2a5e118406880bf024e465c28984b114623acc3ad465f824e034405f865f08b611848709025202e54b62898a312a0954ae06880cd2a2f542c2ee465f824e034405f806b2032391c80f85131462119ca8290108cb7197c383865aa9c3033405f952aa1c3008400987190e2e10f4722478d80d61e347fd846120091e3687081930f19438609380d1017e01ac74a911d2256116c2898a312a0a44423c6c8c100d61e342b950d7a23a118489a47a78ad21e362a1852f8a5e119c22d91208a5f442c23091148a07116c88744af8dce0a82093c8c100d60194a9695171e7e434488e81271ff60c162a18568824f545c035952d00ca3cfc88e90d1223e019c8218069215613dc27d85030a022304066811902ea00d407f95410f0e1e243c687ab0f221e9c3bd87a92202435c7df830529c20704093852f0ad10c16033806b208601a485580bf00b6004c87082d9060a0acc05580a7095e4464041879903b6072483a50d780ca01ac79f803502320334033801f012e21e40e082b32442538486b82b721c15506032806b1e7e00d4033904302ea01caa9cc4bd0eb5545ea9695392a2e067c234806b230d545eaa0953908ca11a4a9688c101a2033403580670ae2545c82e901b0bae05d42c188e511aa23443a4878124295506a9c84692a5a230403581910ae2461aa9fc469230d54f638f8760aa77120c3425539aa5a01940358f6b033e01aca9680651ed623042b844c98d42029426455378a46175aa9ac22929e154ce4608568aa5b117c22e88c100ca54b47a455318042004c34c8697087554be0cc85430ae554b6032845d08be3e040cf8570aa171ce4a85552b833e088aa94c1990ae1549e066801d238206e2a92c5970eb5548e8688f3eaa4301ac0328f3f08ba3d228c6c06b00ca3b7422e8ed4919b0e24a8948c1819a548405f918d11812316035806700ca3bd422e8eea918323141cf9521119a0e54460552187362312a8fc6970c515476301861caa2b1474922550f91b2545427d8699119d434622f8465221523164628065247a4344a87951b88be11747c15519824214e2a8bc06b00ca3dfc22f9184aa2b236428088e2aa130e7c3a953f7877a0de2868c0d1019a43428d0c7330e99434e0328f7e918b23141cd90d2a31b05cc11150d3918a033405f839f04452316462913301a203343a890d18e661772462d50921a22312488d1c11221434606880cd0bb927de0ba9046918b23140b980cd017e27044fb50cb9462400e2a0875a93ef27dc38a80d1017e44b428993411463034405f85170d32144a4fbc8c502e615aa4e0c39b044526067a3904b02ea400a4b1c96321a2432c31a90d292c7258c8c586372319258e31c863f23412316462839f12c525ee9fb885292c71594a898a0512c625ec4c04963aa122814a8980cd01a21774067950f12c60fa488389c10e5e111c4fb49c193820f0c5184963819a542406885dd2a1e)))) (q (q (ReplayFast.packedGroup 6 0x38340cc814c824f049c515806b213a407450385f721823a443ad50c18bee01ac8608e470eb543060cc93aa940f407484e8a0708ce049c4f08a2b00d614bc035901f01a202fc2898199280a400a80eca0708ce1194093901ca13b281c2338465024e28ac03590172305026615e8098a02f17f45184a07824e27840358a07202343bc8ae4a0780d62784093910b1456404406880bf140e144c518806b03323a6c801d0032a9d281e2fe8a2a83231a5c3028628824f118422f845b13c245bc51585fd024e05cc503846108be116c4f08a2b22c2405ca029527218242740c8834b2a21549ea028a3123f706443ad516180d614ba093c9e100d614bc51589e108b611840938199202d049e09389e108b611848b0918d8aa623528b0c06720b1434e1ab87ec940f118422f845b13c228ac06880bf252245ba4f0ca2b01a202fc0108013140e278421c854321a6117c23092912049434e0328021002610e42a1853f21c24634aa98ed69e2714fcaae49e193c228ac789819922c13c4e7898a0723f6118487090d3204947ee03290e11dae434eaa295049e27281c032845f08ba3b7250cc9f12a621d6a503c06b00ca281c789901914323b5284fc22904dd3c4e4f08a2b0042004c78946418d4a1902815c7810e91284e35283c328cd281e5158a070bee284a80dd54b08d5281e06880bf0a2612c450949e1a1c22784aa98a0694275514aae4a07945601ac0328a070a863b3c7fd845f1ffd281e50389e1945601ac29f901b13c2284c7fd501b80ca14fc7678a138326284a4f0c7590042004c515853f087243842cc9527095612c4093806708be411c89290790aa615dc4f04a2ba036434c515806b00ca40047a2911d2056116c888501b9456008400e801323f6167c2d0859d0872427c80d55178e461d1a8fdd0d31456034405f8513096247ec80dc06b00ca3b6480d845b202947ee0c88a2aa1a728ac869953723f6064606680bf03a2064410e51fb803a004c2d0859d213f06440a44a2b945654fcaad95409457049c51595632a2e427c8fd845b08c2557ca979172a3f7558c0359558a32b551476d509f81a202fc289848d00d2019c032805b003a004c84f84611ebe40a487d90cf20d2128c25a80e305b2078c8ca8fdf28e200cc14e878f0f0e025c1a58073038205cc0a3509f81a202fc289848d0a2e1b44035806900ce016c00e8013203643d482e90c91db6038c0f182d9094612d48bd8fd70106135ca38803324ba1e3c3c38097057a01cc0e0909f02e647eaa8bd5172ac701ac0328f6b1c4a3e0422c95531ec15576870875a945701945158ed9145655742309028aabb01ac80d553780d654dcaa1d01b08be4082a9bc0651db128ae0328a2b2a2e3d12a97d54523ad545e03590d6a1a701ac869911d08be44aa9c4c06b00ca556ca9b4a2b9456049a8b8c55313e219d44f94a2b80d628ac87095171d4a3d7e22d846122e528ae2d58a2a93cb154c4f24a2b8eb6034406780cd017e06441fc82230bfe4e24373865f8d420ca2093c65f024e3d7c515954308be116caae952f22e217bc8b5555d9456550c7af955caac308b4449555d88b6557caae955aaabf438474f555d88c2116c3ad954522e5556e230845f232d550e7af8a2b00d623bc0938f5f1456550c03585ef2ab33a948c384672aa6457aaabc63729dd4a2616f9288aaa71d6caa2c0d1017e12cca988514aa8701ac8c2554180d623ba967c1e1259d28ae7af8a2b2a7f01ac0329537a41e3e02a99c8a92555284e0108013142554be01080130a8a167c21c50d380ca3d12515c1271ebe434c51580bf01a214542f780651c4a01ac7b5875b1f0254c422c8f60a83b1a6c3ad4a2b9ebe01ac032941d113728ac7b5444585b208a415e889b013211143c9952d8fb209c2a95c3e11e9d545e0328e24a83b049c7af90d3096643848ea53418d821dba870c02100261c6438b843ca057008400984b10a8a10e27afc1270cbe01ac0328021002640ac7af85f11e8e3db40cc8f8308b243828b0c54328393d7e815865f00ca008400991611ebe3dec7a38457033243868708f629ebf197c093902b22c23d7c03285ed2682115ca8b81990ac6386479e9529a1961d6aa0ed41d2a9d545e03293ab1eca50762a190caa80b0074009871b28094eaea0d801d00264eac0a654058e3205329a0d1612056019432f8f7d1ebf0194010801308ba11647af8f131e854586815865f00d6019401080131ed23cfc0cc916108c643847ad5161a05601940358f6ea057049c815845b08ce119403591610be2462a8b0c06b0be64602815c65f024e17cc81550ef88d2458a865c021002610f434e8438a0570084009902b08be432c0c990e18a86284e21e8a130871432e2fe916ca05701ac010801322c2447c789c543087a10e40cc8a138d3a553a503c021002610f4a0284388f1b1c5c182c69d2381049e32f8a07024e1e344608065060a54a43d3cf4908b23cf23c6c8c100d6117c3c687a6824f281c0938a131417117c2308f132a82282a509c1271182284c032902b141619b47c0502b81a2033405f806b00ca434c2ee8f812a16145c9074f13888e2792515cf6108b23e02503c06b00ca281c51595331ed63b6e8af8467230d28ae503865f00d628ac76d8f1308d21e342974f139db6197c51585410e32281c789501d80d6460a789c06b22c6) (q (ReplayFast.packedGroup 6 0x49c1828175019e14bc40188510aa616fa428c0cf10060c1409381750a5e230447293891182116caaf80d1017e144c518875b00d2234425883f50706430c8a1835b130d200e067880313ca282c1824803819e0c14230845f0f6b1d243d3c89f10b617aa2dfc9f3073e2352182c0cf27120c140328e2500d23c9429780cf024e034405f85bf0a2628c43da83f51eaa1e9c3ad835b07060e3c10485a312f223d4091893a8f6b019406780bf024e0c142df80d10a26234451895508eeb216c40145bf81fe033405f8065003a004c2f085f51efe078c26d855302b223543da820b10a224042df857503723c240e185771d923dd425480a8860b0194712852f019e049c08c80cd017e05cc3ba8f6108ae3de445c8223043617ec2fa854f1efe154c4ea841f0846273418289e8917304643d385fb0a9e22e23d3c0d1019a02fc2898a31238208723bac0cf27120194712954523ae551406880bf0ee914be09380650a5e1e9c46781751e89233e3d3806720911e9e093852f00ca033c03387a71dca393422d845f2082233c4fb47a7824e14bc0ba909d00ca14bc09381751c321e9c467c0d1017e405c2fe8775aa0a144a297c0650a5e1dd43d3d5211e8512ae255875a8f0f158c46a477580ca14bc06787a700ca14bc0348e1901a202fc3c384b10eea12bc28b47758a5e01943ba47878a5e034405f80650a261dd62fe8f448a5f033c06880bf00d6117c230877501ba14bc86b912f1f9212d49484775824e00d403980cf08c2117c06880bf00d61e1c403852f21ae44bc2fe8513091a128c89484d5080611d20acc1e30aa6057a067c06b02b2033c297877502b2049c033806b019e410c0ba803501a2033405f801d224211a488d85fd0a26123425a8fbf01ba01cc3c48791012e07040e181b720e91dd60ac806b21ae033e0ac812700d6270406790f5019e1dd4870812702b2233c4f849e185760922467c06b01a202fc46788ef13c2475c28949f19da6046403588ef1fae3b740ba80e301a2033405f806b00d2016c86489f122f60b6494d83f50f0e1e243c8938f1daa461276ec0210026128c8e4858308713b560f194709da701ac033905c819f1dd4870812702b228ac06748b5819a02fc009821d015217e4a9c44f987ea0f82067c19f1382033c066806b00d213e40ba88b51da60fd4a7085f31daa11a486390f323020b6407181e3269249aa76ac17500d601a402d90cd230643dc8c582d901ca4a6c0f1939e9da713e403580691da643348c190f722960b6407292ce9da701ac0348469218e43cc8a382d901c64b3a27cc06b00ce13e23bac15900d61dd476d8a2b141d22e610b8211071a22e2515c0d1019a02fc0cf90170bfa08748e0851293e3038c035806900ce4174864914905b24b3a4e0c9f10eea27024f8c3f900d6278480b89f1141f40442328467230527c606780bf0042004ca9883290d421a7c21d49e180d6465447749c180d6046406880bf0042004c4e089e111de3b6c2898439087617ec2a4870d052218aa4f0c3f9116d27061fc875b11a3033405f85a72541233e47784b51db522de98894e08eeb01ac8708ea70b87119c74d44f9a0b611a482f43d18e46155c41f941082b301ac03281271e7e05641e844f7810208b43ba43d180d601947b580671dd603fc70f80d1017e233c2e183d11ed2144c51891c087a353841f6806500d6019c77583f51e9e07840348f1f07f23cd416c835b02c21ecc3ff83d10eba233c07384f724ee222c03e8f0303923b1227bc06500d6387c06880cd09a213dc26684f91eda3d9c50785db0b0a12622e1c06500d6019c77580ff1ed6233c2f082110bfa17cc7b48f6d11a222dc4f989c10b863cd47b786730cda19d44f489eb13e20a4430295310c55170e032806b00ce3bac0f184d100d23c7c06780cd00b60b6407392770f460d5c1ad88511e9e170c3ae83e8938301ac03290c11ed5233e0cf806900d6019478f80671dd6033405f930f043608747b683f907ea17f40f18f351e9e3da416c80e706b6134445b927682b301940358f6b00ca01ac4f08f691382019c7758f3f1c3e008400988cf02b605642fc85f31eda1d6c51586a10d3e10ec8774a2b89a201a403580651e3e033c05f8a2b1da60b6417282e71e6a43a49d88f709da73b4c034806b00ca3c7c067805b003e1e743ec926105623cba769c06b00ca02040418f2f0cf63d9a515c0cf017e01ac032801301c2039c7628f3501561a641fc832891a3019403585f91c3e158476948cf945627844e088d10b3a019403589e11ed2387c3ad8693119e13f434788e291a301940358e1f11a2167c769d52921dd28ae032806b033e3cfa503c59f270527864f089c091a3234403580650042004c4678439083e3d6a4f0c06500d617f47b549c180ca01ac79f89c1033e3daa4e0c06500d6033405f8f6b138215c2093c0d1017e01ac0328a2b13c2049c8ae93ab0a2628c4a028a071da6400c76a4ed3940e28c40328edd23f63b4a76eca0701a202fc2898a3100ca116476e90038332400aa02c12713c24276035806521394eae4f0812721df01ac032916121de3d6a8b0d01d1eca115c7be515d824e278451590c180d601948608f5b0bfa43be7b484631edd430603290c10bfa40747b250c18bfa116422b80651ef942763d38f3ea03b1174aaa4a0780ca0074009871b0e32) (ReplayFast.packedGroup 6 0x10542038628a19719a48fd90cb115d4a6e352866923694a4637d8532a4e30ee41d88b3ca4d719bc36e524d96120ed4619520f912e1d22901c605236147ee39386a50ec10afe15082bf053d46c639a8656a00f401c36b8ffe94a7048c0908a52a32b147ca5c48638a62155c22b85e290a32144431518da84e225a8c0c5b12a6545c602c843c90a716e48834841a8ba3d122f4c5e91082214a8b0c4ed0dd945769268538a1ef0ec4677431b86360b4a87ac3b119c143ce60883a9184943be0698222915322a43a350e98b661792870c12327a9435e2119214a19b0c5416950cb91324aaa863c6a528cd43060f380d8a13b0ee4592504187722d9280ec8972555405e44b87429ddf2c6c777501187563452801cc1d075e2c1a7ebc7330ee13efe1d58a448443079c1104fb9862e0b4a7d5cf5f1eeb0ee47b8c3ab16493d7e60b8f39875e2c02794cf151e470eac1dc8b1e9e2b2bec1d78c1096370ec41dc83ab16353c4e38f872518153bbe7778f09876a0ea457a4eef95ee0ebc606400185b6000276ec69327bd3b6e12f934e86c306341b04ed583ba49c23f1c1dd0fc5228e06f88a2819f199406746418e4e1902769c0df255d3b2e7dc8faa9d930184a374e4f83c6480a3f0c0df0fc1393607a889091b31c8c46c48b789ea22da04cc03d013113de03084f69bfb118480e4d2b9ebe3b6a59ac1df29bd2cce2cc94be946300dca364a2b85de5192153c2e1054d221e26a888e85c70b8c443487d80c621f2297c1f30a5d13262d384c89433167ca52417d83d205f2491c39d1245282e33193da93ef0beca1f49f3878648da4f8c1ed270d27ae1c6941890f3037443c49e98d2250524f2c135299508de179823693b7014413549d58312481a4e6c4f313830bdc06c498789fe178a49ac3b107562632496c49d0d2a21761d583b7123920ae34a86911259209e1db8934893b12743498946893b1a5448b868f12d220ac348895f0842020c03e84fd093a209c42e86710576188a415c82b0d1e25a24bcc3ad127d20ae34a8691122e257c1d989431056198c33781c512da24ee39a874e90571a4c4a3869112be108434a891700fa0eec47883b312861a4c4a38083093e20ac44486df09fe08444ad491187ae06a2480c70f0cb923d630386910c5523be388837491d308b4a6b48e587560ea453348e3a7c20ea41d78b3291bb0ea41d78b3491b719bc3348d2a91b314742ad48d587720eec5cc48d18b3a1522467c72d0e461ca470448c595aa2ac42128ab8917319c433586751bf922de22f8a0e916b181432b485190a2483a431cf8110a3556c4774073806601ca401c22905ca09ba3c3c0e927811e165718aeb084a2b922edc5230b1916fe308802e8aab1c7c8d8876080e70374a1c80728a5f13ac2c485da872f0e5c91e44bd8d26184c2408684895b1684a0e44ab845e0a0a222c6a50ec622bc3fb886306ba1be4321404380a6029a008c04300210c160268078819f1c8430194d30e8902fe31f94ec8027019c0678013017e0c142309068860b019c0328ef0817f019c03280130a5e033c05f8e0f14560c1205fc45b088a28ac05f444580ce43847274305918a3bba05fc06708be11848324013819e02fc22d845f08c2004c8b785bf060a14bc51583f98bfa1c6438a8572824f168c2a640bf819e14bc18285bf0026430405f40d1839202a205fc57100ca1c54515916080431a7438b91ba803f147c2984013803e16fc182852f019e049c1fc8175002602fc87080d100ca0084a9895450ae217cc8b88f7a804305d47898013a1c20084009843d0872432c22294fd0e9615ba222c06900ca0344222863914563c8a222c9db023a244205fc74b21c214fc2b088c10aa602fc4f480d10ce22862068c06514563df205fc0d1017e01a4032842f29fa144c4f58f7d0c723c8a1fcc5bf060a033c1fc84450ac212aa222c52f060a0fe43a585bf019e0084009844487f316fc182856f0b7e239400f83f911b21e9c46e44aba31a2302222d5072a010fe61fc801f0b7e0c14067806b00d21e1c21795010aa6155446d865b0ce61a8c3a1889d112a1dfc8d7876111d2542c36d88e287f316fc18280cf00d601a40108013087210ec2b087872a0223942a985550cb653f4351873911d203363c28760803f033c22e845f0b7e0c1400f83f921c2033405f80650042004c10e8445087210ec29f875b0d3e02ac7654445a1c201942d3875b097a3b2a1fcc01f019e117422f90e10b7e0c14297806507f23b2c45a84bd042222da1fcc3050a5e033c22e845f21c216fc0328021002610ec76580bf002622d405582110d3e22da0abc7d704e1007e06785bf060a049c297803b0956111400f85f302ae117422f80651eee546c24885531399055e04684f500b71a4c8fa401f8a7e43840108013003e53841fc875b2a1e12b421d848d0d424c7c070845d08be01a4032805b1e523ce40ab8f14895b038422e845f00d2019402d86271e523ddc79c8f150922055a222c445060a16fc78984aa888b008400984ad06ef1a4421d415784520b6404c84450f26055c1bb44aba1c2432c010808d1006004c25584389007432c0108013087213d406680bf100647d42d3821c900700840098439219613122fdc5f1231d16fe182819f0a5d0c1606793890b7e0c147af80ce8b7f16fc2fd80cf060a116caaf95528b7f))) (q (ReplayFast.packedGroup 6 0x596e1df8a9aac0b581456285b915812b365668ac38b5a2b0ab2ccce1078e327ab2bc3c30782326ab2ac5a126a90426084810b0e2558be38f962eaca7031406a8222a69f0cec1b84207840e4d3ab28c5a72779593e2cd858a865f0cbc1968c948fc708b43f1564789f6591ab26c52b0b1937563908dd4abab1d1495595d4ac972fe41e38c0cac9313ec6215647883e45aab22c25d05a1590e34a96418b421d6ab1fc0232c6558f6253875a99b71c7c3928cdaac7719943378c8087d3030c06083e8ac731014228563785424ce414d4e058cce38129fbc72927ed488e2dc9222ab8357443a15539ab8254e2b1ad61b0699356e28f851d1ab5488e2909222ac6700540a695bcac632fc41228c86ac5f1ca43958cbaac5b03142ef562ba4d2282ab14c51f0a423692b13c5a50a9116fe30785beab1f563c01753f7907246bc29085b90ab21d940a993f6ac4b10a42a656238e52056c4f99621a41615625e0c3b11781587e351876c91531c7c454561d87025542a02d275280a22ba476c8ed1129586e128825f005d58661d88c02ac2f1adca6886eb25d21ba2403c8070f1d585612f8352ac23039c36b82dd24b956ee44b95baa95b20e444a46fd8e620cb437e4c2b841a036243fd4ad10fd16062c08c2a90cf1694b084817902e219ab09ca270ec9584649187092c0d583e2d39598ac1b0edc5f655c187625702a9cd539186125ee4bd85e4ac1716c42d98dbcac131ca43958bfeac0f04dc2b28548ac0b16c42d98abeaa730edc5e547cb8a021f2a997c06b265d14b6016852caa6f54e41d89536aa7354e46165603977a0edc61156018b5a1792ad1c5210b5a568c95a4ed3845a3b4aaffc4fd092d57f619695fb8e5a1474a5555c7ab8e16428d9d1b30e8d57e606a8512abef035c17b95f58bae1dcaaf9c11102d957c639c876eab3b56748d355ef84c218b2af6c13f04d20d4aa04d40924292f7e6ad83b317bd57ae2b58752a46b107c27d9235003d20c64228831003d222642d8888abd3576caf3c05303ad489629085ad24495796385923cabc703142ee55e1883e4852aefc6970c61577620f801ea42f485c3a355db83ae03ac05555d9803200b421c5573809a0a72ab8c2630c6154beab99570984b5444a978c24abaf1404ad544458e561112aeac7211909574e31f94f0a903021404580bd01965202913c5b3244d574638f87250e42335aae7c16b06dd18be30582530c5d17a695a85ad0bd1556eaad8b88ab9b1c943918bfeab970ecc5c155c9971a0ecc61355c789d61772ae2c6750cd6320aae1d5c318da16b463255c38b6616c462c55c1972e0ecc61855bf817a031c11155bd810e02140eb55bb8e8e56e639287231941562e2d2958b0a8d32de3918725196d56de06b85d6a9531c5ca5455b58e4a1e0aad9c287247956c633a8748ab5f16b42f491a6ab5b16e4a9e544ba8964aaaad5c6a50cd21b6aad4c65d0cb2569e278844cab4b16cc2aa4581876e0ec45e241a383461602938c52124e1568e422883d244956860ad839b2095567e2ab959d907a2112acdc04f014d566634c9354ab2f0ec46b55595876235c2ac9c3bb171956461e19274aae355c4619558f8e7a1844389558d8b7216c46e3558b8a9a04dc2b8558989f6178aac3c3b717914ab69568746ab0b23545844aed876e2bb2ac1c60b04a618aaac0c5970a46016402a854caaff1a5c20a557d87360c8c14d557b8d2e1ba29ecc69b27b154be1d98b8aaa5314746df5507aa0e0ec41dc952eaa1f0ee4a875507aa0e54a2a0ad4150e8555e661783b3172955ce1d89572aadf0edc5744c2baade30aaabbc3b717d155d6212942697d70edc5f55573876e2f32ab8c3b3173155be1d98b90aadb30a41d98b8eaad355a4ab5c3b1076e2f3aab4cb9b076630d2ab3c3b11ad1559608e8a7aaac71bfc3808656aabf2e2c1dd8afaaabb0484a70d4e110cd556e1d98c228ec316cc3b0555987762c0a434c8691129555612291bf8c061c848df5553865a1cbc3bb54178c6218ac2199416aaa30c8c1fd52b9a5721bc2431c85b107e20d4394851d0b66218aaa7c73d06e95516069821aaa830ec4581553f864a0362a9cc3b7178d54de1d98b92906f056c41b52e1864a4b82a98c7330ed954be1db8ae0aa532b741d98af6a9971c84a65552789ea1a8c3765521876e2bc2a6dc41329b51f463e88246aa0f0ed4a83551b876e2b92a88c3b1076e2efaa87c3b715d5541e1dd8b86aa0b10e4317550184fe1982a7ec2cd059e1bc412d94ed81de02a2a70c8350a714076a13901ca9bf0ee45ac54d78546534e3c382d2a2c313848b054cb8cca1d12a5fc5b318b952e618c86f0a94b109490a546f84ba0b32a36c51f0a3a36e2a32c94b0756265aa2ed43f11ef0ee41d588f6a87f23c41d7893e91fb0ee447e5439824648e2a0cc4e10bfd00fe01f88a2a82b225c42191a6a4e316e42bd524da4e24932a08c0d507d114662f285190e85501638f93c8a7ff0e041b74e079c0e199c70153e183e20f9a87bc3ab21ed4f7e015801b02994f061d48c14a6234c443a453b18752306a87acc17075230aa879d0f3075643d29d5c3b1273f0eac6724d1f8756347a9c7c3b11acd4e26090924ea70f0c64169534f83f603629a4c5b918b54c7e3798742a623169c44b889f105e216c9ff52cf875e2bfa957c83510cd4a8639c8660882b) (q (ReplayFast.packedGroup 6 0x27449d0835506561c2c19b8b15009e0d74017826d081a1982483cb371212241c1de83c707920f2c58a838129621a945b5827f0532499c1b754b1912a46bc44e877f0db654f4b99926a9ee309647b843cd83ca0f34b994f719ee22c0294cc32324222dbc38f9097112a46bc37586a30ec60ef419183fb07022c548478b24a4232dbc38f9097112a46bc9088b690cde2db419186eb0d461d8c1de8b25078e4aa458a5211ad120974130973f15d1425eb9d8ae9253252c45b6909716de4aacba3866f16d655245b4509792760e6c91e8b6b0e161c1c908862b16022da41228663212d52c694c968916d20c8cb9d94b10cce19cc5b5893b16dd52c657492ab16de0e6cb9c82a324de5b7294cd73b15d25cf45b5929916da52c45b794cb2e8952c6191824315d25d04ba25299ae7a2dac121973b15d21a94ba38b6f07365d0c5b4866314164a6443083bd110252c2ba4c3ab16015d1e33492aaae7b5cec574973d2e8b2da4ba1c2612e7f0edc580573d92765cf2b9dc3152e762da4b9f82432e825cf6b9e8b6eae83242c009893b07362dac1fd83bd03d64a645b686f10dd60bf4b825299a18e4a64505573f862a0b34b9f973916dd5cfeb9d8b692e7b19cc955573b862a0974166973916de4aac31586050cda2daab9cc93b0736491c8d4829aae6f0dec921573586f64e82b99c0e709a2497ab98c0592d755cbe31f8637224114de430882f0c460d0429b477d8e561df491b527983ce021c07c9278ae5b079c0db47db83d61f6ab95c08905e6036211fc2b1047e1a129a9c1e326a55ca63038686ae4f1ac437557258d621a1a2edc5970bb5478e2b291e2902720bc4095723a1620d6c88257218e8215c2b8fc7290efa49d2b8ec4710d094fb62d293ecae3714742ab571988b645baa24d4490e895c5e387870706e95c5635889e8ae271a6c18e86eaad5f5bac387837890070bfc1fd477984521de440151798b5645e2b28c68f2d5d59360529650ac0f1694b0355718d2e55c29e8c69d27a1026606f809896671a4c59949658b3659323cfc59712c905f6082817c8987017c3cf44c189861d6426049edad0227b2b88c31904b20a8ab87c7190ade3a52366c7390d9a1dbab86c6a30db55c2e02b8438ae1305c4b83c337069d5c1607c928cae070864b7e46bf8ac6234235ec6bd0d7d5c06b7e876f0ee20fecb7fc2f128c15bf61ed83d901b15bee8008f4502ea4122931c5b1246d0c6e04e831aa12b439484a8fc524c642c2305c0130c155b9e009802ea33b021404584c69a57021c0458590913734ac44d4f7fa33a46142308f7e826f5b9c09b56f982c60dd2b7bc29710a15bd6384870b022d5b9e2d394a8826f1a5c09b825d2d13181c31556698e7a09fcad440e981d202aaabfc609085a18a2000c0df00010c460099668826f04dc34b87172c8104de34b950506225b9c09b85a50d2e181c314862b085a10d4129957f002659a401785432d115b9e10896e6ad4b1c3c3838372848309dc120431186220c94a8286970c0e18a4315843504a655fcb5284870026234c2d296bb01b207b4b2656f3818e1772b78c6510e255bbe1e08a7caa0b1a5c30389832a095bb62708512add71cf432e56e986465b9e106967eace310d4b3841378b4a56f409b95beadcb030c87756a783ce06fa6efc057029936feac68dbf1bbd3756b538d82919f233c6ea569d989a007c633519584d25a72418c831232950be199942eadc71ad4b6386ecadc31ad434356df87522e12b6ed0971f920ae486e54b5826e52d2b6dc4471bb55b6621685250a995abe3578686aaff5a94b57957f04625acab6bc2372d955416b529504adab436c87282b71f89445e87f91130ebe445ab5dc08b2d755b4e1e183c117395b4609a8222ad9f0efc60556cd8e1256a2b65d1ff0cb559360d9964cad9317742c756c785d60bc434356c585d60ac2afcc0c12bf15b0e84a8fc5057a43920f7c1ef02d55b0602c8628ad7f07bc0868168ad7b07c40df56bb880e00bab5cc40722c2122aa82d50513d15ade1db83ab17615ad61d683ab1735541634b86072d0a00640169504ad67035c15856b181fe057ab57c6070d2e1a1c34586b32aff55fc24556ad863a0b4a8bcc4d722f15aae209848a845f15342a787090e22149c8d58563045e4ede1ba93b706e158b6060962cad53142c8c956a79a7a0efc66e56a58c0e1a5c4f4868b04625a12b14c48913d154a6b1495291b4d5a8e0d8858cacff1bc4b3f86eaa9071c7ca41923aad430eb41d98cf0ad3b4714b40969cacef1cf4b3e8712acaf595cb3b569f85da1962b4ec12f069d5a6e69396998b663452b4bc4052d015a5634b968513d15a4e291964ead230dd4b47c1110e255a3606180c107cd5a2e22e84691e7d5a260d995daad0f18ac387834cad0b1a2c35a82b08c1718ac38786090c160d4cb41c12f005d5a0619a8337005d59c62169670acfb0ce4b3e52dd80a64b72b3fc4e70a2559f619d802eacf7139428956798e3e46ca066c71f01991bd637a8530ace3050cb38567799de0f1c655567589f617aa6dfc5b31b7d59ce67883ab186959c6a5d8353066a00bab37c531003e14746db566d82860d52b35c5210b724912b34c5a5235600bc0988548accf075c0fd81beaccb16ac2aa56639a1a0eac62b54a7814a529ab30c13506a9597e1e083c31925597653785b914d9) (ReplayFast.packedGroup 6 0x91e39a83891d8908ae06580c9018e02f4781822b0e7a09fc1c396eb0e1e4a141bc422b9e06238451e8633117e262450189c9078608ac1d8896e8457022c7a8840309aa022479680851d86262419f839328f6239c773815b0892202440787cf24ca4a2478d828705163c34765803d0456091a781c8e1147a3c0c39e8ec49e0726247818eeb13913c0e1e18f3a9dd74f344754ec584fe1974387837094070e043f849cf8be210f46fe49858be2477a48dc089010e3be47718f3310fa4b7c59a48e18e721834bd248bf91c222fc79f891b0eb24dda48dc985139e1ce4a72876b1235273e4c289cf1a56032c06385de939f032406387090e1a539432e891b0ed60d8c1f54985810e3c0c04589849237021c78180891e5e3d3c1d289b4917f1cd491e80891e5e021449d839f072a0e244e7828b050e246c79a82cb1e1e0ad445f49cf8c66021c78180891e5e03240638015004a3c7c11692890fae4a545018f0f04d60acc4e74a0381123cbc11680871e06021476280c9018e0ae44e7c2a72a55246e063802307120e7c0b48eeb01123cbc042828b050e3cd41658f0f056a52bc48d48e1818e02f4013801511c227bc49289cf14060e6c1cf8223292a10ea501c6670cd628824e7c08b010a3b147b38f5b0926273c26080c711360e6c1cf929e939f199c4e749ef8cce288a4c2c58f1eda280a470ca2f018e008c46689851e7e0e7c47081691dd6056c4f754178d3a505abf8c441266a1312bf7c02d00560cf2bf6c69d0c515fae92a82d2afd30964b3057618d364d522e3c02b0a524154bb0858a88f711ec2e3858aa8431a7ca1057e78112022c15457e585a203b405457e384b20b3280dc67120355f6e2ff87590dd14ade71397db1d5921e695b8878af9703c499c4a8188be1194be54a4394c62a040918a42afc3524c47557df8e2a1c64beec56f042e15a2be5d7cb1d4d5f6e22f8ea6ac7758ec63c866918f55f662c491f0afaf03940718e88afab218431154bd894252f431157d3834a3042be8c3a30af922967468e691c7a229473a57cfa4d21872be6c32b16e15f2e75080592f795f2611497c785b209c2be2c09f05a5559eab38c6ea06312d481857c38c06554ab58c1e12d615b8638087552dc15f063aa86eaaf7f013496657bd8e2e1c6496657bb96b2048458456059a0e0eac6285597ab2e31c2559c3c30ef929265368a4902462aca566d605159a2b42bdcc73d06f15ede34a860d0d0d5ed62d19096af671a3c35886e92f2a1baabd8c38d2aa15ebe1cd93ccaf5b0bd49c253a98e324ea2bd5c109005d5ea61b8837503ea5a440b557a787ae4f3280bd427202d5e963608656a6af00649ab57a38d822442bd0c25d0d3e18aabcfc0f104395e762d1842f0a8d5bfe27996fea03b107c339901caf3713cc27593c4a5871ce43608658a5074b0c94157998a465d22bcbc66f16e5549638c9524af2b54c4974922aaf2716c4a9e52198e4616b490c56218e5258843b24b378b4a2cda074c04701d15e460289192a453485428e92288bcf23cc91985e6aca31834b2852d18fae1f643e787eb25a15e3e34e8630af1b041c085858caf1716942a653a186fa4e82bc4c6630d4a1c9c90d57878d5e4f12bc2d1010c72429abc1cd7d19d60f1c653578189c6114abbfc38104fe0a6abbed6fd0ee11fde3fb883d06be1bec2ad577b81f217fabbcc5610e995dde0fb96dd0bbe0f4c0d45449a6ce1b3a3e9d4490dbd1e5e3e98796aeeb1c644985773804e10ea0afc10302bd5dc608181aa847b08f41584f6d9eda15dc7b3576f856e0b5c180576d881610eabb5c23d24414b0e9618300aed303ec28a57678182035428a575f802e5d7a1bbc02b002e1a4c1bb5765972e5d8e1d58bb6aec307cc0db56dd83ee05ba7d3c059005e10b4b6e42df810201fc7d3415785be055abafc02b08755d7634f8628aeb719c45bc575994e229b42d98a7aaeaf03c40f4822283df04340f7575581e2088aba9c01700f1002e0059751801e224aba7c697283d5ca6348972889ef137c356415789ee055aba6d25505315d2e34d82ccae93120c82a57478b2a17242c65745905e53caa0cc5c72832162aba1c13d06a95d061dc8b88ae7f0bec255573da42a1e063c09516ae770eac5d556dd80b209aaab7c6b90cb1532e1ca8261296357941a652a387264a8aa17d681005e04ac1a752a38d2e0984ac191d30c560d442058057025600ba94cc1432485499e275848aa4a7050c2c152118e3650ba847c6a50cd2423a84bc69326a9406e27e84211ee31b6c441861c96db108430e4b6b84fe0faa195c32b16d61a545744b6b875a2c925b4c6292d0a128ca824b5f8c1a196259bd1ab0a8d2c568b086b30d09242e3598686900714349514647a0361d0a195cb37212e227444a886f0efe46bc195893b07362dac393890b16d2180c58a864716da198c35290c710061b72323c93b16d60c8cabe86eb04da1a8c323844716bd2c5684b889712162da449d8b6b10c2090c5058b6d06465d02485c39b247a1c2c3839253121618aa195c32b1649242e580825d2add0cae1958b692d120984ba4490784c25cd2195c32b120d200e1de8802921312242c54907964a0eb4574432b966e4a645b6921116de1c7c84b88950fe646bc485801305660c547b890cd059a0abc5928907236a431c1d586a316d62c0430693c5071a))))) (q (q (q (ReplayFast.packedGroup 6 0x19b451486052f420edc49b4919917a245648780630ce62882487c67500c52406031867512d523ae4758919075a2502475c3ab076e247a45ec8bd10162404bf3890f11d60214044937e921f0054012897692035f9c4058015004a2404473826a920322f4405808501120b2c475d43b076e0ecc4a248bda92623ac191801510165f9c012949304d602f403c83810545202e45e80c7017a243c10d82230b4256f40a1880b023224544c483ad12022482405c8bd121e031c05e822304361684ade81190286245440583a900c626fc33789c6901722f406380bd121e086c11185a12b7a050c7f28119122a202c4c4c8bd121e031c05e822304361684ade811902860ea448ac0631332268492787231339243e4c4868f29320decb9a8fe1135e0fec1eb83bd2e6e031c05e890f043a050c4dc811900c6263c48a871f137626ac36991b2937722f403189bb0cde280450885e713bd2626a4c97371312506a4ddc9fd1412179c4ec49b9920e5262487d4991fc25cd41bd89af120e243a4d7c0c700460fdc14295ce921f084405e963704fe243c4d783bb125d26be339806293570eb44d7491580c628ec3378a24921f018c48a8665121d263e03189370cde24ba4c4c0c7017a008c00a81d1043a16740a448bd818e02f40458023002a021c4698989043a086c0a485950b221c4445e97370fe20d3a45ec0c7017a262410d8a03017a2624063821d0b2a021c045858f0046234c45e930f002a0524800498980c62624108892b2076021c045859b0b221c342d5898f13960ea44dc498f8116022406686a30d19262e381940c9313021c045859b0b221c4438480c7004605ac46980bd04462494b198fe111d60dec1eb837292ef0c6413549258196031c04580872d91018e492806292eb0c6437549258196009c226491b8d2a4dda0c1c6a12381018e03188cd1235018e4ba80630192031c012828329320f8449289b5131e26ac1ca8a171372060cbc2492580c652641d489c9072a24924bac0631236254e1ca8a04929b022c04494e892671c2c38786569237018c0b8c9b502e23f84a3f4171a92e26d2031c06302e225bc1d589b492030c64473c0850112524243ed3790d11214e0ba8ff683070f041e1897482e305c443e94ff073e239c46689cb131e032406383e7019625dc91e83c70306177c4dd88531379239e06480c710fa53fc0b8839f07ce032c47383b112820f0491e81830bbe254c429895691cf21f41cf94ff02e2032406383e7119a26e44c583bf08c2440243ec87d02e2239c83e874c91cf031c05e82230b42008c2b09632917f1184507487d82e2031c05e821a82e3032406392470e9e05c439983ea90974ed437848218196031c46985610bad207e34e948080c75f9c031480f8d3e02140449644901b181439a865d2b665522405c3ad12411716042808928ed05c65018eea80c7018c0b885c5144619c451b97e1011f023c4e447e58e1624022e2c015054e0e7c8f6875285c31d4c0cb923d0e164fea153c0bd002a01e2123cf890c363e520c1c08b010e1c240c194b2845717740c1c5950b2105c64668a2302e228dc3318a2f0e7a09fc9b3417194460224b288667145d024606480c707cd023e1d489b480c7018c0478091119a27ba048c8cd145d018e04788bf045605c40318639145e18e491e87f1138a0ea44d540638192009414180cb018e02240438f171dee018c36783eb1e365f841d2898f12ea0f0c4dc406381920094141808b1e4213540428ebf010e3bdc0448f1700c6031c7958635145e1a2434a86930e9a24cc4e983eb0306024c0488ed51e3505c606480250506022c0448171048e3cac31a8a1d272619c451442478c7228743389391145105c60b88639145e18e450b839b072a27141d889668307021c77b80c7004604040818ecd1dc2060c0b441718046031c06480250506091c0b88ee0848f0324012828301163c8420184d5010e3bdc0448f170eba032c063810303b6091c793876b1e360e9479285f30bae15d40d787c9104611e2123c0871dee076c0458f210806135401380150aa615dc2e2884b103611cc22c848d08763c72115c0c9004a0a0c063802304561ccc517817113ea18e431a8ee11e56154c3b38f2684571c1c0d6c0cb0192022c044894c811f032406388e1011e06b439e83ea835b183432e808f11c203240638b6a811f238445f80630116021403d8027002a0224043822b048e51ec4c488e7205e202c76f8ebb1dc63bcc776857709b6100c0478473091a124c21d8ee8811f0b842bb83a51042207c41187e50f8a1e8c59a81ad011e0034153480b8e6a091c502947b1312202c06580c7017a009c00a845908ba3dfc7b18f7b087a5de42b285172fc2088a405c1e10e6a18cc0458027002a022404384db0aa620347828f31074a0b84405844907fe3d7421e88d32ef2278a405c08b01123cc40428ec709b6018c03d880910164a543ce943101be3c441488f36901b18cc042808710fa20243e0880d101e3af41d281031669203643e880d109a48042a984db03c202240438ef9020615dca6e891b078e1712407c63310fa202c26d81e100c6032c064807b010e0b84407879d01be038477d8f070516196c3729448931318cc04580871ea23bfc4738ee7101e3d5a473c735004e00544739779139e1d32473c0cb2de5203e2a9857725b5) (ReplayFast.packedGroup 6 0x21cc7c58a2b01fa00740118eff1f46136406d80e501b23e6c27184e51f2e3e7c31f875f1f3a02cc43b84f6816703947cd84e51f3e13847cc857701661f1442681ab0b8207042f089d489b33e8c77c84d8950b5d4422444d9821a3e1c03f8a2b03ba21cc7c5806109b21e84427802b150a3e7c770863f08a23e5a770c75f145613da542c4d900564db47cb8f911dc22a14b6e4ee190e63e2c31f810d1f0e01fc51581dd21a5136626e84d91dc13be67d188731f160184086802b1dfe3be438387390e7a05bc6b286331f463e1c0ee807f145600a43d0884f0d5a1d7c7cf8f1f09d65e6c346869505613c7e00e80231dfe036410a85dc9df304440878e2b0c1a1c4a6b2c4d309ba3e6c8e38f9690e73594088810f005238ac14188731f2e193632686550e253b7e22f8f9a90e721cc76f4ea99d520362738c2471a2f118475c4a2b80460b5400e8eff1df23e8c0148a2b1a2e0a0c36180d91f4239c47cb845d288d345e5158ef71f1e0b6c68b4edf9dbe3ae2738ca2b1ce23be47d14e71805639c277cca2b05ba3be2325c64b2de128ae7c582d91f1e008c78f82e51f2600745154f1f9f160b647c782e51f260b543ed82e70d8e3e8a78ec76d0e0e1a1278dc1e514b60d947c9427585ce154c31f82749e2f0bc49464f1183124a7a776c4651dd93c0e00d807881cb03947814eff9dfe3c0a787c60d0d021962786c4611f2d3c160718f03848e3ae2779c2dd1de53bfe7d080d508ce3e54230935b1f2d345e68b8f929df716742a64b5f89ba13645af4ef99f1e3bde1458f909de71b541844eeda6b63e52773c06b00c60364a1b82d505f20bbc7c68f8b1f1e08b477382710fbe20049b54ee989c639de2348f9a9ce3194ca754247848e21ce1478f90848f091c4398ee91f2d21ce7ce932b1f2a11647d04247848e39dc33bc04d25e1091e7ce8fa31ce23e547d08f8b0c6e06747768f89048e53bc23187df1f3621cc2fe97210ced3bb60ce97ca9ce33e8436a8e709dd7119c22a84051f293ba67ce91ed0036569a773c0630c7218dc7cb93311f4509d613a87b129b93b8e087968e9dc33e642208f969dbf11847d04ecd87e63e425e6cbcd1f113b2e22f8f9b0be23e72763c4e70ed617c42ee4b5f96be3e5a761d28728653afe59a8f9a9d7b062c7ce4ebb8c723e82754cb35288d0036006826e9cef066c7c84e719f1e0a5c7c84dd58c7209c26b2c3671f21345e1b18f909a1b01843d188931046003c23c4cd78102558265ad42b1f0d32660318fa0979f0b64030889324ba089c11682b324423e325e6c2951f212dde8ff8f9696d707b4277806b1f42018c5b592e701b23e6c07884691d712dae3298f8b05b218cc17b86bb1f1a0204116889323c23e6c2668b5fa3fe3e6259ac45d1f412b961438f90957b05bc7c88a85831a3e7252dc1d926bd294e05f8f96949b018c36986d51f363e3c177887a947f036435e93a509ca1bb251eca3d1ec2117c8b54a3d88ae116c7bc4a3bace60ea49fa4a3796ee0ebc6984a2f979a0ea45dc4a298d360c64bf14a2593a60eb41d98c0c94475e0c69b83bf19ad28866688d77077e34c250eca1d194a0f1c6744a1d87860f0464b4a11af060f0c1e08c98941f283c5cf8ba9078e2f3a507d6d3174e0efc5dd4a0d920e596c5534a0989560a8a483c90715092806b2b8dd493fb328c1e38ce693eb0ea45d649ef93722af24f1c9e313de2b940908adc93df046c08e8b8a93c7296c51f812314a9277e2cd96a293b3194ca2d49d387620edc1d58ba8939f169c25f48e591ca2a1c1d88a64939707a40b549c98b9a4e924e3ceb71d4e18fc73a49c580a61c5c38c93d2937f26fc31b86391d5126fe73b86351ce126f602997bc93774adc22e84691c3d25de3578b5e925f29345aa81211609241eb778a7e901f1c542e2880f0d1e47544bb874d125e1d6c483856a9373294cab28b0a935f03bc25b967a920f139448385992bf217724d5c3c1078632524d3c3c7118d267665a8d0d077e35624b0cd17197a0efc6b2492f901e1714347892f09ca1d34bbc89610baa57e40f99798933314842ab49778e1213948fe85dd2bf207ccba4492f8e2a1d6ca92859d23f92086506801e901f004c34786e90d664ae437886af26d224bc407882128c1203e34786e90d5e4da440789771bfa263c8b7845b1ef9263e22f84571ec925de34786f10dd21abc9b4880f052e25dc4c4d12f08ae44524bbc45908ba443a497d6f70ea5203e40780130d1e1ba435992b90de224bc4288f6f141e20840f6953e92c315842ee4821802a009cbf38821087924be407868f0de20a5c890491588c645fa483c5670ba923064c18436901f004c34786e90d664ae4378806328c1202e12988f48b8b1a3c8d093910d625ecca9886e90b5617c4460406380c6203c34b880b0b8a09841c996868b8b018c4078137120e1714a834907901e5f84031880f2926241c475406380c619cc48a4919828625da48ac91512c224641d889be923324544b0880f29260edc4974915934e203c48c83ad125d203e4078914926f09fc150490f88325fb2407c90f101e26ac49b49778b4a56f24b5c1352b792516045808926c9250627f85ea8b8b0c642e248bd8d3a22f2490c51f023a14ca48fc37d2485246604280890d36521a480c0850112521a45ec5a3085e4672405c063101622f4480890f1232)) (q (ReplayFast.packedGroup 6 0x3e141f98f8b04563e441ad8f9306ae06bc77f84f884573e3c0d780091f2e00740118eff0b823e3c0878f931e0a003c7d180b31f0a076c03f80091f2e28ac07e8eff24ee154c7cf8f9d0f4a3b1c990410f835e3c140078fa307e63e2c0598f8503b601fc0048f9700be28ac77f822b2576222c1e7881b0aa63e347cf8f9d021e1a047cc840308f215d4261422b80123e5c00e80231dfe17020d7cf05001e3e8c1f98f8b01663e140ed80091f2e28ac07e8eff01ae0bf417b8f931f1a0d6c1d2822b079e06bc26d85751f3e1b242ef400f87e63e2c0598f8503b600247cb8a2b0c7e137400782751f1e3c143ff835b111e3e4a13ac00f01ae00247cb83f31f1602cc7c281db01fa3bfc17582ef1f1a3e4c11683a506b609d417187ff1f3e3e743eb80e50f823e6c2fd81ae801f00247cb83f31f1618fc0598f851dfe1f8c0078f050f623e3c05fc35b1d9a3e4a007c0091f2e13741f98f8b0c7e02cc7c281db00fe017c51587a10f46499440887ff10ee3e3c27b80bf1d72003c001844902b6496a43bc0b31f0a0fcc7c58f9100123e5c26e81db145601fc02f87a124ca18fc14894ef1f111ffe0048f9709ba02cc7c281db145601fc1f98f8b0c7e1fb23f1c0091f2e13741f98f8b0c7e02cc7c281db00fe28ac1ab87ed0f6300247cb80b31f0a03f400e80231dfe036c07280d91f3613942708f9f1c9e3e62355c5f10bad130e2f985d687e70fcc7d043cf80123e5c0598f8500fe076c07e8a2b24ee3e742a98f9f098605cc02f87a10ffe4aec3e09381079e07041f6930c8b83132c26785c087e700247cb8f91051e345a004c0b31f0a017c5158e2b0f621f8c319887700123e2c3298fa31f420fcc7c3807f03b6294c3d0877b109e27547c98ef71f1e1b5477983c30d5527560598f8500be21dc71587e300123e2c1f98f8703b628ac03f8fa10ca63e8c13e86550c661ec41ab801d00463bfc52689d494a71f8c0048f8b04fa00740118eff01b6039406c84e31f3527561f5875d0eda1aac277880101b2036c3d143f382260454326400981663e14015800903c64d447cf400981663e143d8835b1f2628ac3f1863310ee223c1ab8eff1f2200241f98f8e80130024278936e801328ac78288770fc618cc66b8f8d01663e143d8835b1f260d5c4ea8bcf001201fc1f68cb493ab3e8c01586d7238e3e6a004cf05179e0c24004952d0fd5223e17782f51f1e3e347828cd690ef00ac265844c90e73e4ca1b8f8c909b02cc7c2801d00463bfc97480fb1f264b4c1ad8f8a8fc700ac22847b1a6de13bc7cf80b31f0a132c0f184e31f36039407e8a2b09d23e6404184c302e6031400b8079089f3ae42348fa084e31ec4474426f9dee3e2a115c7c30fb208b4088c35b04dd02ce01581111f4608ac42680b302223e8c17d8f8b05ee3e341168a2b089e3aec138444f816604447d182fb1f1604347c382fd1f260bdc7c683a5045a28ac43b422b816604447d182fb1f160bdc7c682fd1f2604347c3863313a9044605981111f1e0bac1768f8d1f1608ac3eb844f0c664a22227c22b0fae02cc0888f8f05da3e2c1758f8d045a294c05980d7089d08ae0868f87016604447c782ef1f260bac7c683a505da3e2c1168a2b0fc504460888f9704563e2c05980d7005609f422a411184563e2c1238eb900ba04347c380b305f23e4c1798f8d1e0a0444061807f145603f477f84dd0f423b543bd81c110e60fb49cd8f9090e73c147798fa089ef3c1431f9535179908ae0158d651e0a04440868f8700fe28ac05980d700563bfc2268f970c7e1fb41ab8abc822302cc06b80c3021a3e1c088801d00463bfc05c81df03ba3e7c7c991f7048e3e8c75c822b1f2e117c22d8ecb1f363e747ca967b03123c4425190552eed08ae77f8ee71f4102ce01580b3045611347cb422b8046007477f8ea9016708ac0598f931dfe03947cd82471d72038c7c783f71e223e72115c0b31f2608ac7c8836514b508ae00b822b09d213847cb8f9b018a117c75c8ebd00f108ae0868f8700fe28ac26588731f1601843d18823021e3e647d184cb00fe28ac03087a310461e8442789e9045615dc7cf84ef09ca3e5c7cd863f08061aa427e84748457132c015801708f211dc200848d08763e52087c4cb09e213cc2768f971f3e08ac7cc40b390e63e2c030810d1f0e01fc51581dd0166136408784cb09e213cc27687a31f2e3e7c7cc8823045715dc447410f816613640868f8703ba21cc7c5807f0222043c5158eff1c5613dc31986491f2e27547c6822b0d023e7c7cc84db0aee34324eaca2b045a0e9494488778fae1f8e94a82aa845719fc34086c10e2608ac77044f78046007477f80d9016613640868f8710e63e2c088810f005613dc3f188771f311f8e01580b313aa53ac7cb84d9021a3e1c03f8a2b03ba21cc7c58061021e0444011801d1dfe036427b87a31046100c0308eff1c5611e42ba8ee10e2619fc3f14ee18ece177a4eac0b309b204347c3807f145607744398f8b00c200ac08781110046007477f80d909ee1e8c4118f9f13aa3e642bb8479080621324eacf8710ef018434087e38fc63e3227bc4f71f3e136c426d4eb1f2d13de77f8e2b29d63e5c2678f9b09ee13547cc44f789ee143c35885dc8b83511c06c44f78d9e19f43b3871289b300740118eff01b6039406c84e71f3502ce0868f8703ba) (q (ReplayFast.packedGroup 6 0xd423e2c74902ee1eec44f43a5a21243741d2907e8f8309649d047b18d420b4a3d1c3332e6a0dec95383fa8f4300ac00d81468f3b1e7408e8121160d1e765ab811b18a51e565f88be509fe2f4a3b5c08b09d6517a06dc0db1f763eb415a8fb48d07411c7ff81751e8517ee1558c768beb16b46ec45c19a3e31b227ccddd2c16379227bc7090e220dca26cc31d07f5130e51e84651ed511e633186031ee111ce34789e92eda1a12227c20919cd0fce1e3833102b6520a1e7c3bd2cf10bce37f875a85c70eb460b42ab875634a213ac6730c4509c60fc85dc84df120c9cc40a7814e03bc90e424781de029a115c6a1294d078e387870706e1069e34f825d2a9105a617e94628253241c50683c3078e2a1a087c0ff06b61de2002c4d101c212442bb81ab0f921f14411879508e6001404b40db81b6435415c909081b70af415b908c817f0bc4372832881731b3c276868a801f11f4004c6932789000e00180c5048e3ae4a2384651f2a4d6c087400384563e5c001800909de078c7cf400980123e6c1158f97048e3bb475c400380123e6c1238eb9000611947ca400384563e5c202822b1f2e11340048f9b017208ac7cb80bf02523e2c78284f109d23e8c7cc86d7010611443198003179e3e4a004c0b904563e5c03580bf02523e2c16c82471d723c1477f84e300123e8403180d905ee3e340078cd70c66119c06d400f801208ac7cb806b09c63bfc7d0806301b20bf4138400984563e5c0b4826f1f323e8c1158f9709c63bfc035827504e250dc7c681291f1608b405c80bf05b2002494487d70fbe4a5440d880105561aa43688515091a11dc2ba81a7001d09d61378f99010608ac7cb84e3017201ac05f81291f160b647828eff04ea335c001887284eb08ac7cb81698c665e02001c0b9017e04a47c582d9048e3ae4782805d00123bfc44987ed00060d5c1ad925b02d23e12138cf9309c63bfc0f28f9f26d247842fa87f90bb909be1158b7681733e74265822b1f2e01ac77f8b5f1f4602e47cf84d109ae3e6c7cc927b08821aec98940b996be3e8c05c822b1f2e02fc7828b6b28b508860c4816a825308841798f8d05f63e8c05f8f051f421b5457281291f110886110822b1f2d08861108f9b00d23bfc2718c9901b108ae7388fa083c7078c7c84221848e113a0f1cf1b03c63e1205fc0bf1f1d06be2518514817f3e8413780bf00c63bfc31b86391f463e5c178932e817f091c75c80bf00d63c3205fc1af1f46018c1238eff045609c47c5865b04424b6406c8f8d017e0bbc04092891f261f641238eb908ce3e549b08b5f1d923e7a138c2471d7209c4786416982e605a2138c2471d720bb40318eff10f639da115c2471d72088478682471dd63ae2110c2471d7211847748f96835f018c1238eb91dfe002c1788f9b01b213c408740e590321f9a06dd1d11f2902fe75c8f0d1d7203947cd8467273a3e52059c69505a5003e0df8f86801703ec78b40099c5600247cb800f1f0e044c08a800b09ba136c26a84cf1f463e7c7cc8f9b0b1219f438987672399002e06d8f8b00163e7c0048f971dfe3e7405980e51e0a02fc7cd8f8f01ae17c442682f105d6175c7d18f8d0c7e23a4aa3822a816700247cb80b31f0a3e740058f9f001e3e1c00e8023035e07847c982471d7208849738ede844317cc06180d7261247c41ec81b3044106be06d8f8b00123e5c1718f93035e0bbc17a82fd1f1e3e347d18081045a574a0d7c271035e09d47d1427181b63e2c138835705c63e4c0048f971d76036c7c5800f1f0e02cc7c2805f145600a466b88931f1a08a4910942b1f12516415983ed24be3e3a138c0091f2e036c1388f8a85c700247cb80b31f0a036c7c5835b04e309c47d181af1d7628ac06d87ed1f1509c613880db1f1600247cb8a2b0c7e1fb413ac0091f2e036c7c5863f0d46002c7cf800f1f0e00740118eff0102020c0e28f8d1f3213ac2c480d92c5a1a0c950427181b63e2c0058f9f001e3e1c0048f971dfe035c138808101063e347cc82f70b123e8c2ef86830c7e4a840e2427181b63e2c0598f8500be28ac3ce87d904e23e8c17b92611f1909c60048f97145618fc139422b801e3e1c0048f970aea16244438f9881b7036c1798f8d010228ac1768f8f1e0a02cc7c2805f05f23e4c0f087a31046035c0058f9f001e3e1c0048f971f3a17cc11591f11f3215d444340db80123e5c59a80da845713acbec410f88be3e5a06dc00b1f3e007401192e71f3502fe00e80231dfe036c07280d909ca3e6a005c00b07e63e2a005c10f1f1e00247cb822b1f4618fc13880b31f0a3bfc00580bf0f6109c60048f9701663e1407e82eb05de3e347c9835b04e24d4a115c10f1f1e02cc7c281e300123e5c2a98a2b01fa3bfc17884d9035e49dc05fc357017d06be04080831f1a1a047cc410f9e0a002e0598f8503c600247cb855314563aec962800b0891003e0048f9701663e1402f8a2b00fe076c1f98f8b05c63e3c1158f050c66003c7cf855309b61e8c4088a84801f008c1718f8f035e007477f827501b200247cb800f099e511a007c00f1f46043c7c9876b05c63e3c0d78eff259601fc1f98f8b01663e140ed82e31f1e3c14115863314561fb2087c2e31f1e0fcc7c580b31f0a0d6c08742e3801e3e8c00e80231dfe0bc496b8275801e3e8c0048f9709ce3afa115cf8f0166) (ReplayFast.packedGroup 6 0x4d4e03280492f554cde28986ec9b3748f42b74d879b0e366a998c15b15f9466630984890d1943e63ac868a949f1e74527812314ed2b9e1dc8ae695e30eb45784bf1a3321b5487c4bef97de2fc43318be8a65f1dbcb7f8770824b03fc0929272a63f03ec28b5319ae060fea989c7110a4a149cb0d93eea61b1094a7087e2a60b1c2c38786588087131402184bea5e74854409846aa4d34bc43019268a5e3199c3018b6c84830abc30a8240a5c71cec2e48770a5bf120c00452d99a3e198296bd79d0e1a4f42968c5210b5a53e2965c603258b108ca55527f89fe1b7a04cc09924fe4a3a961c6c127894b0600a9772a57711c42bf52b989da122a4f7c25d0632577c4238ff705a50b2e04282ca937326e44f78b5b0236315a6b3c6731acd4ac636293c4a55b2c6497152a7917244d293bc24f04b600ba58ccb19167e0f1c5874abb957649dc5324abb823604746084a5194a25eec08e811b18a9294655d8a51024629e294ac3c3251b0f045fb5289ad9e308258cc3c1077e2c62943c50b0de149de93b8b1f0242291293bc12302362a2a932cd73075234b2088c2d904523bdc0884f0d8c0e5e82510c5eb24663c3250eca1d1441497e67483b5164d496e80183ab07722caa911cdd90b21480662e83ab1a2147d68fa91fd98260ebc57e51f587720eac59051e18e4614842d68743295a155a635c3ab18d532f6392871f1979475638c950c99bb58bc3988cdca39b08f434646478cea191a6f3cdbf1bcd04b6096813b005d3ba63068ee89e5703e47954f9583ca3e52088c2e502211d863948760931f11744c745c788fe171a8e0c0df2edd46ce34b96889f5b1654a0c4b158d1e2c527d0c70d1f593e7e7d087f883bb034c7cf400183ba00027c7c7011f1d3bfe07d8efe941b167c5064891832e22424d7c4ef261117be2f789ae944b0acc51240bf81f602fa788c1e91e2108860f48220a347168cb12447b8b2a11ea8c6c3932fd145be1c097a6a1ab183496150d3863a5d2a848c1852ead1f6e17787daa11b1a3cb92406980d25caa467c741119d40c634d96aca05f165c9fc4ae5839e2b92816c6912729405e347978685bf01f416f4ff781de40c2117c59d045d3f8619d96909f771a3cb4244d389a658427d6c5292d993e8e39492229f43542cb0b4f9f87b257da7cec68f2dc5233e38f88ce9f371014207854c9f33138c75f4f97a3fe4e742624dd5846e0a824e0c6850d1613c44e04a0994120a82068c0eb01a1057e0ed815e8f530b646ea4195832a3932006c7af0fb200343d44b3780aa00bc0a392b104d610b459b41af89c206ba7cac2e925813e4e0f89436812b037ca16809491df1c244774a3d83ca1d7ca4d44c3947a130c8af4f91aa46446a7c7c7070e1e296a4e7c425202d2266ac4885510ae218444c931f298d15ee2f1857b09ea11c44e74f8da31a1d227c5c2ff09ea1b7a40bc81723453e2641986a30efe21ca7c3c5b3118d3e1634d93a89eff0e046f247c582b61f127b8c20d2df93b86b898ee110013d460ad8f509edb17449d24f6b8b62231a7b3c7352a920a1ca7d4f658e464ab27abc1ed26093d461e383312e3d3cde198922e9e433c8486b4f35a9aa4dcc2a448ed91da1d0a799c56327d93cc68ff9318893711c424d47d184fe4ffa3c9c7d10f253cbe352872710fd3cb62b395089e57139c0b44f278ac227fa792c425294a3c86957861c9e3f0bec15044c3898645fa78dc69f062a51ba78bd77b0a2a17fa786c1230a713c1621b843d00a647d277fc4e727653be6089972c9def08a415e80df007a4b42779c24b0b1d3bb677580d90ba65df2775c5d1272d3ba636093c50d1a1a5411b4ee78036471a770c4e72aa203e40b44edf872a2af2766c68b0d0a0bdc367487f90fe1b6a23cc6a508f13b2e2d185469d8f150c6b24ebf8bfa229a111c0f704453af6bf793a6829b015c2a1921302993aee14c822d85f20a0a0abc22d02ad3ae61a6870b0ea13aa62b087528f470f5c3d14de59bca1dc273bc3ab177139c634886309c9f0f1c5dc4e2b80be01740bc465183c6196219ec27f0ca2192c11c833c9b0f108c2108d869c0b321c1d58d388f4b12643d246e38dc61d6a053c60704de1a743188b3300a20b0c05346cb8e721734365876c9bcb0fecb7f876e95c3379457083a915bd37961d992f280d701acb4b4dd9836e06f40f9858a9acb015c9ef843c9a3f4e9c2264d17803200a40a44d0d85f24e1266bc0c32a8932d6014802d2bb2505c21e4ab786964ac2497c92f156e04740918a74956f2adc08d8c50993303ac0564c6d8d6224425f2c38f06992f4e99b8770979f13842454bcd89ae51025bbc05500a2075a5b5c3332422563a5afc69b2a4906e608381b8966b013ca764ae581d602a602780a8957b57941a74a85907a215cb004a5ba74e1142529c75920592936b2f8ca092f716c44bd4a2b8d1e1a5419449d59b7e37e245cc8b913aa19cc3368dfa93ab22e44ea8e00944f1a4ca9d4a0d8dfe47924eac6171172381213ac2750ce646f2483c02d05620bdc25e48e989064e4a447c66f2369222e0cb8e4c910f0e4cb3048778e52289c3b0487389fe1b6a426c8610fde533430f48238b46566240cc69b04b64e1a408c6b10edd200634d831d0de11ffe35a93748fdb5a041a947e3884a18723efc431024d1f26b9a80552e6d0dfe199837f0272)))) (q (q (ReplayFast.packedGroup 6 0x4ca0054d580265df2a66c0132f293e9e0098fa6a98b004cb7e54bd80265c0aa59c0132e094a8e00992a293db004c4f6542f802650ba35ec0130d79081e0098206a95f004cb5d422f802608ba8cac013232952b60099680a94f004cb38549d802659f2a0bc013282d526e00994c4a86f004ca1b5085802642129f8c01327e14b9e00992e6a3ef004c8fb52fd80264bf28e2c0132389036600980d8a357004c8d554978d363e7a9e4c5ad1ec93dc639193c891d31a64358848311d2289c11f870705ea20427b6c0130b364e4424c86ff1eda3dc440854958d621724a27867d26021c2439d908d28565d1aa48c6030e5a58aa93cc013014a1324b26927903ad3dfe39d8f7ea91f19bc9a054878dee1f8aa3fc6a126a951ee385870f066a518640892212119239e0099493063a1a6435888e70dda1d6c2868507094a5bf4a308684a58f11c480b48e780264e4435886990dfe1c0418c88110eda423458a86ed03f20bd496348038026060c18c88e7296e1c0437f86990d62204458a82ad0dda200c3b641a3814a59340eb84710345425e2d39096a8ef08442b54f7f80260f5c7bf47a38e761e8aa37c6a1014a0b42a31c27f21a9161e17a823f0b0e5daa4bac69b12e950ee9c9943b21194ba6009868f0d621ba4a1993911e3a1a1497494618e0e20429cbc013041a5c02296c0290a594d06aba920ea633238486a91d91dd1161e38496ab0b0e4e5a950c60d0d8209fc950517580265c041909318a2d31834360868ca1131ce49a04909a2ea45a42bb9088805f004c9c08909005d19f62ca85c90e1a1c1c2c5867d289d517e389932580264c929b9c0130b9224ac9b9944e90eb11c443a544f8b921db2a23c0132c6951062cc92eca877184c93354338d1e5c9a444c88910e5470e2cc84830d264fa42c791c30a5606daa18c6c1299d50b634c8224a847079c0e3821a9d9710a47655419802604fcb414ee39dc605aa9fdc6930b3e506a9fcc98710e616acb0f4f6f9ede0d4a9fac14327de1c44bc553cf82864fbc3888548a3c31cac1e39612a3471a5434351578d32506a468c8d106a5414e08e930c9e43108c3018f2091a31c444684fd382865e2a7e7c59728453df6bbc85610e1223427b7c7110a9933d612c93ee992702943d84c8f9066198c64747758eea0fc2647c603291d2e86b9190489627050cbc58711069d2bc62b1838a95d7180c223861d279e19024d4c69b28352646513870d27d1263e8ab905292e7180c331861c824f015caf34067aa1e55645c9406595de0ee45cb405193525094033833700a2004cb0d40518732249c10480650aca01440938399124e082492189730e461c945d083bb162525cea128399124e26a438891a3041201441218973075a0ebc571842115d525ce1d683af04ea2baa491c8b71efa5c648c145198b661462033c13d071e490ca4c4065827a0e3c491806500ce0682491c13d13521c442a5854927f21c641c794250e221c2c19b87592e621c3c493823d8d0a1a2c17b823c91330c8c109967e824f0ebc5784051842e26a438589230e2204f4a12838f00a222642a6978b024e165c493826104be02bc4b98d2f19fe2cb468a8d1d1772108427d85ad01263f3c8f98fd292e704f4a128261071e249c4d4871111325e2c0289243293a263c3398972931f090c388813d024e15342cb8261131e0cdc647899119ea324cb0d4c8f89f6323a4c7cd1b19ee13ec339898e99271c8c3a1889710861c3c38891e1234e110c2388416991f263c68d92191a21263e4c78c9319ea1c94a0c498f8e464864a0c8cf6916f22dc4c78f6e936313ec2808cfc91330e3c09e8927027a509402c838f248652744d4833727f22264b73842d041225ce5d983bb164d226609e942500b21064028838f248652744d4870b1246090c19b871127f222645dc89b12e6200bc8d1820919fe2cb427d8093297a199c9fa90171a6922661c7813d284a4fe492189a90e220cdca4e80590832090c33989732e6200bc8d18c8f09f622649fd94bd0b561694b49808d2ccd25cea168972991f323ca16c72504e94fee13a8725173a0eec5864051871e04f4921949d13521c2c491942504860cdc9fc8013192a349c028872508320164017842d04ea3482028c38f13521c4409e83370026490ca4e9425192a1c2c4918d2700a200bc8d18cf90e4a090c9fd89c31a42506633993ff8842513a9fdc13d13521c44bc58b2507762ec2028c7df04d2099402c805119f234845d8978b08422c940498fbca7f30cd44d44edb8e0e18b248fc5a50a9d0076015801d123e3b6c9d050fd8da61b6487e53f58ce234e2860c08721814f4e627841f187d4d26ae1934918cd4f469e88fc301ce3eda9e8c0df01c2438a9ddc3ab17594ece21e84390d3a55229d2c76d07d5245622c8914a37345cc8c38457232d161e2c384eb2d5506e604391b9270a06e265ec72319794e6e2ce854ea72b46ac2a65387878e33b28abd1570aa645226a7c5211a9d4e1638993818a5614a40175211a26e1b5c8724413882648422efc76f0bbd4dfe0f685fea6eb181c9588ecca6e71dc479585fea6df1084aff536d8c0e5d72584c3af07562c2230ac6950c2a0abc343536ba3521a1a9b2c5f10a21214e4298f3a939b02244e6535f83e24eea6c2cd8508463662956c0c101aa145a58cd2ad16322cba9a4d34918ed) (q (ReplayFast.packedGroup 6 0x1e9427685ff0496163c7d097370232233c2a186730cda12446cc48cf803a233c59b8a370ec622b4457882f16f634141d78b5296f723cc7b88db8966f233c3328b3716f60ebc69b4b378ec622b4457882f166e341c1d68bd6966f23cc7b88dba81db570c03180ed27c20c8c795932087070f4c100806309ce084c06c412786460e0c1fd40edab861d049f083d307aa507c19186990dde03e49a880ed2e6e4814093821d028610dc2b9889a824f4f841c095c30646507c03186ef01da5cdc90282a106da0f541e9973504a20ccc9a887550256064c761889a81db570c1c093e107aa0c8c3778063283e03e434c9713003a1d049fb9637043a09dc0768571024e48140988b37054503b6339866d1b9631e456980ed1b554fdeae1971304123e829f0c3812aa2570a11fc23f0d114d4603184e301f20362959c10506e94a1606095e29f4319cc033416782ce4a12590c3b516413b1638c85230e25359e38c91ab29b92ea62c587570e250f761ee80d895c32b841da83bb075e2ea235cc3b317610d963aa86f0820b0ccc1b2816b020a0d3a308c1452b9d0f3e30883ce8aaf17740f98590879f1c34307812d0a910dfe38f85b1242d05963ac86ea819b0164ab9401dab864d44ab7855702ca0dfc00e867318590076ae193512ade155c0b2837f2d02545c44a967d019a007413f873d079e4c1432c865b2cb64fdc38691ff0a121ba43ac869b0b1655b21e7c6a32cf20f043398c1886ff09fc39e8ec482cb570c9a8956f003a05941c3827f0e7a4c1432d965b06ea142427781892fb50596ae193510aae0dfcb3e83cf02c9155eae1956f07624d44959801d04fe155c06686b91ace1a8ca95965a9acf48ec44a8839235e59c438f873d2cf256b41de8d672ba616542c5858d23fe07bcb5740cd84fe16ac06686a30cb613bcb2d46b9a4762254b38873d0d724c1432c865b27ee1c348ff964f1acd1ae6ae180630d721aec9f84557ab8655bc1d8967126a24acc00e827f070e155c6b385951f424f8432d965b23fe13bc2c553e18d761ae40b2838704fe018c2ca8fa127c2172cb0d91f6a7c34f842c6565b84fe1cf498286590cb61c0468f556f87020c8cbbf89372f960e0419189372efe012c13f873d00c60cec0b2820100ee16fc1e9956f01b14d4613f873d0d6e5344328c6590cb6183c9a8401d84fe1cf4b338651003a596c762c33306fa3b12b2dd6812cb65a0a00ed67d003a087a328d66704fe0e1c1bf967d2d021944b41c67318dd5a063398c5cacfb19cc63f5677876a2bf21e7c6a3079d599e13f83b12566599cb2d96718ce6357ab33c6731ad1596e91d8895107246bc38f94050ec216cc1de86a3260a196c22197b902a61572959c6731aed3b161b883752d1a07d4959963682cb0e1c13f873d00c61e6c762836f260a13c40b286bb01b2586e9708077126d0dfe1c3827f0e7a0cec031837eabbf0eac671437f8e360ccc1bf85bf2bbd155e290873d2c3616e43878556ab8719ccae15657a99213cc4884f658b663d922abc71f0e7a5bac32c84430d46155c905953cac6758ccb22c3b107523072b1ac3ab1a4958ce67683ab186158b61d88c60ac5708540b456258e8222e2ae7c1332dcd570e33a8d2d2b9e570a9b9c59526e55796af28b0307562c9ab0fc3ab1a612dae39e827f070e0cec38d837f16d5586e2dc852106e20dd41de81532c41574e39e851b0e1a1c44b7583790886054c2ad433b86765be2ae7c741117219d400e95ce95430ec4550401d8e7a27941998063003a0df413f93b6ab9f573c63d46518e7a5014ae986a3077a1942b0bc3b12c230ea460c56018262004a5c9cc19075a2e4aaf3d5e719d15506aa08b38abef0ed41dc8c2cabcf0eac61655e5875e0ee460c55dfadd64e9cb34437f84be0dfaae9c5b30199573e1d58d2cab870ebc5ba5211a42244aa93cc5a724f156ce191941f0dde1a64453558f8d5e507a943c699250d55962448684a627246498955618d325532aacc15b2e3d55269898548aa47049c0529522aa8f167c4a441a38b4e068aaa2c437082d54fe36186c501b1016e21b843d080e016aa1dc6c329ce13a49e245878d621a3c2c388109edf53447b787f88b0f161ca1d4051827a0142a9dc4f52e193dbe0fc95b707c109962a68f6f0a4e149413282552dcd54d6186831701b154b603c829c93132624890552b818a035410d55238b4a160c2a4852729f154361fb932e9f7b4c943464491aa1a548c248848f1f79548e88684951f8154367e191250926443aa85d6bd037e54262e78770a9f35a9c0eb41278b4a160c2a4854f0a4e1494b538126a9df15c448f4f8b9f161322093c127087553b65e994e983d61dc2a72c29f26fa0a6a9cac65305394b66bf78d1e9e3f0bc478f4d178e1a1c4496c42c7a4aa0b1c14e47819a2e0d4a076c78129e502b607680ac8027004c9ca49cd80262732860c013218106e600981b8a9c3004cb80538580264e129c0c01327014c4e0099312a65f004c9975277802649da096c0130259270600989c09e57004c7954f9380263e4a776c0131dd937960098de49dc3004c7704b3780262cda970c01325c11fb600987ec8ed7004c3b54cb5802632d22dfc0130b7d2dae0098b6a8fff004c3ff527b802649ea761c0131d85002e009800a82d3004c0b44a3f802628fa615c013185553760099676a803) (ReplayFast.packedGroup 6 0x599e2b98e94acb73934842c45b1e913f9618c869b282d182e7f2869f0c561c3c3054cd799ae4212ae5c3b12b9559661d88bfaac5b0bb4141561d876229b2af6d31d20d1182eaf6860aac371c6cb20561794ce0edc52c556f876a0ea458654a788323f4e9898fd2a85b0ec4653425784c2095aa0bc2cd05a646a4ba64f378e223cda66ec72319b9077e01281de9def3bdca0b4257a94e095a7b4c70b1ed1095e48c8256a38b24648e253f78a1650b29e7c5a5279d171e2cc85c69def18249fb4541832607442a0814a96d31a5c5b44cb584624882087c2d91ded0186030810e8ef301843bc47f78e621fda0efc019196900160ef8004950311a4540528381c64a0a8cad1952add57be1d48a649b970edc5cf4051871a372c0285323842215c24f5c38d0c0a0984af789eb1643015c9bd4a3da6465c1c0b648dd91ba2c84b0b49f5947a0ecc4fa4a47948e0ed41d48a44aa47050c2b89522961f32341d78b0e948f291c1d78a86ac2f237467154a79232529a598d61719be0ebc5985617876a0ea458e55878d365dd27dcc6a1013e3ee2abcc4170e1219727b4c7111ed25d1a554c42308422aa2a6ec56f22691aeea4c83230726554435d86b729a20f64a6e551b884610846794c91aa362ef24cec99d2cb20f0c1d48c90aa93097c02b8354a7eb2464aa44f37866a18443ef94ac9a9f0f1c79b4d4d9a9e35329ddc393295a4fd292fc38d0e22149c2929446a1fb314c1d58d0898230c541514bf1a1fa2fc25c5d25f17160eb4608525f876e4eea5ebcbd71a67561cabc4bb79a66199469641a38832068a59bcb3724bd2cae5db8b2b075a2bba5dbc3af07762eda59bc3a9166d4fd6a178029288d09a604684a084af050c9fa978b04d2095aafbc1d72ca643028bac7390d9645d2a35c25f28d52de65bc86692f2d500ea018940a89b1e1ca264b7996f219945ba4b6387722d8aaf3cb5327aa2d82af1c4e509ce4e92ae9c4252e793586b168d60ab9f31741d88d5e9b8323cc9ea8dc0a7634ec46174ceb87560ec467555c38e4a1c84665554187560ec46744819814220625bdc3190d362dec51454538f0e0a725bdd1a904b2514a511d5f72a8128465088a228b27309c1d48c12836b14ac2e981b50b251e963d28b7a99731c8465c55b786460a8c15084ab05f20feaaa4c1432a9155ce1d68ce6a7e75ad49f954fba9f60eb41d58b82aae30a2c377556daade097c128956caadf0d341aa813f295955b6a0c94ad069d2e765d98b92970f2e1c1d983a917392e1e64683ad173d274e4e98a252dbe2e1a51ed56d177d137e26f8a3caadb0eb4670551b875a337a3c0c3350f0105960b283fb1e561bc2a85c3b92a35542634d8a2904b20c648d482d3053a0a6c1c9925499731c8c3928cb89ee30e345704b2987720eac5944d85883e36126ddcdbb1ee12fb65f6967e84af095c8d551c58b4a050cb6c93cf0a92149c8e2535f8d424eb27b4c5c926be1dc26fec6051e65221e13088869b970984ba14bed81de0b3a5e9d255053922fe45f8dfd1eb6118c7b44ba7ad163d0c230911a970b0edc5d341b1aa1606c42e48bd295bf2b7c1d483b3176d2b7e5e583ad19d901960328bed1b952b7656f83ad075e0eac56e4adfaa122e141dc8adeaa130eec1db8af4a9f72fdc1db8b9ca9bb4b9c3774ee79dce01e291fc0c304fa58da51bca37247d1aee1f1821704020fac06b86bb2b6528de1d98a3697670eac1db8bb28c4b034cadb41638e2e18940b14ee383c63b8aa69d2e70ee152760628328a8a7534c14e53f788565fb29f0c31700ee0a8a9d0d72905524d46363848aa54704240a44fa1813e13121b1c2a306c60a72799c42f2fd92fb619f83b700c927be29389ee824f3cccac5401d8cea007447a8261024e2fb49518fa097db19d45f64bd9876e2f625f6c01d0c0e5e8409392a3076e19b45f652a3803a4a4681686070e7a09fca7d84052cd1474e9c0858a9f4319b46404f71972a0eb460d4dbb876e2ed61d58bb4983b36ec5cbcb97075a30726e5c3bb160d36ee1db976293df098c12996e68fdf46ac35f43438e8e225c41787ef25220d0a44cc3d306dd1afe09686be86771674a544127803a04dc34b89ef003a1a5c093813711320ceca83806306465d3cb0e8f2b108d226638b8a06909309849d0433bab06018c1be833304c2474c31583510c121844b854127803a04dc19d8127043e0e0e34b83232e9e1bc427388a686770074093833b026e0e0c1c3cf0d2a0d0e0e031833325450cee34b889882c714ec3894127803a04dc34b812702c60cec10f86972b06018c1c083232e9e3b84423860716d10cee21788492f39058eb908127803a0cec12e8163086610ac0318137293a4a8ca83869706465d3c3788383024d0cee8d9801c82c7007434b80632f1e18a438787072ae20e1ca00833b02c609ec142837303d61bc46ccc50d0a0e036269bc323108d0a06ad482811acd341e25894a887bf1cec1ef95089933585caf34bd7876255e25bdcbc9075a33aa59cc7c115c12cde1d78b38964f0ee45934a37875a33a2467c9e515c10076336801c81db34c41d48d76803b19cc00e80ed2b2a31e43e094528c434abc31047a587520ecc5da449187623212125c5950eb503b6ae1801d00c603b49f083bd07ae0f4c1ea838106463b8410892870432326406c850906ca1bc437787590d46))) (q (ReplayFast.packedGroup 6 0x582a261c4fb0a022ac224ac5450852520430840558b46131a025c38d00aa012ca58438f851a1f92170c4f90a02275465b8743236a225c6d4882f1b81012e02a97cb00aa0964937804a8293022c24093ba80970a4c10b82e10ad20e3c130814911723f7c0258511086e465c8b9849508ae461ca2d8bf11b0d012e1c7826105c2052445c8293071a085c2b4807704b2094402581a1098610f40158613224609c2261d19722e6130422b91ff230d068628b80cb09ce12f49dd414985260e3410b82e10ad20e3c03b825904a20984144804b256652649dd81490a2210dc0d091ff2c8d0686306957908960fec91081690d19052630686930902210202ac71b0342052402a868f2f6207ac27286f080ab05241c682a304c2097c128825909860152462c51104321452261c437087a101c34984bd0c265af43454055871a052402a825917ca23144f584c297cb47fca2d8f8f0d1a32d41fd49eb829206841c6856f248e0fecb57838d0a052316462838d0bfa0154bc091e6918b0154bc081a10ad6226a02ac149071a015415147818d2a433202ac1a113d6097c128825900aa183421b843d080e2f9202ac78104b2094412f81a1127615bc4f5860d02920e3402a871b098647fc75d82a10caa231495196faa24748841fd48c58986194c9d28bf111893aee3068be58d2621069cc92b105611e060d089eb127615bc1c6878127f6086421b851509c6479a3c0c1a12d1505261c681a1062a0c3c0a497350f022c841a683550e1e5b149bd801b07ca2104141829e908324ec35dc56f11350f968ff95a70d190526191838d034209840a4856f254e06840a4856f0d765264142830f06420c8c1c6884127f60814b6980d92a7e196cb6593c508961d641f248418ade2f949038851089a10144204be58a224ab477f927b0011052612f8261071a068449d923d0ea657ac38593fb069e10dc0a4802b08a21e6e2fe88be8c731e6c31b863922451e6e8558635216d1aee142826106460e340d092471f2215bc95341a1871a0684b9a8be5066a1e6c19186bb1d751e6e0d0838d054651ac0d0973529322f94a568335066e1c3c1c69425062a0c3cb62839704e20a7c1418193042e5b3426191ff0ca61a321cbce71295e0aa2138c437295e4e620d0c71b03421a3c24c8323042e084cb5a8397283e59fc378819328b612c444d41a184a20984a35838d0342085c15082710ad21e6ca4c821304024eec1fd861305f208b406c953f0896121432b84bd0e1255123cdc38d04a209c413089372d5509c6923893b12450686130946b071a0a1413896d9042e08041fb81a106921e6ca4c93bb2d9a0c84428931f2c7222e4b53479b84c21e6cb55c8b92d553ef628a84e724f6032c7de56d984e25f72b69c5152ece21ec273865aad9f516c34656cd8a223bfc25e5647a256447422b91109b4346946d08db52c8e37d2b5ac68f0d5e405cb5a86ecad9342ac22f90aea05340a47c040b981721a1ab5ec2f70561476eb5d91db0172184c11a56bb8d0e1a240459324a96348141aa53a5a2e645ac2348f60a5930e44a58524380ae10f21f2c44d07ca481a272d1d725910e3e1c78293031e085c1fd807724860d3c10094990e16139437782fd0d7a0faa272cf2b2b66035c27293a4872f0e3c1a7870b072e080410b856903413b86a498ee0ad6b1294b7641a1a4860682b57d29d2d5b2af422955eda8b6105a170c38f05c140a6af6902883435c240d056ab871a44d2b53d1731f02226c2329781232d5a8e21c85112d2f101442855ed82ea57b251ec0c301a6087202aca3d0666015298fc30f050a0364225865b1dfe2142959d73706661cf40bf83748f371cf43cd50d189c64c7a7c8c3330e7a0dc41ea8f3d86661cf49594923854208b41fd48bf917e248a75dcebb07f5270e4e18f9108d2118c79e4f919e92119488a4ba7a67201e40a283548beb2e9c2fa45039f2243442818f42acd310a4b345693885e1442087c229021e5f1a8cfc69d27592fc65f8919f21f61b5c8cb56918a2212cc9d6568d8aa6448a2facf49225e117c89044f98bea13e2b05c611069d4a769b4945b2a61479eb4691109bef13ec6d04dc596fa0ebc69c4271871e09c43a944f99b8a37dc2dc84f88beb582c2fa84f8a1a3434422b8f3c957b035c94e4271871e064c55e41f983f209c406b83ea80ab0d341a7805523cd5a3e89190b70c7244f2b46cf4508b64472b45d2072615270e8978f4308ce443a133c9c304ce2c865908354ad13413c82386d720795a0e27e9682ad0f19ac27e92f3883e4bcab42c6630c064c32b41c41f2d03111c97953738e764dca434c8690e89354639d944e9a8b35142128d50aadf0bec3b75487994a0ea464b4b0faade2c3a5fdcbfd26822fea29bd4870a6d068e28f88f3003e04640d14bc58112021416846b9978a0ea435c539f8756337a614d39f185159f634f87172a05189e313977482c7058c2a456718202055a3dac4ff0f69577e28087b4a5c34b843765573817a03241944d5b9ed21c4a6a6cd5b1a992cd659a82d29abf577c6134bc5aae62f126a3cd5f2bc2351ab34cf37069d15ee2d6857aab970ecc1d88a54a80316949fa53118b2a26a237bc6f726213e2e0a081312801132626494af0455372e62689cf18792ae67c58c92949f572c6e58bf88f3b293c3ce8ab8992332441d483b31755) (q (ReplayFast.packedGroup 6 0x101c589856a949b29341e3965f19c52b561f180db141e25268a98ad52295245632d80bf0541171e33686731b550e461c8976905410e3e8dc891522d611748af40f397ca274438797a101e505267ac915308be452a079cbe513a21c2c91e8be50292551c07941a19a6a0ea46bd40f381e62f9412c89270292274419a8fbd0d2a24049dd81a1031f063c7dd41a18d2a535c34a81a1278a0b86206893283430c5c101953e82ff5f94166414997ca03cc0bf81a11452096418c8fbd13a20cd44938149055a405c141818f0531068602580f317ca0964ba1892702323ef40bf8ba113a22524350890127760cd42e38fb90e1e1c441f1814913b212f40d086a31b3a4b3425d82d3071e4ff445c915b05c2454a1c7c11917420f8c1c785691eed367620b84c1236e0b0414d4ba1943a28044ce8673084614e4419883510ca227c3a186f30c3916a67c08d9d1b5d05fe0798fbd17ca1a5448093bb04b25d0c4e8870f0d2a012ca0d85a909121a2c34289270e2209641f18437082e46dc9f082bf112205fc5d04fbd84be51a27ddc2a32c5a0a7a492c707196d171e49285c7004650ba7c8c69327325af43424d9d883e108c6ce4f818842108c6c44f799f222f6a75cca1d140246fc5084d9b85121f92590d0df21da0adc7e64ad588ae45124f5c45d08b24502133cad513d5089666c815b1bad03ce11288ef24aa03cc5f282590165089602583e31dee1c6c7bc8d9b17ca0964493971104ce4dec5908eb9009e441434a8f8123ae08927c8c3ad1a153d568a18f5508ce45626cdcf7917ca27443858d9a9f0328745008b3b11c62cc6a478b3095ab19d43398ad497432e845874f7997ca3bdc2ce940e954b2a941d48a989eef453c7aa845f22913d3e45c91588c9f1c4c206864f0c9a1a34a2c82a09def012c10f4ef59a4e0ebc5b74ebb81ea23ba701c0c30505379e477925501e602ca6e0d4ad120e2e9a6dfca110cce28726d4c45529d6110406b823e9b0f594480b86af2dad32de3478fbb0d09304606980c106512f960258ae097a3114cb598cb4974f1c3c4ec94ac924b171c2cc89252dcd2ab615880b89247175449149d989024e624eac6130d1924deae3858c924744cc6df89d51bce16b46ed48efa67201e40248354903f207c2a2485390a640fa428c42108462f42420c437117d207eb4b843c8f4715cc2a2442b8aee3dda1c8c85126b21512099c3910266116c2329146872345047a6845f227d0c3e1878ef4871b144421b854480a35f2ca58404b87220e34028804b06aa0824be54391a40a01460258211009601441048391085615ac272cbe516250146215804b042215a402885708857139402587a31082169c1c6821111de10ac40f919491df1e8c4918059009621041c688ef1232050cb344923809621042d384e5071a08441aa812f1246207c77b49238f460e34aa4804b279e2104477c43d080a2144259954c90831e8c0258797238a13941c682112a925a8a3cbc84127ea10da126c03d057a1f743cb824c918b1a74aa647a3809608442a284e52616138c44d4545a74a151423184651f0115167bc8467232d13962a2804b041213943d1947707222f92420c5a50b4e10da272c5450096210409b88c502864f3c2728548918b012c09b854522ae10da420c545009616942d38137086d15162a2804b04121e8c1c88b1328ed1e8e991804a8a8b226c2a2804b071a506c10889c309c61b84ad94545809616842d387592dd1012e1c6804a89cb149402c91d5087512566968e0315aa33341f98dcc861f4194232905882673d3c22b8f528097012c028813301e22e9a0a2c02d066a511a099c04b00a204cc34791d506465dd490388a70de104ce0258841028a552409994bb2e6a0d341aa82a329320cd403594ad2d8a150c1878321085215144284133828a012c130825102665264960973727f61a4c24a413380960514128865502660a84aa4805109ca10143d18923247e238492c83fa8f4700ac38d8333126e3b0a32ad5490116101c272413380960514187832102665264128954909ca1014214802b28b217d42a2d7671f7904ce187828504a209840a2954900960144b9b87a31f2204cc2a1963928b2476c34992c1264a1a3436784e710a10516420804b0a8a5cd41a6835505460a7ca4c8711066a0514187832109ca0a0c32a91ff18211516025871b04be09442a282a1118a248cb9b833311de04cc04589d891df0a8465b8027010a02f40658451155a23ba65bd73702660ccc38d89d9a4be4c94389893786da0fea462c5450542094412f88410096014449b923f2932497c272865523fe121424088c5117d1956306871b082e19544ec91cc8a8b094412f804b0642151404591ff09ca3046242848111df145445f454586420c3c142825104be21042a2804b11de526492f84e50c26105c60896c519693046309841700a2112c06c8c110eb2151c102857098235b1434548ef80a25cdc3d18f9128b205f4199837511de1c1c0d68cb5082e1392556c69300a9210612c8c108a8b012c02892c91d5248f450297b517ca097c12885110e121c1c83e84e50a8a210420b44c389862b3c27e8aac996b47fcb674bf1a3fe516c4f4490b9216122a5f2d23d0ea61c2c2a1834e95af5b2478c4ab182ea410a4f5cadb0ce22b5a420d20708a5184628888508a8b47fc45f44e5a95a) (ReplayFast.packedGroup 6 0xe4c3f249f784f20a724e8c56f13a103ce03580f30096167438d89f6892b19d4339849481e703cc21b93fb00d503ce0258051072a0e4c1f180f3145f15bc7aa49ed853a02fc32d49eb880a47fc3248009087527468e3889a8fcb15bc2a2479391c62cc459b4225844a2b6a099c59f25d901ae0288393072a012c03588b913a2495414b8295051e087c099857326563f4a099c1c1067e42847ef90fb219e00f43ee82bd04521e4a035c05107260e5402589d1052e0a5414789eb02664fbc7e989190fca0134035413387c649542b9920506a61f948e789ed086e24cc5178133214243ec7ef80b3057a283a4e8c051072a0e4c4e8891513d528be33a867324c928ae49c805329f127de3ad869515c127ae025805113bb0e4c10f49d180a20e5402583930e3615cc1c6821f132b169c97649339b4216a48b549158ae250023cdc915145d1e5ea2d97810dd11d462208da90c9f00b482c45c7a05e2b3211ad339052608d229ac5a90b8e19b46c243919b7e267450e842305c328445008a1d2a3a57448de42358a1e1bc20d6d6bf2dba176a079cb19133a03cc5d041338ae64562079c11d0251014617080f30b421c6c24c805081b724cca7c405180960f8c06d82e101e606b41a689dd069e090c128826104be046409781430722595434984370a6a0144ab6823508aa02f483e88ef02661d42028c0f3035a0d3c0a182e107220d3413096550d2610dc06d825113a2184c5e889dd00a21e6c3a941338bfa04ca29ac99d143a108c29a439181e606b41a78143069a098412189dd0096036c75c864e835b0b84079820b01e6036c38781ad2ada0b842d0801b132a0d2424482591b82098419a8bd11d760e443cb919923da51646ea499581e6036c38781ad2ada006c307c3350c1d0d261a4825912730cdca7c8dc12bb624ce05580c1037d183e7dd94e51c0623ba1c8c0db00960e4206dc04b05c2254c07983e301b627441a793eb0286183cab68089010a02f4064806314320ca44998a01164224e2499c06307c6442465e80632916267450e89cf132924561d683b319dd193e1f1856f2209183e30780f301b60d344ee871b122a103c028864e922b183c07980db069e050c09789d1069a4fac4ee825f04a2254c48a82890cb61b14158893293ab2b7c3378a36926715bc1388e4d071d245630780f301b60d3c0a1812f069a097c12893eb13a2012c4998915046e09c444d491585422454a2c8271071d24ce07980db069e050c4ee89530add036e17080f304160cd417080f30b42012c4ea956d123256f41a497e701b6032405e894d123627dc194829a81b7018c06580c9017a022c042801501120f8c499937912362864515843f01b62b5450785fd22b1275619b816d05c2254c07985a1009627ac1aa826113aa3e6c2b7826700a25bea4f5c01b004e0b84079834913aa112ca72827d27e127563f280f305c224cc17d802712931b0c9f8426787c604a413391588bbb035ca0843919eee23bc76f42e181e6012c170956d01120054011839112d61d64b5d42e18bba0e44347861312921a144e882e12a11252600d802b005a12f434790592d76121415896c501864cda310d653261117761c884bd0bba188420880f31b3a00b41c889488bbb188420880f31b3a0e44025844b0bb92526342869517a1177600d802b004e00b434289d50eb21a5415880c301a61772418c6370c6a42e2310c01b0056009c016839101e6012c30988310d0a27543ac86950562030c06980d70bbb02ac31085dd005d20c628880f3080e2c4c2448471117e20c412c918d1bcd20c62888e7100960f8c418894913d644fc2319146906328744ce8a0f08460eb41d996a10d7220c46724d959afe0ea469c4d43905e28744ce957511e6350c67b83c11b291396ae08897146e27d4aba8c908723012c07984e51b3a0e442d3896b2ada10146cd439181e613946ce804b072255b44b58089019213c43ac9379202e11524b5c96b2b7d0e4607984e51b3a00b42088391202e32dc12c918d1fc90e46272839109e2254c229439189ca10141c88e7184c239c21c8c0f307224634272804b1f7a3b7c0ce92a69f7b009c27886c5040d0e4607984e5080a2c4c01689f7003613c42b9805107213676045840d2ad913263339108881700b4015840b1f2209642648eff1925366e34985a7233a59344ecd56d0c26241e48389d889cb03cc27289ed8b4e1c6c9764621ada253e229aca1d133a28444b0851d0c06188429a44e59b36532c6ce80f309ca3ef44ee81350e221c3cb038437082e27b404490f92b7933266948d6f077e3322272cd9b299603cc83284e5086d419658995ea9eef030c06286ce9d771c4438790649b3736740798ebb13ba46343878335196e03cc75d88871b3614443cb838e9b37012c0798ebb2cc2463444389dd1b3a366c960819d1dbe1f9413e86c3040d366e3878711082e366c7bb5065882e3dde0d6956c9b372c4c6cd4ebb81e615c475d8f76a0b3184c65b4ebba80204dc21b889b1d760e3a7c0c2f106513dde0798571280214441c784371e3f098447a4edf9e3e1b3ca4e8a089b3b03cc6ce8f77026a3b7a7bbc0f3011655b420384ed1eee03cc045956d080e2c4c2b44d9b8a22366c4204a4d8d2a505a4b0ca4d12c13676079808b2ada367420384ed1eef0e3c28980f511353676079808b2ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5122c2c25100b61ac4025871b292a23a424c8507211a4e4c38385850ed9141e358868f0dd2515c91080c32cf64c021a8c34900b60554a3d834c828b1a3c35881450b0e1bb438396c5211904ae095834902aa016c358868f0dd2094438d83510a0e161c0a286bb8e0e41640d5908c8a0f1ac428585070d5242343838811269a1db2354d4572442034c2eb930086a309441a8848920b10d4612f8251272250ba0a2c587179e2492095c34900b64e440aa81452cc2016c34786b100961aa41a8813902565aec91096c5260227c4376414580520512354c70b0e1e51821bbc15506ed127e02588ce86ef4a645f2434986920ccc0aa8be513ca0ddc082c73d04fe553c1b881f502090dde1a4833302aa0d34121801d0096483c4308adf146e282c3d24247848e12fa1a4c05b0692012c0aa871b17ca16843ad85b7093e050c7e98919069e0ddc51545b78b42172449589652ada00b400d802e87e31ce4360860d299e57c424a85cf0cc20f848ff82f522d10d260aa804b17ca0d241f8804b0b4e25ac4ec44958d821ce4a188d0d0edd0d260aa849517ca16940a1966d1fa624641a79549069116d646d8bb6892b148c2cb88d30e82016c0aa871b17ca050cab692531fa60d3caa4802d00561c2c01785d10ae2081c3649199054b5dac3b741ab8d1e1ac4a1986e92d8a00b45e7415582aa0e4c3a082a50355036e02980da854b05542ce837d00b60a940258ae102863f4c48c93572ebe57a40d8870b27de097c06d85c9005d0a960aa83930e824fec0d5c91517c90556025837d00b612541d382a50b6a1a3c38d8ae12a06161c385871d06a604640d58d4d02aa1d1c44b882f075a14cc67041ab8e8e225c41783a907661ae40d593c9175d161e35885870ed916d602584952ac22b82152c04b054a12521dfc331077e521224fcadf146e27d4099948f1921125602589d5146e27d41f9c4231f190fc64ea8a3713ea4d0464843a7852250ca0d5cbdf11e62f520aacb9f178623fc5df405b9e3e016c02581550d1e586c570804b0356016c0aa8051072a2804347961b163228741c981292622561caa3899d023a19cc6a1920e8357016c0aa804b07c61c6c1d383190d36561c0d588e3166e108c50384371096450a1d3c04b00b60a9657081ab8b421c6c24c415580a20e54025805b092a096418c81551402287427282a5113e216c0d583a9076a179458c8c9307e259d468041ab8096014402d8395092a096418c80b302aa280450e82a5112e209404683a719e20ebc58c8c931a9606ac067849f258e28421d3c04b00a20e541d3815487e316cc4b043a79402287427282a5113e216c8748960854b19cc3a4415580a20e540258155054a349c1d48d6c854b055402d849506320964059808d00a2012c1c982a507520ed46908d29164a48ec649889719f220941d380cf093e4b1c69143a7883210947e98d02854b35bc6738ca3153e0fcc6ae415580a20e54025839302aa0a941d48c9b1a7a1cacb4c9612854b2a946558d8319de0cc4aac8d6282ab012c0288393092a016c18c825901661aec0aa83a9054a340464e91ad0607227c42d9674854b0ea415988a92cf2501491d85b7113e22843dd885b100a2a3471585eb07e2266c2694155809601441c9849500b60c6412c80b30d7602340aa8d771a9633c465683af235a2cfc44b88250356033c24f92c71af906ae0258419084a3f4c6ac415580965014650804b00a20e4c24a805b063228a44549405153a48ec44a87f3112e1fec2d885b70b6a1c7cb3c82a505660f8c368821f0382338c1989483074e0d740aa82e703561f1c3bd884f06061aa431b90ec8d77029410f44e5999226ac4fe449580a20e54025879b092a2f9402d8d87009628dc3d28665019e529c272449580b655845f2405b9e3e016a1c8c41915710e3e2d586a31321099e69783a91ae9093619b8a2b091643e2079c0f307520ebc59e41498f262cea079cb2d076a33ba035c3a9076a2cb202dc06b01e616840e08051072a099c45c839300960cfc0a49255052e0a5414780b300b6075c1a981ff041e0f8ca1a8079009a3f4c59983912136451487690bd1f9a0af411488510499016e92a813f032a01e4062813f0286016c229856f071d05260358051072a099c025814901e63f4c028839504ce0e4c3f297810d7503ce02883930096125407942e188824cf43424149883222e41f182e12c7205242fe8f4e84cb167413246c58d2a5f8a326d1a91f1e32d2325c69327591926271976884cf01ac0288267052a0a3c32485a1240a0d4cade81ff041e54fc9824649809601441c98267092b0a5c14a925501662b82133c26701e601ac2d0940e84cf0144079849500d64c4c2d086492b7a099c38d864b04be0a1c1a289eb0cb61b144a4464b81e61254a00806b0b421924ade826706a652ec38583351456192c2f9802e8c9718342d095bd003656a413e823727e20f94a73449584ce10dc324806b01e616843068907092a585421e464980a20e4c1ca80f302861c6c09f83470696099c921856f08124b3421b804b097a207c32589ec892b0cdc19a870f2b7a3e442418a2a84cf03cc7e9805107260e54025864907c615bc517826714021254814464980a20e540798fd307261c6c1a58347159a15bc4e8889b081e112c20686490c9a0024bb4829c959b01441ca80f31fa6) (ReplayFast.packedGroup 6 0x3cc028837d00b60e4c04d804b027209640d38cf506a604fc09781710b7e07c409a4225809601441be83f100b501a6028837d00b61ce434a86c112365edc98c93c51e1e121c244806883e31ce4a6887f90d6e343432c41d5892a4352028c051072a544c0288395142e016a0d8c5012d01014607980510e3604cc0aac1390096169c4b58259231a3ee40aa41a18d321ac49c88d9925c105fe89091152cb626220a4c83b0ab5050e3e08138826b10dc2888573126501ae3e0879a80a301ac04d804b00a204d40bf806b0e36050c34793912a0655b401681b128f605241a6414380d6068409a81430136285c11241a1826a05fc035809b0096532c44385711b2a14448d2912a826b01ac04d804b026a014602887c12a261e6a09ac17f0b421c6c24c814300d6026c2db96410d2a1a440d08135142e0e320d0c34f06aa097c126414382fe01ac025871b253259b40a18b1312324c4c12b85a500b6094412c825f069e1954baf81d5087628ac38581a1205e08f42e881f123321b2450b817f262616940a185491232081c2b8417f80d6012c0bf8b3900a10b1e6d284471b65099e4858cb684cb09dc13d8aac844b10dc2b48511126507563868613087615320c7c68b0d0a1b24a2b417f80d6285c07941498b0e141c1a3406b80d605fc0a1834b02320e5404d804b0292182c0c7831903a9063e1338d9504ca063a0bfc37d00b605240bf81b1863250ca0bfc09b06fa0e541c9814904b201ac3058353066e05b40bf806b029209641a98337066a1c2c1be805b0726012c38d85a12c82068411682c729f106862e489650e221c2c0d8417f917215c4205822520d101ae0bf8f71072e09641c983950136012c38d88f51b8a01ac0d0840b8a2215c48d2919680d7046447a8695126201ac0c7438d8ade0e320bfcf7104b20d4c1be805b02fe3da41c98ef6872f0df45bd422d850608b4ab7417f9ee209641be839306a61c3c02d804b0d2a05fc48091a908161c2c1cb440ba8a602ca1cbc317072d0e3645c84370b5245ca0d5d2e90b0e06ac1a3c7072119063e0c78d7e8343099c33181a0854b006414141d593521a6c0ea82d284cb0ea469a8cff2d0a342a130c5cf07c103ce04d804b01e506c60d8974682e3026c0b8424dab7a24e209cc04b027107c633c82a4831f35d46bd8d492d0a355a0a4c04b072a04e604d879a82571a1c3448613091502760dd81f103e61dc204dc71b02561f0412c805b0d2a240404e86c10e7218349618f9f0c2a026c1a6892702923ee48dd84bd08fa3cdca56935300ae04e43a085170f450526095825901361f0434a805b013a4b0c39c86c112024354470943b26323674a6b831702924b4a04dc12b0f82016c04e86c10c2a183439c86951202096438d809b097a435414582d301461fb408496e6813704ac3e0869500b6027496187391202096486a88e128764c64206806980d20a2c05940698d82185430687390e3601a41a3804f270901a636097b70fda026c03481498ba6533a04ec12b0f8209640a4834d124e0cd40c7812b04b205241a683350e1e1c2c493809d0f821a54480871b049a09847dd804926a62e9c9bd848108520b0402a4261825609640a487c11499052604e83930292093638d812b00961a548dd82591f7224040aac0a5192651bc18682af02aa04fca0c84bd0902102cb2641558b4e57da0a4c04b0e3604ac34a809d2376277209ed1a917a5027609587c1027a096404e834d124e04fcb30860e827b04ac12683190256012c04e892702aa098409e814884c304ac3e08259013a093418b834d066a23bc7dd409d82561f0402d871b00961a54130964104b202744d486b1063228a437682d3055a57e42f783e10ee502763a0812b0e361a541309641072609942b68155013a0a5c1c6409d82561f041c982590d2a098416986c5013a02848d4952c8a97174c4ef4485890a0b86363868484cb04ac38d86952c8205543a0952284c304ac3e0869500b6096413082650d620c6459a86ec84cb012c09587c10726098408c815504ca2c3c52387c511b90986025812b0f82016c12c83530e161c3c170826082ff1a540bf868b0d0e006c9a84261809605541308148872f54aca4d932e85c31ac4408908d2f5a1db2132cb79075e16d2130c39302561a54480826104ca09641a987112e42152a130c12b04b20d4c38787c10d2a016c13089a90d620c642cb96b90d090986095825906a61a5438782e10e36093414b826111a21842130c53f0eb5093609587c10d2a0964169944d0d890556095825911e904ae0958849025605544628be482ab04ac1308e7100b62f9412b95d92426093409f8154849b39c413082572bb21a4430397e706a61c2c126868724421dba126c71b06a61c2c388823d080e1a04363950304990d263b392670d0905561cb94af05621b244f4412b82aa0d2409586af0d1e25347cf8051093f1cf413f897686ef13b4779412b893e0ddc095449f893e04ac00e81550e82537224fc49f0255143614286ea86a3009c21e919c828b5aec04493252aca5b9a095c34900b61ac434783510dd2097c12893910e36161409591ab23aa161c0a2870720b2101c242908d28ae1aa491080d307161aac980412b82aa0d24095835100b61ac434786e904be1aec25e850b0a1a10f43a893390ad6479a35dc58504a2016c38d85870d76)) (q (ReplayFast.packedGroup 6 0x2184210862280ef014403b43218e46273a03bc0771ddd06a61ef873b02861db40d485cd07b904f638c85230cfa356a03bc8f5066e01dc37a832100a22b7432a87f900ee1bd4190805115ba195409e80511f56496c36283ab07721ed458e48118b5650c2362c0510d8a46b43fdcbf7075e2bca37ac051103d1b3636686aa86430c841f346c5913e216c02889410d5116161d5858486431a541904655a926525a19bc0512bc901de03b805111ea579203bc67300ee1d4403b805101e72c2c1d78c2080ef04f41f680f307560ee4be68077163a4aac44f885b12820cda03bc13d07da03cc1dc97cd076e4aac44a91af00ee0c8c32a8ae30d362d7c1bf8b428cab04f41f680f307725f34955889f10b6227440a889704bf2094430861081e7014435480f32556227c42d8051027a0cdc4a08faa81e74aac44a91af00ee014409e83230caa097c61e869b01e51956955889f10b6227440a8897104a2184028813d0c223eaa29cc68f2b1d0fce1c086f481e72d7c362407780a223d4079839900ee1954033407780ee1fe41f980770a721fe633783368a73014429c871f109d14e662b9341188d01de09e80f307320c8c03b82258d1e59fa079c0f3044a007429c422581e60e04028814b027a23d43a087f900a203cc00e82250e3e1fea3fcc8fb0d9315cc80040f391ea221c40880f3066e19bc36440f3902223d4364888710220ee43a4889f10b60eac3fc813d163a523c0794811827a221c02888f51e2621e44088c6f18f630fc47d9403189d2046337879d18a62044621488780a223d4443868f283e1abcae8832107720edc19a878513c6457229cc3b900a223d43a48897105e0fcc47d8b53168a107c29c43f3827a0ee43a4889707da5f341f982590a6e2d6a1f9c3b90e92227c42d889d102a225c412886107e618445a0488780a223d478988790d1e507c3578321066a019c12f84250cca24bc8ae487980a23c4c028813d11ea1d1444f885b109e31bc428d675187d213e02887fa909747f4391947d112e2126a608f148f032abc20f8ab4827b04f43c0813d2e6a2b7240fd16f15b91e061c08655862a0a8c3c38780844b315c6238b0b044a29ea09ec051103e04f447a86550d9219d463d481f8ce61952408c42522b920165c683bb15f91fee78a89cf0d511fe61dc8b5726822d1a32ac3e70cf219523f6c3b916fd195610b805111ea1d2444b882f0caa23ec3f683b92bcd1fb647d8c4f27aa317232ac051042e1d2444b882f0fda0ee41d58f230caa2c723f6c82f1e2a1954534882f0caa2be44fc8c3886430c54866944d059901de03b832105451f1e07a8514827b04f41f386af2e2504f619183e721a640c410b813c8f8b5adc17147a38d221e8a006c35b0019121630984848f830e7c9f147bb8a4a3b2a0dcc71103710cf6028833c840f56f410344df80a24cfa030c2e909bd01060208060824f581c09347a58ce23c82017c5bf005d1e8e06b93748f3f1ca47c342e583822aea006c2e500191e6e384964e864f234cb1f4313a6822eb20d5d2e928661ac4347831d06260c9c374927b07b61dbc98086ff0ba606aa35dc6bb18851e4e44f885b12811d461dc83ab165d1cc61d58cf88e170eac68146f589b2481c075949a8a6f218429b46cd87723efa364c3ab164d19e638c86788d8f4aac44e877f10e646d460b83c718011b1661d837faf26549c1bf46bba682314a355ca41075e2992354caf9075e303a33cc6951261195621286f5139d1846978860a8c1f1a944fd460bab1213ec21085b10b66125c96d846a8a6f109429b45efafde536a2dfc0870116163a2dbd4af23a516d61d48c228b0f27ecaff86a32e3904b63cf8fcf025a15c22c2c3b916390bb614f82ed23b9156e35191b48a0f148c7e7841d126d12563868f8b2f1510361c084d88817169400b814129f10f9e0288adc872f4d3c95f836e872b4474895845f1e8907de0fb85da87270f5c39d8de4871b0144a7d437d80a2274a1b8c3ad18290d5638b86912c810d4e280837e869f0eac5d7434d97120eb4607434b989a30f420f969c85c70b8c5c8434787720eac586434584321ffa19bc05124b50cd6a85955e84bf097c57c426187760ee45c8425f87765d0212cc3b91695095e1008213036d09469bf82030add093643c938c847b01447774225a0a61bcc4e741f5883e48a20f8c72311d907762968238836f5f9c0a1417188fa03620aacb772bb5050e36486c701b1026e398809a827f144489541398d1e51e209ac3d90d99041667e8d2d26823422079ccf31a12036e4a08d0281374b949124093812632ec3968cd481271cbc3988dd281232f8c0498d8e811f0f6c0db406b91122502034c1dd28ad016ea7c80db2bd10146028895300a2012c38d806900d6016c199873d04fe553c1b881f501220f9c06b82fd011e345c5b5408f8666553c39e808e80d70144035813f00d2012c079859b12d655b4016802b003604e43608695028901ae035809b009603cc8c6879a80d701a4028806b00b60ccc082408f82860dc2035c09b009601ac0aa813f00d2014404d804b1ede03cc047956d00a2026c78f86c1097a04d20aac13f122a03ca0a1c1f51e7904fe0a1804b00a2016c09c812f8d825edca1895f1055a0982034c0f300d20554025809b00d203cc38d96410d421e6a034c12f068a01a409c412f844a) (q (ReplayFast.packedGroup 6 0x3e548939473226e1a0486d42bf87021cf413f8029085223b486d82bf244123b621483d5070209fc85883ed06ae49843ec87eb25aa087407590e523823f12214c381085123a63ce89b90d4a24ba473c50129ed226644c93dc91c7079c1114899a46623ca3d0c7a121ee307a33fd3811db918be2738ecc8c1f1c540c141f5888e07d227bc22109ee3bea23fd20b23f5099e335860e82772334424412d84ca226455640558d2e560c191974f108e04ec02a86972afe5d3cac1812d233e181c133405580aa0e0a09dc60716d104b633f86812d290156291869d11c210bc2b8862f1f9e049c096813b08fe0152470c7bb25ae27bcbce48dd8c0e289a46dc5b111a523562d988d38bc6286c8fd44e989d22702468c6a525dd233e3358f2e918b52bc26248ab8d1e1ffc37448a391aa5482450d55d2a3908fe0fe83fb041a0f4c11f47a187520eac61945d785b2228a1e5c7a108a108fe34780d90ffe458411f4339acae175ca644241867209021e4c3c907965cca363c70d0e225ea20fbc1ef03ee1b1a444c423186d205e210881725e1221e3dd8311086205042a74879990e198c641484f9612307c1dc8b2c909321245cc83ad183d21261db8e76903f14043cf47fb8e4e1fe622385b324511cc68ff8f97098d1bd66bf83b1190d1b1e2cb86ac86e322e48cd424f8a4a0dc2123d1a51bee37d2120c24f048101562d1824700a907ce9f48a2704de5d2494281f313991aeeb6d8e088d5b148c49b449baa7e1962167c2af005d02160448085059d102e050840a88f7108c2108d3e885309fc39e87d1269e272a1a8c01506a10dc621484bd090257b21a6c59f1a5611ec06c42cb81120b2a014c029067209dc9db4075893606ac1b8805100e21d0403a83a1069901d60d5820b00e9126e0d58693275206ac1b88075143207fc2fe822b08fa4fc4a9a82ad296d11be135823126950dc6038837c80eb0144339807485571204b73407580ea06ac03882ab0d261d049d48370871f33ac9d84371874215cc1a6ce9503050d1e127825b2c0249da03ac173035607041a382b3014a060c759819f1c6a01cc70c807523d90d1e32580710e92225ca608c248557274c038c05100e100be2cd8965005d01c6339807084eb1c644ca40dba356517a038c0db0c9601c206dc1ab00e2169c10482750eb60d1c3a080da84eb1a4c038425f89de13c43b94225841a07f435080a5062a4334a5b82ad01b211f4b26822b296612f48b8410586e22e3a06dc5731d6501c61558225035601c410887310756577c67e407180e2036c0d580e58d2a4ea206dc22505561d2444b9575068e227c42d80e50756036a072c61707560412038c2ab0ff208940d5825f05560824a7d87250e92225c1db88950fe622743bf881510c21d741f6842125e209d41a684fd13f6191c3e9846f09ba0b7494180710d5a0394180434d865a29745f0960d103e48ba155c1ab05564ea434a834d044a1d2444f885b068e2e5c1c7894117210e3e1128749068e227c42d8b97075a250460b42ab835608943a4889704222fec3928dcb0d76227c42d8941298630da12fc25f05560e3c62342ab844a0d1c12f849b0d8e1d2444f885b128208941a3825f0556126a363c3ab1a75126e3a4889f10b631dc4a08c88871f0eac680425f871e1bd4112825f18860eac67e425fa556225c1c7889f10b6227440a825e871f0d1c3638731044a0d1c1c786c72c6a4aac44e877f112e2094430871f07da06ac0e086950842531c27e89fb04ea18043e986a30d4e22ac24d86848d8f0d1c112838f187a1a546398c012556225c4128c170d8e423c3518c71278a11c49b7438fa7e60d1c955889f10b6227440a8897104a21843e28611071e1fe61db973a871f4aac44f885b113a205444b882510c20e3c1d68b888f4f0f6c1ec94c5147e1c1c58a438f982e18446074347842206aa112c1ab064608441068224865746d41c79532835701440d541b5a29618fc85e41ab9dde19cc02887a715ba1fe40d58725068d06ae19581ab0e8a225c41781b507720eac3fd41b5912e21842cc84831092510420c87030e02188c91193e9144e09bc12181b51f722732195c32b0ea1212e35085990906510438187010b16415451381f30d6a1ffc6cc8fa08ff31fe456e48498d42120ca208b3329121bfc380809f0d160ab477647f98ff2212c92d481f877a42223fcc1ab0656239c0794345a926142c1a293d88f4f192c0d546f58a021e9c955432b80a2207c37a87f90e3e0fb419583b9075e30547d585b10f06400a195c71f10920cac2d8878324b5212657f83ab1645207e56e86f50ff206ac349831d275a4aac44a91af112e20bc42783b9103e0dfc424484fa55622548d78897105e213c1bf969d08463132427d4c11895212632a8b50903f53045a746f58dea06aa3fcc1ab0d264eb437a82170ff11fee5918655163d1fe695588970ff20eac42447f98e3e1fe41dc82e51e2a493c60a47f98e3e2bd45918b1f271229121a3c3470ff51bd6a2087030e0219f2362c5230cfb289c9f486a32cc906ae02881aa8cab108c00f4345840a0d120d5c6550356161232ac6a9035706ac1d88f09035719cc0d583b900ee090cae693fe835719cc03b824303560d1c39293fe8357195457b8b0b0cfa19bc0d58b068cfb2bcc392807704864ffa32ac67300ee090c95583dd912e) (ReplayFast.packedGroup 6 0x8740e081c7282641b408182e92166001626880051daa42b433d90a285d3038403e890726c242ac2678ed521460bac4e6876b216e42b41749293288503f68198173120e39b4b8b805101fa1cec7f090b1060a0c3c4858f1881fb49b41b74023804603f40e1c4f515ad008e0b981e902d6008c0b781ef02fa241c028813b23f103f60be8feb1f5e05cc0f7906d038607a40b580fd123242a49b091ff21660014856491b923242a40b98907060a0a8248cc46321692456028814a8fb71f6c856490b82ea3faa483c0f101ee0a82480d1ff215923fe78c88efa15623b623090b491c7119c85a48df9c921d6a447c20d21811c3e0528b3311be120c3508a270c2a1a24386870f0e021c1c1569749111e3b0c05948df836614acba4443383da088a167c69505a64ccc05082ce814f029c303826f055e3b74219938091831cd42b745dfa86e27342ef48abaa863b62451c1730499223e2d3822b25fa162a009c5a30025220e69a83ab11052086410926280ab0c8c943805491070144641487987024f3243bc4a3239206bc2889357086e5d7ca6c88de908f44ecb46904e900f4ddca9f47fd85f646a405c47e987722d9a3f3c5b325021d823edc40109262f344038096822f1c343878116861f150c6ef416d82b605cc3ed822f2c721144bc0802b02da0c3a3edc173263a417a3e8cc730cc631ba3c2c87918f91bbe29d843c87a71d0400e80710741095e2ba85d4825b3c34bf380510276095c405812c84af095c488412d87025f9c1d2924700aa4a443488607025a2ab41e996c729190e96028821702760e94377949f00a223aa377c3d70fb50e961c08211279a085c1c080510276021c0128089002a008c04580c700c65f9c135816b2d4a3e4403b9247074a26d2371c8a32b091b1e4f491d9116919961de97ae8c4f0e7c8f143c98cca432c35286db111e0f24a25452d87363b8227bc9ff033a56da26ec60d202e47fc8d844a581161a5c252841509ba122c06280d5115513762528847094a1c5c26e86e314a613da293ce4f174913de34b87172a0608f226ec697094a1ba226dd4590dd5129634b8607205a1384a7188c10b2e52a2214c2d9213d016e2d285832c4e247c293805a868f18344a286af202e16946c383190dde138421484811926128c1a344298e3212b445343f79e823d1c2bb8efc87ab1a3c37543cbaa6e199c5eb43978462014413543958ce210844fd88830c450e0e15487a328ad0db62d9887686d747fcbc09639097d0cee96c844c86170ee45b742338a5a08ca16fc4a52c790b5e0f581ed1fad0afeb298f7721de1b3a14cd653114d075e47181d684f7594c985427781864e2a132c2ef245508fe90491de845f114c22880c51e0505fe8038ff282c7139ca98415189ce1b3a09dc38102a208fc01492470276058c117929102fe15bc108814b200224bc4dc879d25360ef416f422f8d2e46cc1918235054105fe1c0813b003a00a40b1929111ea098c1088627045e0f2c0bf4163827600741c09247061504ee1c080290e2e054414c823f02c6491c09d856f0422052c528900082c7491c1c0857102c63b8402a4163a48e0e040b1813e847f1cec1eb83972991058e491860703e505460148151051223d20a8c163005205440a58f7f026e3c3413f86070d2209920a8d247070209dc00e830b04220e04014924704fe09dc00e830b0b3a508411b839302c609ec47a828502a20cec11f41519e92017486e83ed040a439c9b1815105ae413483f81db24920afa185c571226909de014827702771674a10813a84ef491c1c0857111c20e0c09fc247027d058e01492470702058c2b790010616491c13f827b04ee29447bf81370c0e1a447868aac82c70e0401483950b3a09dc1ea92a906d60db415182632356058c00943d5850a23d21cad247070215c42c18f7f12460c2e00e913485bf4f3456e42bfa1ce0b7c49492f51f910a6638486c680530e041c9802883cb13cc97b402983ca0a6413f802907020fdc10c963685330794014838104320fdcb1b81e507ee00a410c8211248e0e0414c92552f96481403c804d002e006cb968451057e4e6c95396c3222251d49fb90310f090afe1fb83810bfa262499088b88533491c1c08299254e3b84014821115b90a660f2836d06d600a41c085fd2fbe296c2fa41e580520e0410281e50e7a09fc3e8934f02d507960f28381248e4aa419192a6847f132c22986cf2242137489e41e5a48e15bc38c802904320e0410285fd047e079439e827f1dc61f4211fd20500f24cac00b84f683cb0e0492392a9064622e47a4912f08be4484b1c89c28053491c1c0857103ca070415f823f254e18cc39e827f00520e0485883d307da0d5c1fb90e505b209cc3ec87eb05324954be59094853342c487282d91e8a0a6407183010566515c4ed96d4847f0f541e983810646083406c830b1e8a4954be59031047d0c2e87286d11d2a0fb4071823f05663e1434d8183061610dc93e91610fd244447e291270f224f0a15fc3810852554495341e5a48e0afc0f283d52f3d07961c0857124aa3f1421492a70da20c8c87280df23de079402f9048857f491c2b883811e8a017415f92a70da20c8c87280e303ca0f542b89207043a114c07c8394861300748da41e5a1ca0fb41ab910505b6481c7ab830908a644cc3f3877b223a07943fe947109b6)))) (q (q (ReplayFast.packedGroup 6 0x1d84351932d14ea1feca7b842309ea073a2adca6d0e521d74bac8a7114ee156c53985010f06234c53c82e114e9156e53b875d2eb229ac3e58a708aaf29c4289ca690c2e143453a8667102e29b2286ca7309b707a453c84d792762392206c561081a4cb453a440d94da1ca4206979d0a465974468440d94da1ca42ce86d111a216acb2e8f170a463eb210dc1e914f2494410d41e984d623944618071003a07a453b8c6d14f64aac44b840d14de2d7c4258a6b2aea29a2206c071003a07a453b8c6d14f64aac44b882f081a0ef4a9985b114e2195433c8a6a83d301c446181e91efe29ea0f4c4db09ae19bc13592ab0d2a225c44e889f10c2209440a885b14ca1aac2868a6f03d21844534450da55622548d78897108616c4bc991fb2a661a8c53a83a325764f120f4c8c30e1e07a42ad44db80e2239226bca71074a239226acb330a463f3c027974889a313f4472893b2f5e29d41de88ce89731aac534835514e21e4cad844afa3964ce43184057919a015a255c92f088e292224ad6c10c55124e12e8adc891f0084a5486070b3a5e84a8244758d1e136cb9444738432081409a86cb01b111261dc97cc880707ac51e979f141110060288bfe878b3ccc21788bd0929046e08e811b17f909d613a8c7b18c2051c629836faa2e225c41790d685f73c3463d4147828e31ec13acf0d1839051e63081471886108413a8c732a2e227c42d889d102a225c41281471886033c64086730c1656244088c8884eb496c1089632828f09d492d404f809e041c0e6814685d3167cacc42e18c0a24ec53397a12b950b56302862926b63d9a135ca55075a2992110c539043757bc53341e994ca0f041e38a6714c6230c09d41cfaaf629ca0e1c44716c905f639088690c8500960128089002a022c13586950d1505ae016801b04d5057eb1d878482b31a54170414d83d65e7a054c0510e16313202bc4ab05f6143201dd6bf2dba57cc2c64033a7e21724a2782fd0ee1008e019972f2d1d001600290a90066238c78c4005800a4e748578023006742c40548033120e42c4995817c800b00140a688fe800b42ac483903311fe00142a990b32162067498781c124aa4cac01989071f5e05f401d400582d6015c85690ab0806135400281cf0f59001602b90ad215640cc0b581e90806135422480331fd603fc002890702b2057cb5890b320da429c04391f7038507a602b90ad0806135440481cf903611d20b5c057215a05ac85781cf2152124c7d794a3008e47ac85841cfa15623b40e7416b80ae42b4247816b2151073e78c932b216105ae27a816b2161070e31c90b4830b155c2ea417d8bfa06740e1405780ae42a48ff90ab08b242d202bd0b123fe015c0b5d32b15ad0436086822080af015c858414d920e07a40c2816a81fb0af416e86d5012900ee85890af01c200cc7f5803b000a02a478c80fd215a1e2ca2140fd85aa02a699590af123242a202bc4e109463afa019d0b100660534054817d2152015c2a18405259a5c2c2cf869d0e6102a6483803301fa39b4acd80a90d42073c9da90ae839f00cc48380fd0152167cacd814d09ea073c2a18f30839f13d4019890701fa02a42cf959b029a3cc40e7804f029a10149d99638839f00cc48380fd0152167cacd8e6d05910536483889115ae17f401940fd81fa073c7d740fda40a070401981c703fe0844836814d01fa3c6406e805d00fa42bc174821b099e133448090aa85d342bc78c80dd0f1e510c85682d5a3fe2b5a10dc1db000a1eac3df879924e650f416a83c506ae0f84853417d8066241c4488f1908ca17f48574033806642c40c9856a806700cc858414d82fa40ca05dd61d153900ce2a190a9006642bc483889108ca3c62019c907006602ec9ae90b11116528a05dc033120e015cafc82770a22144c93d84e708e500ce858888b0a86528c2718032800b00148584033a3aa4c2a002c90702e6001485785fd00660874736821f05d23c640f4903302ea3fac0258541255a4e0cafc40338382001485785fd05d205cc736821b038e0744836814d215212bc05d8faf05d23c6401980dd000a42bc48391df0a2e42cc27087da829b01442fe85431d8e05348f4869d26a9086e00290af0bfa0ba478c8e6d1fd605d48198f1104360dbc453930b09624e0a1b7c2e91e323fac0ba903303d205cc0658051027605ba10dc005215e05cc2fe821a85d300148578173120e472c858888b0bfa070e99c81c30437086ca778572843717f42b5923d0e125e2a0e1c5fd043a087c956957d0ae105ae03c801702d5042e0a581470216151a05dc005215e070c25c80bb03a639b43ad41c3800a42bc98b8f1921623e6447740bb800a42bc0b989070176087407ec5fd216102ee98b8f1900ba00148578ff7215205cc0ec81e703da07ac0f4906d2166429c819807f02ea3fac9d78ae5214a123425480e305b642b420084d701762f32002c00502e64954011cf1908d242d2002c9192152001406a935b038624648548173120e0c12002d0b1123242a448d802301fa40cc02f8faf01c205cc4838e6d060a3c640ba8feb28aa429c174821b0446508c0e081d10be641b43ad90b302060012174c90702e62464854802320660c1478c81751fd6150c174821112290ba648d8023206639b44838173123242a407e83051e3205d47f59455214e078402f8faf01c2) (q (ReplayFast.packedGroup 6 0x47a115c22b05c743d40fb8c730a5a1f120fbc1f718de0b8c87a8c75034601c2171cfab0e2a0b8c41987c50d2a425c9d4834a85c70b8c115d0f518ea068c03881f718dd068e63a90f50f8a047c1158c712f4631dc0d38c6f07920ebc0d18b00845743d4319822b025a31ba171c2e3212e3d7a171c7c505c63c3463742e3987a1f1434a82e309171dfc414886516da108430085868697540c1a5440b862a3c6c12e973885c7185c36890f50fa224ec63842d58e6a1a44a1d82d4845708ac8b787c4845731c400e95d5113a1dfc08f8f39237e090c3a0848b08320f2400e87c5014a2ae48188c7283470b8c00e92ab112a46bc44b8843105e1d044ae849f0c1a08ac63381a30816316cad686a3097a18546b341a3834602a21e4cc75003a129425c8c772556225c42183c8897325747bf44a5987a1a3c24f811f18e20ebc2458b01084a4ea405443c998ea0fb44ae895912b631cc3e284a5023e0acc63883c91efe31da252cc75003a316c3918745112a46bc61e89cf01525e8c3e2811f18ee129463393490a425f443b2422b98ea0074955889d0efe225c63984a501523eac1159575187908ae24192df2a7608aa1e4c01d255622743bf83c8894b1a54a92448b819e31d2227c0d7091507963b58ee903c90e2e2fe827a865f0e0477041f79e1a1f120b6c4552c721824a8f411f823e014460b88f504ba5ada08fc051182e047c5488fab0762113a08fc051182e134408f8d2702e6014469081f7134600a208fc16d1a42233408f416d80a2305c6908cf90716349c2528d290972325439584d1065e24ec691816d24d202a428e8d0e89730e2c4668d26894b0e2c69388cd0716349c67c8051182e3484a7f8a910972348c0b686030cce02a4090930c8717348402881f707163eac67c8c171a4219cc21083b7019e2ec469193410e9202a444b8f8510c234945b684fd0de6191c22192a087170144690867319f2108460b8d29255640741db889701522ec443086950c46090c9d4807682db0e2c54884a5099205b21c5c38b1a45129626a84a51a42348c333816d9a1e348c64a844702d913563e08a908993348c3358d2487170e7ca7f8753071613941f184c8879b25cc430888110be46bc35290c708f247ec50983cd0db907de60b807109a1047e0fb8051182e13541cd89ff0716047c2b544d599ce01441d88c1683ef01d4693411f9522047c0fb44d18762339a25cc051182e0ec449d8ce6894b014460b83b9164a1694a5443df863a2fb4400438b9a1e1594054804b182e0e749238a05247a285c64a8d230e121c1c1c5882d21ae578490a8d21121e33e21c5cd291a1e02a428e88392aa659ac3018d191a4207ccbd0950511ea1a440fcc983070507de50b817303ee3d5c0fb85d50b2e3254687815b02e65b7481f84e503fa141c98386ad22fa13bc0e390472086160c995845f1dc907de7eb8d0f192a056c0b9909d1a52343c0fb8d190b724c7482541f783ee176c817903f209647fc272875f108e13b41fd82f1111d047e1978a91192a343c0ad89a3077a4d0c91787f52e8a0ee40548b2503f2412c50b8d29110a2af42dc8d190a46176c4ef81c71f260364a058fe320720be481e81c9023e00147698fa483f3285c0fc43778d4a19a4a2540338b9250c40194215842a5d6c5b942158cce19ac5ba409181222d9209ece27011f3a9c22d8ea0806724ac04793730e7608541bb838b006604f42b7438b811e0ddc10a8d5107164dca1bbd2e31aa217241ef892b0b2a082c1bb962a87170e2c2b742fd94be2e640908bda842b2334047c92b0b920bf43b887730e125d1c0f3814305fa17243b887090b2a162c2208fd700a2023c10a80f901e20e842fa43e194a206ac47d42fd83d6023c25282fd07c11296047944f0e121c1cba3942b2346023c1be447f8392335a047c08f081b08441f3408f8b9216542068211011e162c24385950b9224aca0686ff297a1dc2047c7090a56023c3b8440d8b2a262cba3438b8ba213b481742e9ab3a4892110c3ab04410b861db822084d707a41db8a56844301440f4c1e914e6086e10d81ce83d323d412e826a839f088453b8a7b03d2073c538850105d229d439a8a6d2eb20b843948a730ce2155c90d86a30d261834a1d91b1097a1132174ca7b044229dc0e78a710a02235453641cf83d2073c1108a7714f615841748a73081a29d42528709071629b420c847e894b07a40e78561245a2392206c7352ef10ba60e781e90ac2088453b8a7b1186103447084fd14d107a60e7822114ee29e40f48a73097237f42178a7509aa0ba20e7ca7b14d6073c53484a514e610941108a7709fa11e426d8a74894b129453d822114ee073c53484d114aa0eec52083b314ce0e6c10895ea894b29e40e78221097229da0e7c1cf14f207a4539878d14820eec7868a54839f29ec0e78715026511fe3388aea85d329b41108a7714f629bcb2e847f2cd5088653d82210a1a0ba42528a7285d3073c0f482e914f114361108a6b14f629a42528a730a1a29d45368513a1ae4abc97844a5891e073a110c4a5044229a2252c4a50d55137635784dc894b208c53c813703d229ca110c22114e2123c53981e914f215844ff88e4844329ec246851314e613ec53687e70d4612944f441cf8ab629ac536875d2eb229c42b58863113e073c53c924b044229d20e7c8631166) (ReplayFast.packedGroup 6 0x5940288a2482cb01c400e874900e20edc02897a302ca46fc4b38f7e82cb014403889110d460edc3a08165097a22743bf82bb24d505966368070811307f4615404982e601241d285390d1e0c8c99083d52b6e08d428786b500f20a9414d4049809205cc044832307f607ac10e80bd027501260b980892fc20b7c29c8323264256dc0b291cb205a15c4024814b08fd0b7e29c8323119a48f4bf08709264257acadb8e4d02ca472c2a6408984220834aa881fd05be2334108820d2aa207f404482df8d1e0c8cbf087a70ffe2af41f586ed29365b8413b82df0d11022634793a90422070419183ed02e6153c2b5927d21ca3f143f090db011204ea2a7c7192ccd14a65c683ad18251466223958929ea1572283c59923c9141634c92a48193022404580c9019621f226bc1e907560022268d2bd05a5130603895e48557022c15544b38d0e4ae4345447f87c240020a6c14d07f511de721875a884f1a54bf5410bac5e33746ed40498a9e012408543d1a3fe471c2604053886e10f402987b0877707a41d5800c8237290c08d8b1102422bca1d0c4b30a210bbe90280f10fbe01e2170c34b04550b5e40283b715cd0b3e02884bc8137568c174857901350ac62e794e884df1af406c876f05de1bb2132c2f104c909ae16b929e84cf40d431f905a84630b5cbaa42278d3652e2092c3b10455029e39a86c6807711fc0e4952a801b00342db8a9500762a240928a972c1e002201dca95024a2a5c053811f00761a8c1e48a9309b62a3201dc0a7023e13ec053811f00762a6c3f38a8c824b029c08f803b1536049401d8a9b014e047c0a2c7270a022342092c5b31519029e3188051014d00ee028803b023e2394053c2110d9900ee2db80090b8a09ac54b80090e6600ec38a86950306540c9d48a89151e2a2c28f9235083e16ac2988f890ed900ee028803b0b7e2a4a01dc00d0cce2a52006c05109ae002654c82e1152e19d41708a970c162a6c465800d014e1a9454a860d00761cf40928009151605145478ec5066600a20a2ca8d0c16051454d400985c22a5c3058a9b014e1a9454a860d0d4600345498611112e210c4178a8d294a2a245138009151e11c42dc93a2824b0b8454b860b1536029c3528a950c1a1a8c0068a930c22225c4178a8d150e089c54594a51512289c54785b90249089e546860b1536089c54781458b720512113c2e1152e182c54d80a70d4a2a5401d873d0c1a3b1419988e4828b2a643058a9b00760b8454b80a70d4a2a5430686a3151a148439e83d108865402092ca8d0a4200ec1ab800d1526184444b8843105e2a6454583b5003e23cc0f8857d0762109c092403b953200345498611112a46bc546860b153629f403a807115122a1c09483e3064256444f98a8b023e16ac2dc859d151e00ec817814503df01441d04145a07e154c8ff9100814f05140068a9305c22a5c54c860b15361c7ca2880a704d505161708a971532184444e877f001a2a4c26884f50c162a6c44a91af151a56b45478419243a108454440a795320b8454b8611112e21840068a930c162a6c44a91af151a56b4547889d0efe49ac17f84d109ea54f42d580a70c0220bc1218619059e01dc90a86c51515029e30e861f0832090c90e82cf00ed0036308889d0efe225c42182e1152e2a343058a9b001a2a244fd86a313d211c48ff80a724e22a3a053c8f505c22a5c308889d0efe2a244fd86a32e5208c44f48507023e2a3444b882f2bc22a2c2ce860b1536099c54a86910c0e209446596292b02359c0a2803b116a029c2c496f5026219e452283bb14ad029e54489fb0d460514bc68fcf0832161a006c6070a0e047c54c8a8d0c22225441c91af113a1dfc1708a970c162a6c46588c9091a167c28c8a8f11ba0cac241826f1dba1a8c3d185230a521554545856f2b4e16ac2dd85bd0b1e07bc2e48477103a029c1588237001a089c46c90370db61b74223850529e1029e3c680a6801b2a342a98237001a43222e4d17b0aa6418228cca99151a184444a8839235e225c421860b153616e4ad6966b0d462a544f48471274637f4545450795322a34308889f10b60b8454b860b153616ccad295890a021a8c544921911ba2a3a170ca8d0c162a6c54c85c90c22227c42d82e1091e047c2d995a50d4627a42388507151e2374ac48a8885c309ac1708a930c720e94170831d0d362a4c2e48611112a46bc546860b15362a6408f837f151e13545af864285c317245468a990c162a6c38f82e10a32047a170c68f152617241708a5711ca2a3454c941b2a8e1674321ca8906422a2a31cc5c90c2222548d78a8d0c162a6c54c8a7d035601d4038868f15122a1c19095911516047c38c83472c3612b454a81e92aaa295a2e4ca990b9219cc549463180a22392308c60b15364aac54c460b953201442e48a93119623947bf80708b9301442dfc1e9076e3c3452b45b780a21b322c1c3ab152509ae028826a8217042c2a7455b86324a1a2abc44722fd14ae28088d48a1b20d437e447f83ce11fa204c4090ddd141e391941489cb169444344db8cce205a26ad4931095134633786da894b035425244c983b65dc2049ccb9012512f613a8c86801f1b0c00741b98e0606e2138d2fb04e10d26383834882cb1d640b244b98b7e16da252c0d72bc5127eaac86fb2c4511d600e92aa879311d447a434b8756))) (q (ReplayFast.packedGroup 6 0x1c6438a856e81cb0634b5f402980a200a2068ca51003a0f8205bc6fb2c4102d63b3868481471ccc04fc0511091020e2cc9328810316a4722407f8442002203ec051077501ee00383cc80ab1ac41e4400780aa01441c2800680ab0ec4003c2e900f6001c171805500e211d463680b680ab01542aa407b813e0b8c00382e900aa287c0388475147201ec7bf405580a2027c02a89691e1a209a02ac07f05d20b8c69b974f1e1a23d402a801d205a14e48e491d125ba0714b9f847e80ab0ba469b8f0d11ea5d3c041807d01020154bc88fb50d023f6202ac2e905c63c343a0807b00a9027e171800728fa0b8c17487250e3e1c840e2809f01460144bd189708147014449e409f85c61c8c392897d07560ba41718721038a1c7cbd189b680ff0b8c174807f00e2014404f895f093a1c5c786950315b9027e17182e900fe01c41fd8f0d10b901fe028800705c611d405a82e3003a001c17497a30e8a1c840e2400785d2225c00380d101d601fc028809f16be0d2c1718071009e0e5a04fc34b28ca0b8c0388c6d0d1e0074412945d2a061c0c380809f01460eac4db867d1325028e17189710cfa251a04fc08300fa50a203fc89700a2027c38c88971086014403f80830d1e4ea40518c6d2eea03944cf89b70afe047a051c2e300e2257c1dc890c813f210c03f8083013e041c1d580a2820f210c4cb83ab013d03ae1718741135a0eac16740d181a2225a072c897075608ac24e884300fe020c4b8857f08f62552068c05101a20eb4028891d076e24fa068c05128ba1a7c028884300fe020c9d4967d013e0eac4cb80a3a78e267a04fc07f0106027a003c8971086209417482e300fe020c003807101460acc41580510aaa51742ae93a92cfa0eac04f40b780a202d64b883ab136d028e0518051122e0eac48e40a3876e01444bc409f92964f1c4aa400785c60ba42bc8007009f0e940b2400785d215e41cb8007112e15e4171801d0d2a027c9d483ab1086209403f808300fa265c9e3899f0b36028c08f93cb009e264a051c3ab010601fc42193c7133e0b8cb2180330e061c044db867d0a6e264a04fc8970af2218408482e3003a210c03f808301ca252c9e38955013e590c01987030e0225c433e9341128d027e041807f1086252c9e389550b36209403e822b2796251c027d427014a120c20c93bc800f0ba41c082e9112e15e41cb804f10c20424171807f000e02d405b80eb01a2028c16082c3020e027c03b410780fe020c83b93bf2089028e03f808120de4efc81c409f816a02dc254809f01460abc3409689055a11f40b382aa81d70b8c04180811fe23ff416082c30d0201dc254817e81a3054c0ba80d124aa3bf2068c1e701d63be4b9681bb043a005c08a80d1141a0d341ba82f906e502de03f807d00063ea49df8fa502ea3b0407897532e5902d617180b18e82135a003c2e90af20e5c1ab80b1000e02d405b807d02e6041c9df81711f4a05743d9877b062a0c047db417180f60e4c0838201042e0b8c00e8083225206ec171801d010214bc86e82e305861a044c88076820f1b4403f808300fa020483b906f1f521a04160908120e2085c36b93e520f1013e44b857910c2042430b81b90702013c03d8028809f01ec027868105c601fc03e81cd020e3ea4161820100ee3ee41568170839b1b4403f807d042e5cb47d4908105824f9483886d720f1013e03f807d01023ecc8378a4b0402013a0dcc2e3003a020c1c0912882130b8c00e807b00fe020c03e871b0f920dec19997352e6e095412193db0c3e0714300873d0e26042483b8fc1039a06e2084c73d0e36042420996e6872f185c03f807d010224741d589170f920decb9a9737072e3ecc8378a4b039a495a2bcc12d0aa9157638b878d2c82264c9eb811e8aab01441a543fb875626921d4c5ad234e148439684472b3d0b8e17183a887ab12a48c943a980a224d44a18385875224fa1a5c9a50756257a174c98d075601444a142e385c6084417183fb13fe012c2b382e9069612740f488f126aa04742ca923912a90d2e4ff804b0ace1c54496824b069622eca1c88d68697048491c83b912090ba617183fb13fe158402588fd12950b8e17183d507f601441a5855d05d224b40418385234e27fc2b593a90772240a1c2c845107a0eac49d81c5133614842d6924485d301fc04181e912a214842d692b505d2211449e883d070a49142aa434b869615764aa83ab133d0d2e4ff8565073a0d2c1d5857886970d2c422883d12a215744a545798696211441e8997133615762d695150aab28140e2434b80fe020c9e391a713ad0b8e50a805106960b8a23dd50308f511fe041807d1faa3ec223dc3af11e10eb61d583ad122d0fee02883fa87ab01441ea83fb92da0eac4d943d580a21c541ea849d2a0650fa1eac051125a1c54a8188f6877f524c064430383560a6c38c85a5281a01c435c83bf00e22e1c392867306061d121dfc07100ea32440d580e5053719cc14d807500e205941df83d51a7e2efc64f84210d2a1c9433984fb019e1d1c6a98897113a20942458497258e35521eac07500e219cc23d8f8c877f01c403a8d45015219cc7c642df99c60eac0288c268577056c1df42a580a230da14dc05107520ec403a8c0f00e24d04879423580a243ca0b2c2b300a205941db87c5075a3d94609416582ca014415993f282cb) (q (ReplayFast.packedGroup 6 0x1ccc39c8883036e02d40d884db1b2506c63998739110602d430181b70362024a05ac1b7013e1ccca9480b51b4e36bc6c485ad0e661ce444183a9248a11c441e971510ae261c6da40b5836e027c3998739110602d46f08d9309f6111c979866b00aa378a05ac0930e6602d41d58d2e816b06dc34887330e72220c2b48bf1016906de049809f0e6654a439c88830e3a02a46cb81b70c0637b402a856917e214441238556836f0cb420f94aa83630cb4968409f8e661ce44418693013e06c42b48bf100aa375c6f18df5016b111c38385ad075211c405a91848363027c39980930e72220c39d81b71bea33646eb8e010362378a0dbc1b70d261ccca9480930e72220c39d871d0e0e1ac484685690d0a46a4238844103ca111c0ee90c92312331c0e58dec83cb32ec6e7832d2595077622383a9246243246f08cc3039718f4211832d295506de04987330e72220c39d80a91b4a32cc6d38daf03630cb40db409f8e66024c39c88830e76027c0548da51966369c19681b11b5e06de30192d0836302a46d28da70b5a1b442b482c717e214048c2823f22fd027e399952901261ce4441873b0e3a027c65d81b11b9e1e3482041b1865a180c3319553032328cc41683410a65027e39980930e72220c3d2809f2aee1ccc39c8883012606443c6818f0fd106463c687330616024a04fc7330e72220c04987a5013e37b43c6830a813f1ccc39c88830f4a06446f0936d0cd6027a0c8c7330e72220c0c7c5ad11cd0566301832d0dfa524441a834127a9050e3838709144e1d9c9f4413f991e485209cc707026b5e84051409f883206c2049c0510e662124399805118aa1ccc39c888300a21c1cbd08c7d0c06318c28e873b18121c7460f8331258901a60ee822c8047008c49d80230126084c034807e81271ce4360876f07ea2534a18860d026a0794a70406980461ce4360876f07ea2534a869431026a4b9c09c847302e6019c04f402380ce008c1cd838114060e641fa888300fe024c0ac813f042207f40a187730b56063c808802307360e040338883073201fc049813f04220fd40ac8a0303fa050c3b985ab031e01a41d58c9a80d3008c033813f07ea056450181fd02861dbc3b980690b3617441bd80a280d3008c1cd8067073201fc0ad83811106024c09f821107ea056450181fd02861dbc3b985ab0322063c383931d23e2072c31291f304be1a5403491a9036e0edc3ca41b784ce419a0c7c06700a2318c604818f188906463478f6d0395063e028822b02b6146209fc13f00450566011820d027f0e6c0338051109d027e2b8813e8047019c50b8883013e45bc18a8695010a4f341ec83db141203c4a6281430c2a0a0c011844106ed027e0338a17013d01a63b9876b0d19019e0338f0d00ce0144034878d15b901a6206805115ba064403388f500d2056438b8051036e0f5c3488607031e17bc9d041b780ce05643b781fd041a06da0acc40d00a22b74033878d11ea1a443838191031e01a420a93a080cf019c0fe832700e20a8403381590d2a0b3c1ec831b0e0e1da4342820d24f50c6e1678159064e019c252833904120c6a19cc5a7041a0dea18dc32700ce1a549d4833900a2056416784a507b213d4038819129124e5c06c831b26320e9cae182e10e8e485c1c2889d0b561dfc3b683ab0d4658ec36d827482b30564167c0670d2a4ea419c8327032208349e687f1028608940e5c76f0ee657d4242834882b30acc19c832700ce1d041f68209041a51541fa8695293e4ea4a6281430996056498e856d03a6072c872904920f6484489b93d100be076c16e82ce82b30314a0681430dfe1c043b684eb02b10e1664b8c191a363414549872527110dde2778f1c86730844033432780a245bc4758f7e818f139c97f4053a2e2014a033c32700a2031c0388066818f3dfc1d28191018e0ce219bc071066d0c9e028838483230c9c0c8805106ee0e168b784c086ef014456e83278b360ddc2e985d1041a0c9c1bdc69529120bcc0a194c50edd0c9e0c8805104120c9c7bf807117390c9e2cd832686ef0ddc106837b20765314a6a87730e12152c0a1437b890e1e6c7754377a99201c40c88336869b01c4150c0511739064638b81910d22540a0c8c0511e1a2b720b6d65325f1015e02b83230699015e24786970de2015c07a84af2cfe25fc3838d072a3d015e02b86970de21bac273939d032205b202bc697101a015c1cd834c80af0a8402b82a2869b3c341be431f863e5f12184c051069a317a183c39b009106d641881b482fb1a94331860306ae0d2c0be90cb06ee46fc184889d085221bc3bf87d90c8256ac26780e7060d0dd69d483e686e7149499343618f1a3bba1a7c5b5181d0d361d58d12869700743a44061900252ccb894007800e0182020c00700810d0e00387788667001c2694011800e0042183c0071d910be6003879885d3001c44942e3800e4972167c007060d0b0e88a908522410ade2809648855f074c93e97610a9d0aae9c38d8084ab002c32d42218842222210ec7330e9a48f4a6886b70be255c432841cd801653320e2d25102a506ee02893c082bb34740288c6a820b057408241b998d20eac68d417f80a230a20b8c0c3018a4fc20b3c121068505761db834e82a701442e041158a22411a084c10905720af473c41099cb60adc72e4107831a569c015836101d7) (ReplayFast.packedGroup 6 0x22e43728684817f0a5c14680bd0e021bfc3aa91c723fe138cbc0802d0cb20bc437280bf1dfe45d4b629378815b07940568197852e3a4a056c1e502e2065c15980ad1c4607d675184611d5907960b88197056603a44dd80ad8eae1c5438c875523fe26f425f80ad0fca1c5438c820b0ad21512074c7570eaa03a40f291ff137a12fa0f2c2971d220a5c22e8e96832f1d5c38b87190eaa38ec0cb8e37086e1cc42628e39080e117c21e804d1c15065e2318e3c82e3079404682b30eae1c5c38c8755047e09bc0fa81df0e6210dc0cb820702e23872103c46708c6388a0cbc7170e321d5c3aa808d0566079411f826f03ea077c398843705d61c0437f8715051a0a5c74784630a6a16a475595a900ee15bc0cb844b040d077e3ab87170e321d54751846308d23a6c0ef8e1e83eb1c5c38086ff0e2a1c6413881f51d36119c70f8ea5051a15a432e88b927ee14d2137c23f011a09bc753827185d602f43ab87550e6247fc43d9781202e5d9a137c23f011a1d5c38b87150e321d547568ea70e6210dc75084651c4e07f4759423f847e118422d81f51d4108fe11f82679c4e097e14b8e9684a31d5c38b87190eaa3ab4713845703be3a8211fc08d0eae1c5c38c875508b2117411f8e9d1c46077e21b92fb03be0134462423f88b21c5438c81f51d3e084e2fe856883eb1c640ef96c483cb02343ab87170e021c643aa81e5086e1cc40fa823f08c2077c109804d04e1084e70a82b91c2107960f287010eaa084c0fa91ff0d1508fe73482b91d05084e22d87150e32084c15c8e6703fa3842109c7150e323a0470a81fd833a15ba0face63057239fa05ec0bd0e3623aa0f2ce61057239f205ec0cb004e113438c87170eaa1d5c1a88063017a0c645e2851505264ada0eec4611d21072e2318e8e836f128c21b400b982255cc38086ff01f6002cb4f832883631c5c38a88b883533ab471392b7267a06862328ea082e311a474e4143855a5b1c981413980a204ea09ac209005104be1c086c88147098c47a405580aa028a05ac3b10271015609a8f0d016a015414d80670127014464c4055812604d4401805500ce01440a1409380ce0144049836100ce01448798093016a019c0288693025e090c1a5889d0efe007464c89d32c660e447c6412f8696225c430801d05c232644e9861f014a1bda049c06700a204bc02880b505c2024c1a5889f10b622743bf801d00ce01449fc963282b301440974143993204ce00e90f3268204be1a783b1273d02d60518051028604cc03380a3016a04d409785a1281a1d0474b81ef1d2e067c759412f8b42019c09794212c49050e2d0820b2c7d04ce0b881a8825757241db8bc0816b028c04989c900661ac49c8868f016a1db409585cf041e177a05ac6930d62142c28282b1064a09ba051c0670479027e2cf83508127014437f80930266019c04f96431ddd027e099806701261bfc04f869100a25904a83409f8266027c05a80a30e7201440a183091882574c63c41438266019c05a8051013e028c33695372ab60c84ae4413987662e22099c09f016a028c39c8733110604cc0288c4518c6144c63e41338e6602d402887390146024c04f888318c6311424784bd2b8a5a0a05ac133016a019c049873b0dfe04e4b2181ab2a8104e605a813580ce0df2099c0930dfe1a44b2080b500ce01441c340b58e7204cc05a80930e661a44247888301461bfcb2083b916ca2df45a481c32d0d04ce0498021016b1ccc0498707026a1ac43478685016a167c285847d1f3a09440d040b58e66024c0198739026a1a3c38386b10d0a110439d908d235204cca948883014616a421b8447217e48548b2863d105a554c05a8513196104d609987330e72220c051873b1172111c04f85a9086e48548b1883328b619344329177218a547431e80b482671ccc04980332a521ce444180a30e761c7437f8cbb1b9e0cb4301877710be04d43f181331b1d04d63338dce816b333cafe8dce814702d439980a31ef102d602887330126028c62a86ff2c86537a051c0670469027e04986ff0265024e0498067046a1cec049829b0e3a014404f80a30e8e227c42d8135016a08ac4a08c3e826b014439c809300ce028c04f8707016a08ac09a87b5069d04d633497a117ad02d604f809300a21c7403380a30e8e0ec41d58cdf0f260b82051c73b01260a6c051806700a209d402a96111859028e049873b0536027c1d8873b00ce56ec033882f1a8e019c02a83ab19d9027e39d809300ce1a4c0a1829b00a21c7404f8747112e227c417884310b6028ca368531083202d4ae7857b144502d639d80930536019c028938f18d1028e028871d01261d1c44b882f028640b420c801f242a31641dc878d16b9027e049873b00ce050c38e80510e8e225c417966f0832028c028809300ce1c1c04f40a38536559a04fd75d0b01024e04f80930dfe141c05140938e661cec3838093196632c405a8135199d02d6399873b19761ce428988828127027c04987330dfe0144051869b2a06213a049c0b501261ccc39c888300a204e40d8851d075638140ac8d2e83631ccc04983ab1a1502d604987332021027e04987330e72220c39d871d0e0e54a404f80b51b4a363c20f81e50a6220cc348805510521dfc6eb866b0b0d02d604f87330e72220c39d871d016a32cc6638cc3196216b40fa40b5813e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aca01bc025010200e49ce8046804b011c04e8025008e020401b87150e3215a474a40378e2e1c642858437006e3a3a040ce25008e1c5438c856901021c6401287150ad2142422991ff202d023600e834b2a9611b2040c0250e2e1c64285843704de389a023c02500160d92012c04700160a7438b87190102023470e80251c4645c42028e1f08ba389a046c0250102388c2318e268103009404680811d3a081c7564081804a02340fa87170e3210dc01280471ce602043ab8755080a26f48b897f11c763994319810e811b2a04023800b05390206012800b1d12385c2348e8c808f009404087170e2a011c45c8eac808f02040568047056608dc0d8800b1d1a39a415a8e82808f02f4056800b011a020402391a906c60d9c234800b004a01747468e991ca6078419981a91d6d011e056800b004a0234beb80810eaa0b340238e8d1cd23a0c0d494451d6d011e38b8715008e2fba05ec0ad00160a8a056ca81011b02341438e18811b020471380470e2a1c5c0058e17004a388c36c8e01146a1c6c0af80e70eaa0a8c70880ad2c62091416982cd138a46a4710836306ce133470d8e0f05b607841714081811a020401280bd017e194c7568eb701a239a41438e9681a31b5c16e87170e3211947508437137a123404c8e3c817f009404092b6817b0204713408d8102002c74640818016020470b802508d23a22040c025011a020436a86d91d5e194c01284611d45020604680250e2e1c64103846108d23a8c74e92cd0ca610dc4de80591d5e123471d80811cc9023601287170e32388c36c820708ba387470f8437137a4b34329848d1c1601647148e1101030b7404c40478e021c643aa8055003a1ff49b54025808a0234012800b0e2e1c0438a875511720a740408173008e123405e8e9f094612d4342865303ca02fc71240bd88ce3892023c08d004a002c38a8717053a22e402287010e321d5421b889b0ca6011a040c08d0e2e1c5445c802500160a7413f82a30e321c6c99d80bd0a2210dc108807701a2052c04040bd804a002c04687150e2e0a7445c827f05464cec38c871b01d2139c329826f1aca02f41f08211261503a602287010eaa389434284a3007102fe0058461049a3a1c15e8e62817b391c2308e0c815b384430d8e1c811f002c0848e331c5a0ad4718408d9d66011638a87190425009638b87010dfe1c543aa871b008a023c02c97bd011a0a1c32e80ad110602f4273802508de1a2c76682ad29a6011404782870dfe1c0402c97bd0cba02b438a8883017a1c6c38b80251e5502f64df89c6815b011404782870dfe1c0402c97bd0cba023438c80550e021d543178684811f01140478e27013a00e2047c08f008a119c712809d833e0fe2047c0450e2a1c6474f808f073217f42b9408f9d3e0e2c0cf8e9e811b1c5c38c8407094610fa022c0451c323a3c02c8e972f7a0772022ce19006f119c74b400b8eae1c5c3aa871b017a00dc00582f1011e023405684f12b4e4d6c04e8e1d040e21ec37297670e62011414f82c502d5011638a8719006e027404780ad001613c49ad8e1d1c4a15bc3ab8755040e1b9417880bd10f65d9c39880fb011a384cad383fd28b618cc14881990732041c7088e0d1f02383c02282c101fe055c70a409d801602b4ad383fd003600ac278935b28b618cc8ff808d05e21d5c37f87190eaa1c6c149829701d202fc3728eff0f8e5934398814f05824de4019809d1d1e001473d8e5f1caa11dc022967081d30a5c749800b015a0a5c278935b0396023a056c08d011e002c01b87170e021bfc38a865d11720c6437280ad1c3e3a8c14980e903bd02b600587170e2a023c45c86e5006e11740cb8e22811b00dc046408f806e099a005c03700160236146828b1c31002e04687170e2a1d54047829700161e5c45c8e968017023400587170e2a02b445c89bf0632220c3398be6815b097c047c0370e021d543428e27006e47fc70f87170e32117411f81b71c4502360b89562808f47fc34240378eae1c0437f8755008e02b41b58037011a0a2c32c408d808e1d5c3aa80ad0e6226f48ff808d017a12fc271953506324344101808e806f040423380470eaa47fc3ab80ad0e6226f425f91c700561c0c046964d0582376416280370e32006c38d814f07fa0dac31986531cea237c72c96711d050406023875523fe1d5c0568731137a12fc8e3802b0e060234b2682c11bb20b1401b871900361c6c0a783fd06d618cc0d08e7d1c8a395c329810102ae39ba046c0470eaa47fc3ab80ad0e6226f425f808d0505068602381718eaa47fc09ec7010d0902b638b8719086e011c036813d0c9202b423482071d3904f602391ff0eaa405c3cb40ad83423ab2047c7152e1d011e036800b0e2e1c5438c8047086e123404792b7096a3acc71e88a30add023e38b8719086e1234005871508d211847528ea30ade12d40b9824d1c71011e036826f011d002e38b87010dfe1c6438d82b3001605ac1499171050a56a4228813c80170acc0b880ad008e09c48e3978100360a0c70587150e3238942b4856f2d52002c1cc8e18850709c49ce87150e32084c01cce9f08ce3aca01bc039006e3982138c04703ca4b7409ec13d04df08fc2e18e1e847f11642308e1c83cb38f471c84611c15011e1468297017e079471a804707a9079637f87010cba1c5c38a87551d2e) (q (ReplayFast.packedGroup 6 0x136020808f0486014401c804d04ba2e2c02a80bd0e3e1c945c240bd87561d040b38008815b336c12e8bd902ce0edc52e404d811e00e412e804d00721a44303808f008a010402a81f8809b00e401080510e82011425e8749113e216c056822a808301040478051092600e2020c0390082023c028825d0412274a020c0390d2202f40478051017e030c033804d2b0610b4bf385a51f4e04c40aa81b30081030e01c8741018640b43489583086a10b4bf385710621030e3a081ef017e00e4bf380bd011e01342168435019e0c44068972928b2515c11b80c32c6d034634886072d7a0aa425984ed00664c2401740cf901600e205fcf0d007102f61e28038816b4fcc3e28c1d2bae36ea056c5010bd50276815801e811f23d401c40818b320092026d02d0071011601c8f0d007204dc1f3403980a2020401c804d008a002c18181ab2c86293c3928075016a309433989ce8103013418181ab041602040268075008a59641d8821b18720aec6074081809a19cc04780812556225c43088950fe622743bf88250e3e00e402281ab0606168421080cf16da188c30086f900160ec424c81470b0e13f434a87d30942293c1f7810f06b9023e005804d00ea00e402283030ce606ac0199643004a0ec40958a4f2b96556c290815b0842033c0f8881117ad020601c8a3a808b01341818039008a00cc02896730e8201340d5804506060204a5a803903de00cc1f1808f115216ac0d6902f207e47fc88085531abd023e005964b076e590c5074081809a00e411a8303008a00cc040867300ea273c1b78d4081031c7c3928cac808b013418181ab041601440058039009a009418181ab2c8619ccadc8743112a20e402296170256293c7d19568808b002c18195b9035619ccb2180750e86225c4309603084254740228d32809b024c01cc07100722ecc026403980961304026808f00e202041d5811f247622548d78039013a1404696409d8e3e485c2d98d10811f084419b408180ce01c4b0f404d801601c40258c030e4a013463d947d112e20bc1a686950102085cb218679049607a45818c4f12420092040c07118f607dc033807118fe52fc0fb80712b6a300a026c04b00e22e4c191804b00ce01c463f869b0a7231e49258897112a227c41791af10b60134115837f004a1354428404d80161a6c125802500e20d1433c8c3f2bba313a01cc00b063a1a6c1bf9503004b0094026817e804b00e49288024806f012c1834025810200940b98039015a4c7404e804b006e32fc6db815b011e13f41838ddc811f0094056809d091a00e4025839b060e045201bc153015a1754012809d091a012c01c84fb011e00dc2d9839b060e14448964037807202b404e848d1b7200dc02b851112760e6c184866b225d023e04e84fb02a6009401c804b0842023c49d8307061211e46de408f813a00e40a980ad0baa02042d984db011e24ec660408f810200940b98039263a5682012c02504122afc04e80ad158a123401c893b1592136c563874f011e1ccc0a9409d813a02b61088024814f0bcc3a7409d813a00e44ff8025041215aa04ec039004a425c01c802510ce02046578cf71b222aac6c58f510389026628e850d29e5023e01c8057158a2afc5658aab09fe23543f38ac90d46029a040c8cd007101361d881ba808f014410d4045a8c60fc201cc051008a4f0401c93aa808b014401c8c288083181c34884b3026e515c22783828073014401c81b9008205740388039026a0092020c05112ae0eac4d040399e1a014408240379b72015c6de402580a200941d592ce804b2c8c1dc8c14802f014463f400b802e002c3aa86eb006e009438a87190072062c2b74039802e009438b87010dfe1c540204037802e009438b87010dfe1c5401b803900833acc45c8659051e3a5201cc01700165f0201bc037002e0094005875500721bac02080172ac6002c3aa86eb004a1c5c38a88b91d5a3a9c22b932b1d41010607a8984807347fc3aa8017027900de01b80eb006e009401c80f51ca23ac47738eb3002e3ad47529563008100de01b819b004900de01b80398072011400b800b0eaa1bb437f876d0eae1c0438287031d6a3a2c2ff8eb11d563a9436b84f923fe2ea2022c0170886558c01c8eb51ca23ac475980418aa618d41844039804a1c5438c81fc802f005c01c802500da002c3ab87170e021c5438c87550e3603c40cd8295240a01e41539255009a0b4c02082fd14a2023c94582f70d02079c4e084c70ffe201ca5985a91172094474d40418eaa002c16987570e2e1c5446f8e3f1c823914001861b057a2fa200bc039004a002c3ab87190eaa1c6c02a819b052a005c020920524aa0b4c71e8e8d1cd2237c15e804680831c6402a802500da1c5c38d801d07a636c456c8c7f19a204840bd87bd2941005e35180392cf20ef40128295033603c4902807924aa005c018804d051e020499d92eb00e202b433a866d008a01047338e61013a118c7324041801602647428e4b1c8239ac20d804081330b6c05e8e6f1c5e107c04c40bd84525f1c3eb87cf13c102b60058e3d1d1a39a473a81111ca50206012800b0dfe1c141ab801d114a0de2023ca6117ba04845cd40458e2e1c6433a86730cda36b43578daa8073009438b8719006e3a4c74b846308ba3a3cbdf8e90806f011474a40258102009401b8ea508c2) (ReplayFast.packedGroup 6 0x544200ec03f06ae0132004c03f0e4a005c3a3801d06ae023c1218167075600a43a080430012225c417801f008e0ec41db80510b022ef402287932a71007e1db83b9205a106400f80250d2204ac022867515dd010e01f87250e8e005c1db8357003a0154022804d008655ac5f983990cea020a021c895235e225c417808f04c6094c0218025003e106481640478732020a021d7e70cfd00fe00e838d025a0df2014c01d06aa00a424780510cea0192014c01d06aa1a4401f8029002e4aac44b83b9076e20bc098802115c65774012403f80aa01449f9401d802e003c5d94017802e0074017c051001e579200ecf0d07ce005e0288055003a005c78693f2805301445c5401d803a0d5400b401d802e014400e827504560d4c01280290b56028c405802e8053014413a822b0e3e1e0a00bc05500a2003c00b802904563d9462e4039801e024a014c051001e00a200ec051001e007424780298422326200ec055003a082402881cf00920e04026401d80a20154115800f026e005c91d889f10b643a4ae7401396c2048c6d1400f801e010c30b804700ee00e401f8043008e003c03b8695069622743bf8897104a218400e80510052004c21094c725e218041c78587068e58ca023c0390052090c00e83dd069500fe18a82cb026900a601f80430052019c34a83bf00e2185c09a403f801e1614028800f0d51004e00980398c2e00e2014c00f02b1004e0148013001e00fc00e934119fa0d2ca618896807f004c01480510696225c3a083ab298612f2014c029001e33cc1d582a480530d2c44e877f003a004c02890fd008600a48798211015221cc93f82dd0d4613fc1f680470382225c41282b30d2a4f1423893cb007e125a023c0512c0a004c028805521fa05f4b31402980a23ca2009c0510026003c099401380860d2c44b801d001e014400982432faa08841d5951a80270c7434d807705a60e041048211055d003e007804304b601d4120801d0696225c02382432faa1064426811910c21a8430f8601002602940a19278802701d400e834b112e011cbea84230832213408c83ab07723c8c47c8012801f013c0238b1b00861a8403a8067017a0efc007831d20620444869831f01d212dc04683f2801f019c02186a1077e01d430b802900860c5498d82ad0d42324c7dc8067077e080406c800f00ea011c19f925b165205f43a8408d8dda08043ff404780a2011c777804f81d2010a023c07500861a8430b8315010a04d4028804300ea0074033874110f20ef41d2810f034600948c080f280870df4038808d00a20e040248043008e082456e4043811a0df4038834b009e0e9434783230702014444f885b112a46bc00e816902e2058c1bf80250b32120c19583bd02be1a8ca9e85eb0b5613d48e180c1008505a60bd83ab06fa01c40b4801d06262eaa0bdc08d0d1e0dd20b8c5a70229013e1be8071009e01441be806702e22e6a046c169011a0144bb2416b8b160092046c08d06fa01c41d2817b02d60eac280811e82f70df4033816900e205f40b8c3ab177505ae1be8071069622743bf801d0db61a8c0b486df05ba02345da837d00e20e040b4834b113a205400e835707da1cf413f860d000a198413984430fb21fac18080e308d902361be8071070201440338169069622743bf801d06ae0fb45cd817d172a1cf413f80050c1a05ac36d86df0d461a9c330827308861f643f5830101c602320b5c051074a14043e2416986fa013c03841658bb600920b1c16504c22ba20afc483144e1a2411b81e282ab047441b89f882231a6405640ef9a5e0eac0288c7c817b1a842cf80ac813f444c886857720e501a68168be6801746842f9800a80b307a41db89e2801749440054033819a0a74204811080171ccca7687330ee2002c02883d713a5002e00591a0802b3c042bb8f5c8017002c00a8295142d00562fe8015253a1b2c0774015801600cc399856102aa17e405e88bf04ba10dc02c92fb0b3e1a84462400b80160c5c8d0800b0bf2005406585cd00d100562b0856702be005401382a7089a027c21c88bf0be214543729530813f1a84786809e82bf099406c85cf00d354c43998771015a1a84a1081692a62139c2788069052e285a034c5611081002e05991a1001617b4a9885f70b42167c3c3859d02c610dc45f93952539002e8d085670ac2495403480330e660874466800a80d3468408385610ace49540b1843700d2057c45f86cb2539058e0198733119a069c005c00b0539057e92a8437117e03be3998051119a054a034c5f101de058c28a400b801601a20aec00b0bdd036e00580da82af002c75e4155801608ca0a9c00b0675053e005941c828f002ca06413d8016590a098c00b049504ae0059502822b002c97641118016137a087c00b2881042600584ac820f002c8f241058016347a080c00b067903ae005849881d3002c0c140e7801649f2068c00b2769033e00582388187002c9d340bf80161b9a05ec00b059102b6005875a813b0b9458f812115e9020e0268083033a44d2041d1350082020c026809d042e08d204ec741008215a2041c0390c0e02b40208045017a125420c809d004a020c2fa94072426576428893650b2a12e2041c00b01064d6205ec62913860b0c3048605266902b63488038809b010402a808f0486011402880390e82013433a80ad0979))) (q (ReplayFast.packedGroup 6 0x432019c033032a062cb498f0d031604dc060c051026101be00f80c0806f16cc1e1849e806700cc02b8061006e0d5c0ca84f500a21f048e581a900de06840768aa1039d03b603080ed185a31fc1158c5d07865644223815b03471fdc45740edab9e0184076956702b60cb40308357143a5c7a0d0c3091bfe37a463c8ad31ae216cc196815b156501be333830900c201bc0cd8d7c80df565c2d9806106ae284494092748067065428885a30742029c0ca85110b464ab4b49803706ae06848e881ad006601bc0d181b122fa3cd44c781aa836300dc0d081952d26381c39585110b4621dc95684f50a7615948be81ab02d614842dc8f6b2c462b3a037d1a10c4e09aa019c1a1032a5a4c0d6803706ae144495680630786381c39991a1039a189c29d91cb00de00cc30783b5042906b66bc86671ae506ae18486671b99068e1f485dd0a2d00de0d0819503462334b4980371999068e46681a327ce472c0d4c39b2b6d068e02b9487006f199c0d088cd19a601443e08c05150600dca1641a183421b440ca866b0ce2144421788cd19950686368819500c60d5c3358671255a1444217805118f2068429d85430aca472c569816f077208540d18dff0e660734307806f0065068e0288c7906120cb46f4875d0b6655648be898107860e6c6b841a18ce219ac0288c7913fe56520cdc05109210666007810f0a91020e10883b9010506560cc8f2d03323c9c028859d032a123cbb083ca832b06647938ea900a23df4bbc8737030206542b0800b243e47440cd8309034606841d881ce83430c248e881a102b6334c3388ccb2f420ecc5d141a39546329c0ad81a1a0ba1184778419b83323c9c028866b2c6506660ac866b032f0144029418b82b2199c004410da39604347a28461273a4472086c10d0bfa44d2086d12f0cee3d2422f9135224258e42f9932b1e9204348ff91210bfa060e22f912e821b44e489485f901e63aa429d854300fe05ac802857702ea41fc086904c81e715bc460923c809f07b48c7404d81e601342d6804e82ff15d40df417d8aea06f2012c58d004905ee2c7802482db16440124167890600920a2c489004904ee2e580248257166c012410f8b2e009207ec5950049039eb72816c80ef0e6403b40bd8c26093a05ac00b046102ce01e80fc811b10b41b9404980a20122029c05302cd0226296801c80ef24ec27b406780ce014c25e40678072039c0048077004a019c046812f0276084411585b109fe1a54338848b10b2178a033c077004a1b440738009007202f411585b101661f2c033407780ee02342cc810680ef02d42468077025e04ec08786a32f6e1a5415693c5090e022203bc08d01ce002401c81590d4a01da087c0e700ee0022073c03900a604bc09d84bd034e0564108822b0a56023a059c22b016616cc04740b3897a08ac07381450165039e25e822b0a021d74004978902b2039c012808f103e17a41d1807481cf183429181f281b315c427240b39bfa056203bc67109fa00e44fd8881104a10841ca824301b2039c03b831504d202ca073c3c100e9036633884fd20361bcc43f40cf80a2043a037c0cf045901862e2805100a704ec017c01d026900a6028813a803b1a6c00e821129260c744009713250e53f4284850f05ee081406c401d803e3c3434d802900fe15cc00e81c101d204ac21b80e7063a43c4025804907da0acc8188fd1052a0a1c7b090c300de175a00ec04b005201fc024801f0ae60c74786869b0222052c056801d202a10dc25d8053080a12c481882951155007602580090846019c1dc801c803f0cbcac3801e80530e64770401f803e00a417a88012e264d7c35895f907d500a634d935f07bd007e7c2949309b2007c1cc8a3d00c1007e0f68f8516be0094017817b003e4c04014401f875e007a014c17d075e00a20bec5b123c100be0258075077200ba08bc117264903be1e1879e80130024077417b80123bd20b4c0092d35042e004810a82cf00247024091801202420b1c0090385057e004852682b30024441414380121aea09dc0090f4104d600488488267002437a413180121b8a097c009109d04b60048246825700242d4411180122942087c0092a5d03ce004958c8183002492640b5801225ba058c0091bad028e0048d14812700246e3408f8012318a046c009188902160048d8e810700245be4077801230ca03ac009183d01c60048c0880cf002462a406580122fd202ac0091a79013e0048dda809b00246fc4047801233fa022c0091771010e0048d3880830024685403f801226d201cc009191500be0048b2c805300245c0401f80122c5a00ec00916b1005e4b28024801f148c0124009801e3c34004837c801f00e4004c00f0012005c150400980ce002400f801d069622743bf8017026e4a4402880b4803f084400ec01707cd00260208008802f00240208017025a014400782092bc9005e03380510d2a0efc09d400980123c3401c8009062a00a400b86a1010a089200bc017003e00bc01f834b113e216c007811f19f625046964017803e003c02a801d007e005c02882e1192e34145498d31244e344201fc3ab002d00be00e8051009a0e0402480b08053003c00e801f00a2052c47d801d0e8204bc026401f842200ba00ec0091e1a014400795e5002e0ec41d5800f041233a2004c01d0012005c02883350412) (q (ReplayFast.packedGroup 6 0x5b143ac8686808f00244ff8565004e3c9c51e893b0736491c0a68a08808b002449d839b248e009c4ff85651e4e0c5420193cc806747fc2268015005605f2013c0090736009a016c8b708d2118c22e8f5a802b00b40198015008a119c07d8f06808b459c2bb9086802b11a42318014806700cc23484631ec500ce7bd846722d900b6041890908ca0442013c009004e1694019923d0e12153450b89ff1e4e48140168257008d009e00485a5142e491c79380272b3202fc13b95f913cd009e0048a0513fe5e042d28033247a1c242a6888b05e6285c7938511255a129c8be8045038e009c04f40478a0647fc0e38195035100ce00485a5014e00241cd8032808700bc79f403380123c9c4ff9247140a159410683052b6e0e84b1c8033005f04ec017912080673d2479f8033027501066308c31191200dc603403f940a002201cd6392f0243fc23291028047008c5618ad0804716e4011402f88d2446a014c50111b5009e1fb845b0305008e2d88ac0803f0ec4551401d8ea60026014803f00a2007407a800900a2007c1d58038803f0024011804d004e042c00f8051075608ac0388137134d002601180270216007c0048051008601d408f80a300aa14043f38f6b2b5e1a8c23893c5076e1a54032402d801e043c0e3820d02ca00b40b6402380a2008c09a402d80821daa011c03f001e007c004805100ce014c09783ab2b1600b408f80551362011c0b484190bc6215434a8023104a21d2011c00f021e008a016c03f021e1a84a4080a501b20c54268402780a2031c03380e100a204e4104812e80470114bcd8184803f0144017401d8046168c0d84009803a0564228801f0d221a4c3478009031603d40118511025a460c2238143010a02c42108478803f00fc00f85a300a206c200fc01d08a2007c013821702b20144016866b00a500b600f801d08a2009c0288209025a14440ac9183088e058c1dc808e804f008c0ac80b70ae21444096917f0286111c042809301621a94335806a803f00fc9d4801f0181007601f8613003a009c0168563017a008c065808d01221a1405580af1d9902ae0c58023007e139c35984f3025a0114026919a8123009c01f802d003a184c2b180bd019602340c58525082e006c0ac868f0d2a0e8409680ab1fb6460c10480908197008c01f8bf126d2114cbc0818b008a032c026868f025a466a016c0f5007e1eec01180270a4a4fb41cc801d005600b412b817d01aa02be00f864e805b043c0d74027803600ac013802d00a200fc05b81390ae21eec011873f2fde036a00ec02700a21204011801d02721cfc0ae401d807e1494203810701a61204011814504ae0134057801d26da04b41b840af880e00fc29281270732041c2408023028a095c02684410036056405780ce820f2bc405b40d381a61204028803f0a221a3c9d4813081a7120400e80f50a21033e88f8fc70123111c048407f888e2662022c00f019d01060699240807f014409a803f02be014401181070b4e04ba01fc33f025e00fc011833f01d204d201fc1970052011410883ab023e015401f878d034e06ec0ac86a50fce028a01fc029007e082403f403f80120eac020803f008e10940cb80290422015408f9519105e21540b48986807f01141d5803f044a00a20ddc11f09fe011a0dcc51d0e521dda0dbd233242906ce90a8813035906c60838134835f37640b641ad888e19ac2354023804600a20d5c081020d06a629e81c700b6033a0d0c45f15623fea0cac09f08ca0fda0c1d11f20ea15dc88c413b8276118422e8f428277060c7a440fd81fa04ec012415f80a2019a0a0d0ff08b6440209bc22b0a0212f2099d65305de3cec232845f21fe17648804111a116466c2bb9190821b3b5c8128461203103ee7b985771ef5036610480d881ab1444096805b80b64492055c0af041a02aa065c0d5018a032c27440f5842e02da076d5f3004902de10880b700a204ba070c3ab007d01161db83ab0089037e07080df1fe903365548780816f0844793893b07360144024806f8296016680280591ff258e47fd846108ba3b3c8e58ffe80b3118c22c8fff2f023fea024c06f0422014410b8111073602dc024808900b102de108805100de085c08888cd0236002c4dc80b7001b0f1c00640b7842201440378217022224ec497879d0cd6002c4dc88e90e4e233408d839b04321d8c458877f0dba0bfc222826d2c6d027605b877c801b027400640c780a204d2041cf8308563c2a037c2111e4e014433c813080c73f0c87182bd2125016e896857720f100ce02d80330e6a5de4b48805b09ba00ca02dc03300b601bc07a8019003610c421a976700124e740288671097a031c031827f010603b2031c06304aa0332063c59d00c61afc2b183cf0e12031c32b40f580a204340198605085a018c07a873d050103d60868033034e10b40378063026603ec07a81370fde03b41088130826f094c4fb40ed80de07bc076413380b6043421781af0a2a139c4f4410d801219c402d806f00a212f4041813280df01bc02d930a80df00cc27384e100b60e849e2405b80b601440378130819f043c0b5405b821a016c40c80ce80b720640a08431041208442b8805a821b018c019810d04fa09e409b8407202d01960af8064826f04dc21d83110a1636640fd8570821b4e742d280330cb61b8405640ed8bfa) (ReplayFast.packedGroup 6 0x402408e811b15fa056c828809d01ca05bcaf985b901f9009e01885f300120124000839f03d200c42d0838922a24c7410781ff20a2012c8a391ff229a009c388816b0aee420c089817e804f002402591470002454c3a581c1020a030c2789155009a3d4c0ba8467201245040138ec6809b00048a9829724aa4ce48758fcb01664262025d15308b211848a0932b1ea501260048013006b00041c493468063004c004800107121d741f1914e803f004c1f1401b80260e3a000d12b000206747a1912f005e119c887803f2c7100068958013000201440188fff003e006ca9580f308a612ac88d401b806a443c00f8001225e1164233911b1e864954be591ed0036019c1e880cc806b007c0188fff26563d0c01a800926563d0c0e08001142e00bc4d7840500923f0c7ee81d30392012a024c009002603749c680730f120acc3c88097091a10dc9b8805705da0a8a00fc013007e012488d8051000207a40268447003d01360098051000202ea018c009006201345028048809b002402893df140a11440184049801247fc2b0800126d24a742e3912c8063446c902813a800300047a1803123fe00ba018c05100620004341912b0a8201242f9841d0097016c0bd40498026014401880010d0644ac2a081730ad6087cb29853d0352071c027816c806305cc98e8005aa260022000c00901e205cc0008079060a006c887912b0ac2001488d80f308a1001622c912e800305cc92a817301e200040188078800300240098fc32122411c02f81732eaa07ac88181ed225a594c07896e5218241e40ec821f038202d4024800505120a34897909321c64f4403187dd01660b6c00080950f1e44c486c86d105f20afc329868122f1012689580132122411c0b9975503d6440cb2980f12dca430483c81032656443c0249339212501261ad834307fa0ffc226911a808b01442fd403385ce0ba2014d35b23fe113400d840f23da00cc0b540218712002200cc235002700241cd8009008a006407a8021002602a41dc808480270024014805500a2004c20582d68053002402480130816185c0328029004201dc2958083076e106403440498012004c2058055009a2caa009c04d00aa00840098b630026019402680550042147402485b30bca2154417921521c2108c5ba4049809603d40148021009237ac6628df10a665f0c416401381ea01d402a802107da004c044867100a61122009c0770012019401483090d4a19ac00980710106014c4bd806b00fe3632009c00900ca03d402a80210032107c21180891b863634009808d113201fa044c00900ca03d401480891bd202343328a2c81130194295807680cb002407a807500ca023c049809f0122106420f84231bde367c044818f00fd027e049866b01ea01d46e480531ba1024690a80911065024e07a802900ea37cc6ff867100a5024640a886512e606b42808dee811f013403a80550fda0082032c04d00ea015401087ed001200a403296390832102c4ff819301ea01d404180491be637243358447203d020e01085011442020a032c0090816013407a807500aa0084032841f07722dc40418b7e811b0154a878020811301d40108beb00cb01d402a802100ca0962042c04d003200a403a805516ae2d6c5aa852b1699020e02a80510a020b5c0148055004206cc576407f810251fa03bc05501ea3dd40104049809201d402a802100320fb405481232f9901d650b800880e31c9c394830880ab0024108820900a9019e0048edb2479015600c856b13fd012e923800880430024028801900964a5c115893b009a0084624830918c219ac0298c5d0816564c1048afc80430024028804b252e08ac010804d056e24ec00c806700aa310c61b81b318810136026800880ab0024028804b252e08ac033893b003201546298c810e5a111c91485b329fe322202ac00900964a5c028822b09f6019c03894ff001224ec028804b252e08ac00c805518ad01c6004805100964a5c1158067127600642d988d50bc606dc6284067883240b401080510032011e11093d28043012c1048020805324ec0044021801224ec004805107ce019c0388075008e0084a3f822b010201dc6328029061101de2808051031e17a458281a51835011e03a8071008e014462e8c7918fe14ac07a822a80eb0f9c023805100ea022463d4075801201c41f3805100ae00846308c81191251fc115872d0b660204542807e80e30f9c023805100c20bec004800b00a208ac1f381ab00ce011c2808071160a0c2460d81a50bd101c6004800b00a208ac0d5818f1e1a3172033c00907ce011c028801915f6312462780570042314ca3f822b01021404be985e880cb00243a787072fd901560288c651912321428081b2808f0024023804b009b233403b404b8012011600c804513fd011e0048051008e07a41ce92970456012c026805300a2006479440538a02108ca1388550bd501360048051008e07a41ce9297045600646298423001200640288c5318c2285c502923d1912320438e87f88097002402886670ce228146404047801200644ff8173008b02dc2b540278f1a5c2a00cc00913fe006429f8913004d010e09d96390085009e013804b15b9006600480450e9e1c1c384839b1276009c4ff85651e4e481c229804725aa0c8c9568503001228f49038a170d9e4df490280190a9a)))) (q (q (ReplayFast.packedGroup 6 0x53c0958afc805701442d99409245213d41d98447044e2e52011c0512c32000401f802500e2003402883b1045631e462e84470b665644905971a802f04ac0a7400180020062005c3b10109000601f801d001a015405e845301461694012875d009600ac00b800100164cac061810a801700943ae801d00aa00ac00680a30b4a005c000803f017a114c021804b0a0614ec01184c30186002a011c453005e00e200bc00d009602f400e801701e203e403b90c10e12008a021c01d00aa012c0288ec7240a030c021402b803a0154012875d007e003402880bd0096114c01580451d8e481428140458002007402a80bd08a6028c3ae8017034200e407080452656043488b40459302214c3af8f4a80730074229805500ee4c8438483252f161064182813b020d00ae00e8055001a028c2d280fd01ca1a641798076804b01d401283b1005600fc006801d00a231fc60586030cce1cbc01c81e900aa315c63284231e4a111c62392290b5601140b3807701021c240b5403980a231940b9844702b6410c05e8452805701d4012803f03350096055803f003a0144012802b00ea0174048805f013a0cb430180550032108cafd402d8a3a01443018423027e485404a9553105900ae044808500c601fc02a806100321e9403c4025804a01d4031402582e600fc006801d02b60094030856b01b2410c223808d0002192c288402580a2056c02e805b0122017c19683b90c0602bc04d812b0132006400784470206410a006c0f3001a007405a8009004a08bc2298abd00723cea012c01d016a014c0288025005600340168025003a02d40049101110a03da016c92f088e47d2015c051003a014c05a802500dd0036028801d00a6009405a814b001201644dc800d0235009600e806d005617f4012402b80da00742fe800103fe17cc07985a100ee00b438491ff08a2040c015817f002901b600e932b003a02d4079822f0bfa083c000810d00d903ce00e8053016a03ca086c45708c64482036c06d003a02d4083845d2229042e87f84572201010e0a08f3a804b007402980b501e6010a011c0250186008c883408d811a14040584107a2160c1479f410584561404640404b910a012a081d1ff26d205aa018c03125120242022c5ad0b720112020c05101a5004e00980408017004c09940098016002207fc0130479015e02b800881fb004c14c40fb80260aaa07bc01306d103d6009931481e3004cb7240ed8026075a073c013071500ee009803a81cb004c13d40e389ba0022070c013057d037e009822281b7004c0ea40d9a53a002206bc0131ddd0356009963281a7004c4e940cf80263582066c0132a55032e4668008818f203c00440c580262872061c013025103060098a3a817f5de400440bd8026594a05dd1a1001102de9968008816b159c00440b38e6a0022058c0131ad502be0098b3e8157004c16f40a98026308a053c0131ae502960098d688147004c10f409f80262a7a04ec013154d025e0098c2e812b004c6184093802630b2048c0131869023e0098d70811b004c6bc40898026329a042c01314fd020e0098bf880ff004c6524079802632a203bd23d001101ce0098bc680d7004c52c406980262f22033c013179501960098ca280c7004c656405f802635da02ec0131af9016e0098d6e80ab159400440538ac20022027c013191900f60098c0c806b004c2194007a04a00d40048013007a40640038001073e3b5c233804e807b110c01a810c800f001c01ac00900020a3c7f782951fd208a401a8ff505b240941cf92550006037c15e920d204e00f4be487a90c66516c80c403d807a0af43eb87d90f9e1fac1248671251d001e0048013001600d47fa800107123b5c02e80e3204a043423390132c7210149b0935b0c66569c81185dd204e402436a8006806b0024009800100a63df414b8ed7204a00d4086846723fe404c202935b086e3c1406b80c50d32197a029c0090026000414b8ed7204a0e7c233810d009f404cb29935a806b04340048ed700024094233901305aa58e2013c39f0011005e00986208023004c004802700a2004400c9609002e2fe416f85b30fce14742f186a310aa215c417883d0a625c6c2ac844306b221b431d8c2f2406108c616401780120144b048027002200641e18bff0b661f9c28e85e30d46215442b882f107a14c4b8d8443088e108c6029203180500460048053006a005c028802700024024828804f0026017c07f85e1000205cc0ba914f1ea64cac14a828f043e5d548a09099217607040f681e7045200448a890830f8616c426440538002061c98e4049831a5b7201ac3bd00a2009c3cf80130b25005e0048013006a00240008389083a0144018800100a605cc0a5802702320154095914f009241448a9879f0382420c0ed810309921f0c3d781610e56231c2d58017004a0c3c55b870d228218b484c861b18b901562f3801880a700240288001009f0e7c0f4404d802603dc073404b80264ee2013c051004e08aa018c013252a592a013c013001200c40008389004e4a345fc40318012004c000802707860e24b254027804e00c2024c00907120e7c07296dd01d900c60048001073e00641c4814b0062453c81093450092418a018c009002600041cf83890eba00c41f48368809307a408e9331023500c60048001073e052c0f480190712) (q (ReplayFast.packedGroup 5 0x1edc0bb403982420062016c005005202ec004856a80573efc0f4402980a203fc2d2814701a5003e3ba85ea8003003c00086a50d46032c028807912ea53ea000c051001e000435280950d1e0d5c319875d0d46031c37486eb005a00944b1875f003e06d2007c6a30d4a014406989752c8900061d880390c7e18dc0158603065a0d5c3938633001e1d7c1ad8001111a20ec2af80aa8003000400c851d0155000628d80ab0a42043c081905f231600a40008198801f0ec401c8637005600fc3fa88ad0e4e0cb4301800f003202ac301832d0e4e14740dc8190801f48dc1af80ab245e49d42a885b92f9e003c08784190a8e0154029809e807f0ec401c86370056180c196833f0d4a1c9c430888d2a3a035405584230a42006408780ea80730ec4015832d0072006405584230c0657ea01cc02b0cce180c19686a50e4e18cc3ae80ab088e19144358871111a08ec28d852106ba043c3af80fb0206031c8c5402d89c6110422a84110d0900ae1db86a50d460ec401580a712ea01ca015c0571e1a019a000c049000100a60c08000804f0a5c000402585160002011c2910001008614a8000802b000401180b7033e02cc00a80a3017e17e40108115086d008600080b3016e067c00a80a301ea03342fc85f3005222fc1479366802b009409e8014803b0074010846308ca3d62010cf5308ce454a00ed1411e9a11a48a24015800202dc0cf80250be617f42fc8027002a083c0ff801c802b021c04582a700290076000860d00420144059953f003a195c11b815707c9009e01280b3017e008c02080e9086d00960b880010042036c00080b7033e15ac07180e70c1a02f4078802100a2008c05981530cae512414788bf0a765d7c080400d83d2572c0064023834e010200ec0b30c1a126a006c3b700d500160138001800a000400e81890019005600a817a801b4c74000c001001a0974020400d80020034315870700ed003600080510d3e034a000c051007e00940008023001a02ac18480cf24020ec41d9866b084610044a7807a801b00340128023000200fc03880510056049401585b3005a14ac22392292e36108c41f8ccd11665642016c02d1bf6332c28080ee805b0144211940907620412015c02d005602340478423281100ae2d9852b088e00ac053402d8162029401680648047000401f802500e2003401180ab0072010c05880a500ca180c21195fc80871d742d980430846023c223971b107e22cc0629274808716cca04922909ea0edc223822700d100e6028822b012e024c2d984470057108c9144023800200fc0128071001a01440118423076208ac015840107862084017c529076a) (ReplayFast.packedGroup 4 0x417a000c029005a00740038015002205cc001801311d2000409e8dba802700a439580150ec622b4457882f0f72004c628830902b61fdc90a845b02f1004e395817306ae4c74335801301560ecc1da8b8d15fa03a443f84fd1871004e0ad8044802332246408c610002111c0ad81a328cd001e00e835702e600b4115801500960384072801300521404008915522a6001c048401d805a00740658173180e302c014822b0a020394008401d808600a40018173027a032c08d400f819600c2003c6d50da6003a001c029007e00b402880cb00823c3400f80310006001c0118021086e0072010c1730042109a00ec5110039008e003817102e6028a003c04100a204f406b40038052032c028803f005a00c400f80410d2a0acc0b98027061a00940118003027a052c7f38ed1201a3fb451887cd0faa555c234900f000e034405b8150800701040118025004e032c028803f0d2a05cc01d82c1045600b4018801f002a037c01a80a301c2076400181d10159000e7f38ed1201a3fb407680032016403c114812b01ba16bc31b80328077008c020830d005a1a540648173014651bc16880a1002a013401d8ae5022e02e2023c029008d011631980010cd6111c835945b20bd00fe1d8803f01960eac0274043819653ea01fc02907620064055815b2e8a))) (q (ReplayFast.packedGroup 3 0x403080c100060024000400381a600040848029000a07a4065800100c200640018c0b18ca05545854003800659dc01480cb2c1200042ad801900ae011c4ba86a300c2485441691af00621d8a004c0030456032cb04800908020f0cb0985b1005d0026001800503d208ac065803706da0ecc35189751705000e0698001001208ac001806112ea024435187e70155002601480cb010600140f4801900120244000855b015602a4af0882d0fe6353c01e400780ae0002001c4f5044e0006002807d00a200a4000803900050006000802d001d00060b9801d06ae4c7400a802d002200046428c650cd6056c22390572d5a) (q (ReplayFast.packedGroup 2 0x5400d80290032001c33380030846228400380090846180c3978001000a0034001832d077252ac28f80170055001e0058003000e00142c1400b805200640018009076202ac397851d02b6111cba281488013032c003800b001201fa005c0290032000c00780cb000a002a007c4230cce2282004c3b10007) (ReplayFast.packedGroup 0 0xa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36393 : (runProg 6 (evenMask 217) (s36393,get4 s36393 0) p36393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h80 h84 h93 h100 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R (R Z7133 u28 28) u44 44),(R u1 Z5 1)⟩,⟨(R u80 Z790 80),Z4640,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u1 Z1666 1),Z5320,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z5860,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R Z7361 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4803,Z958,Z958⟩,⟨(R u117 Z1903 117),Z5409,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2761 117),(R Z6478 u44 44),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4086 u107 107),(R Z7734 u28 28),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z4945,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2047 36),(R Z5541 u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2951 121),Z6771,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z575,Z4350,Z7824,Z575⟩,⟨(R u84 Z1425 84),Z5056,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5651,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,(R (R Z6879 u44 44) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,(R Z7163 u44 44),(R u65 Z27 65)⟩,⟨(R u80 Z808 80),Z4684,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1724 36),(R Z5339 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6006,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3864,(R (R Z7562 u44 44) u116 116),Z290⟩,⟨(R (R u84 Z1021 84) u116 116),Z4832,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5434 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R Z6622 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z456,Z4204,(R (R Z7752 u28 28) u116 116),Z456⟩,⟨(R u84 Z1225 84),(R (R Z4970 u93 93) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R Z5566 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z596,(R Z4392 u93 93),(R Z7852 u116 116),Z596⟩,⟨Z1443,(R Z5213 u107 107),Z1443,Z1443⟩,⟨(R u126 Z2390 126),Z5750,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R Z6899 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7249 u28 28),(R u1 Z43 1)⟩,⟨Z859,Z4735,Z859,Z859⟩,⟨(R Z1764 u100 100),Z5368,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2634,Z6126,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z320 71),Z3986,Z7607,(R u71 Z320 71)⟩,⟨Z1105,(R Z4869 u107 107),Z1105,Z1105⟩,⟨Z1972,Z5483,Z1972,Z1972⟩,⟨(R u117 Z2862 117),(R Z6721 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z484,(R Z4260 u93 93),Z7771,Z484⟩,⟨(R u30 Z1305 30),Z5002,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2175,(R Z5599 u107 107),Z2175,Z2175⟩,⟨Z3071,(R Z6842 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z652,Z4450,Z652,Z652⟩,⟨Z1557,(R Z5238 u107 107),Z1557,Z1557⟩,⟨Z2425,(R Z5795 u107 107),Z2425,Z2425⟩,⟨Z3443,(R Z6995 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R Z7279 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z4783,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1828 36),(R Z5387 u107 107),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2665,Z6370,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z4032,(R Z7690 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z4924,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z5511 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2907,Z6751,Z2907,Z2907⟩⟩,⟨⟨Z519,Z4292,Z7800,Z519⟩,⟨Z1370,(R Z5023 u107 107),Z1370,Z1370⟩,⟨Z2280,(R Z5622 u107 107),Z2280,Z2280⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6859 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4590 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u93 93),(R Z5282 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z7140,(R u1 Z13 1)⟩,⟨(R u80 Z796 80),Z4652,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u65 Z1694 65),Z5325,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z5868,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3831,(R Z7375 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),(R Z4815 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1914 117),Z5416,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6514,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4095,(R (R Z7739 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),Z4950,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2064,(R Z5548 u93 93),Z2064,Z2064⟩,⟨(R u121 Z2956 121),(R Z6775 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z579 80),Z4364,(R Z7829 u44 44),(R u80 Z579 80)⟩,⟨(R u84 Z1429 84),Z5197,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,Z5715,Z2336,Z2336⟩,⟨Z3352,Z6887,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R (R Z7168 u44 44) u116 116),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4700,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5344,Z1743,Z1743⟩,⟨(R Z2607 u116 116),Z6026,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z295,Z3880,(R Z7589 u28 28),Z295⟩,⟨(R Z1046 u53 53),Z4849,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1954,Z5440,Z1954,Z1954⟩,⟨(R Z2848 u53 53),Z6650,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z465,Z4224,(R (R Z7757 u28 28) u116 116),Z465⟩,⟨Z1232,(R Z4974 u93 93),Z1232,Z1232⟩,⟨(R u121 Z2126 121),(R Z5571 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z6816 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,(R Z4403 u93 93),Z620,Z620⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5222 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2396,Z5773,Z2396,Z2396⟩,⟨Z3415,(R Z6922 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R (R Z7253 u28 28) u44 44),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z4742 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,(R Z5373 u107 107),Z1791,Z1791⟩,⟨Z2651,(R Z6162 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),(R Z3995 u93 93),(R Z7614 u44 44),(R u71 Z325 71)⟩,⟨Z1121,Z4878,Z1121,Z1121⟩,⟨Z1976,Z5493,Z1976,Z1976⟩,⟨(R u117 Z2866 117),(R Z6727 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z488,Z4274,(R Z7778 u44 44),Z488⟩,⟨Z1322,Z5010,Z1322,Z1322⟩,⟨Z2185,Z5606,Z2185,Z2185⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),Z4464,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1568,Z5242,Z1568,Z1568⟩,⟨Z2430,(R Z5801 u107 107),Z2430,Z2430⟩,⟨Z3449,(R (R Z6999 u28 28) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R (R Z7288 u44 44) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,Z4788,Z910,Z910⟩,⟨(R u36 Z1837 36),Z5391,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2671,(R Z6394 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z4046,Z7698,(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z4930,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z5515 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6756,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z540,Z4303,(R Z7806 u116 116),Z540⟩,⟨Z1377,Z5036,Z1377,Z1377⟩,⟨(R (R Z2289 u100 100) u107 107),Z5632,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3255,Z6864,Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4598 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1604,Z5301,Z1604,Z1604⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5838,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3546,Z7090,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7145,(R u1 Z18 1)⟩,⟨(R u80 Z800 80),Z4664,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1701 65),(R Z5330 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z5974,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z263,Z3840,(R Z7520 u116 116),Z263⟩,⟨(R u84 Z1007 84),(R Z4819 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,(R Z5421 u93 93),Z1928,Z1928⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6542 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4102,(R (R Z7744 u28 28) u44 44),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),Z4956,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2077 u100 100),(R (R Z5553 u93 93) u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2963 121),Z6800,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4378 u93 93),(R Z7835 u116 116),(R u80 Z584 80)⟩,⟨Z1433,Z5201,Z1433,Z1433⟩,⟨(R Z2346 u125 125),Z5725,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z6891 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7185,Z35⟩,⟨(R u65 Z843 65),Z4706,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5349,Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z6054,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3884,(R (R Z7593 u28 28) u44 44),(R u7 Z302 7)⟩,⟨(R Z1070 u93 93),Z4856,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1961,Z5462,Z1961,Z1961⟩,⟨(R u117 Z2853 117),(R Z6690 u44 44),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z473,Z4235,(R Z7762 u28 28),Z473⟩,⟨(R u57 Z1248 57),Z4980,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5576 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,(R Z4414 u93 93),Z629,Z629⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5228 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2404,Z5778,Z2404,Z2404⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,Z7260,(R u65 Z67 65)⟩,⟨(R u84 Z892 84),Z4749,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5377,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2657,(R Z6218 u44 44),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z4010,(R Z7630 u116 116),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z4888,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z5498,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z6739,Z2878,Z2878⟩⟩,⟨⟨Z492,(R Z4279 u107 107),Z7788,Z492⟩,⟨Z1338,Z5014,Z1338,Z1338⟩,⟨Z2202,Z5610,Z2202,Z2202⟩,⟨(R Z3120 u128 128),Z6850,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z691 80),Z4535,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1578,Z5258,Z1578,Z1578⟩,⟨Z2441,(R Z5806 u107 107),Z2441,Z2441⟩,⟨Z3491,(R Z7012 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3792,(R Z7343 u28 28),(R u36 Z159 36)⟩,⟨(R Z940 u20 20),Z4792,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z5398,Z1871,Z1871⟩,⟨(R u36 Z2678 36),Z6422,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4059,(R Z7708 u44 44),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1165 71),Z4935,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z5520 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6760 u44 44),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4311,(R Z7812 u44 44),(R Z545 u107 107)⟩,⟨Z1389,Z5041,Z1389,Z1389⟩,⟨(R (R Z2293 u100 100) u107 107),Z5638,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6868,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4610 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5310,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2485,Z5844,Z2485,Z2485⟩,⟨Z3570,(R Z7108 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7153,(R u65 Z22 65)⟩,⟨(R u80 Z804 80),Z4674,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1712,(R Z5334 u93 93),Z1712,Z1712⟩,⟨Z2570,(R Z5990 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z270,Z3860,Z7534,Z270⟩,⟨(R u84 Z1017 84),(R Z4824 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1946 u46 46),(R Z5426 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2812 126),(R Z6594 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,Z4192,(R Z7748 u28 28),Z440⟩,⟨(R u84 Z1221 84),Z4965,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2082 u100 100),(R Z5559 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z588,(R Z4384 u93 93),(R Z7845 u44 44),Z588⟩,⟨(R u84 Z1437 84),Z5206,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2382 126),Z5738,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7228 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z4727,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z5364 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2623,Z6074,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z315 7),Z3974,Z7598,(R u7 Z315 7)⟩,⟨Z1082,Z4865,Z1082,Z1082⟩,⟨Z1966,(R Z5476 u107 107),Z1966,Z1966⟩,⟨Z2857,Z6713,Z2857,Z2857⟩⟩,⟨⟨Z480,Z4248,(R (R Z7766 u28 28) u116 116),Z480⟩,⟨(R u121 Z1276 121),Z4985,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5584 u93 93),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z6837 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,(R Z4420 u93 93),Z647,Z647⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5233 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2413,(R Z5790 u107 107),Z2413,Z2413⟩,⟨Z3434,Z6983,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R Z7270 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4771,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1821 36),(R Z5382 u107 107),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2661 u116 116),(R Z6286 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4022,(R Z7647 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z4893,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2897,(R Z6744 u44 44),Z2897,Z2897⟩⟩,⟨⟨Z500,Z4285,(R (R Z7792 u44 44) u116 116),Z500⟩,⟨Z1353,Z5019,Z1353,Z1353⟩,⟨(R Z2212 u44 44),Z5616,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3207 126),(R Z6854 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4568,Z705,Z705⟩,⟨Z1588,Z5274,Z1588,Z1588⟩,⟨(R Z2450 u107 107),(R Z5815 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3501,(R Z7025 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3823,(R Z7357 u28 28),(R Z189 u100 100)⟩,⟨(R u84 Z947 84),Z4797,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1897 u53 53),Z5403,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2749 117),Z6450,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4068 u93 93),(R Z7723 u44 44),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1172 71),Z4941,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2036 36),(R Z5535 u93 93),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2946 57),Z6767,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4330,Z7818,(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1393,Z5048,Z1393,Z1393⟩,⟨Z2313,Z5644,Z2313,Z2313⟩,⟨Z3325,(R Z6874 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z751 71),(R Z4620 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1649 80),Z5314,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2493 80),Z5852,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3579,(R Z7129 u28 28),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z7134 u28 28),(R u1 Z6 1)⟩,⟨(R u80 Z791 80),Z4644,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u1 Z1672 1),Z5321,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z5861,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,Z7365,(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4808,Z969,Z969⟩,⟨(R u117 Z1905 117),Z5410,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2764 117),(R Z6486 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4087 u107 107),(R Z7736 u28 28),(R u1 Z398 1)⟩,⟨(R Z1204 u20 20),Z4946,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u36 Z2048 36),(R Z5544 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2952 121),Z6772,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z576,Z4351,(R Z7825 u116 116),Z576⟩,⟨Z1426,Z5193,Z1426,Z1426⟩,⟨(R Z2321 u61 61),Z5652,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,(R Z6881 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7164,(R u65 Z28 65)⟩,⟨(R u80 Z809 80),Z4688,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u36 Z1726 36),Z5341,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6010,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3866,(R Z7568 u28 28),Z292⟩,⟨(R (R u84 Z1022 84) u116 116),Z4833,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1951,Z5436,Z1951,Z1951⟩,⟨Z2825,Z6634,Z2825,Z2825⟩⟩,⟨⟨Z459,Z4212,(R Z7753 u28 28),Z459⟩,⟨(R u84 Z1226 84),(R Z4971 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2115 121),(R Z5567 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6813,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,(R Z4396 u93 93),Z599,Z599⟩,⟨(R u30 Z1450 30),Z5217,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2391 126),(R Z5755 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7250 u28 28),(R u1 Z44 1)⟩,⟨Z864,Z4736,Z864,Z864⟩,⟨Z1765,Z5370,Z1765,Z1765⟩,⟨Z2635,(R Z6130 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),Z3988,(R Z7608 u44 44),(R u71 Z321 71)⟩,⟨Z1108,(R Z4875 u107 107),Z1108,Z1108⟩,⟨Z1973,Z5486,Z1973,Z1973⟩,⟨(R u117 Z2863 117),Z6722,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z485,Z4263,(R Z7772 u44 44),Z485⟩,⟨(R (R Z1312 u28 28) u58 58),Z5004,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2177,Z5600,Z2177,Z2177⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6843 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨Z1560,Z5239,Z1560,Z1560⟩,⟨Z2426,(R Z5796 u107 107),Z2426,Z2426⟩,⟨Z3445,(R Z6996 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R Z7283 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),Z4784,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1830 36),(R Z5388 u107 107),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2667,Z6374,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),Z4038,(R Z7692 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z4926,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R (R Z5512 u93 93) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2908,Z6752,Z2908,Z2908⟩⟩,⟨⟨Z522,Z4294,(R Z7801 u116 116),Z522⟩,⟨Z1372,(R Z5026 u107 107),Z1372,Z1372⟩,⟨Z2281,(R Z5623 u107 107),Z2281,Z2281⟩,⟨(R (R Z3233 u61 61) u64 64),Z6860,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4592 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u93 93),(R Z5283 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5835,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7043 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7142,(R u1 Z14 1)⟩,⟨(R u80 Z797 80),Z4654,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u65 Z1695 65),Z5326,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z5954,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R Z7390 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4816 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,Z5417,Z1919,Z1919⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6518 u44 44),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4096,(R Z7741 u28 28),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),Z4951,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2070,(R Z5549 u93 93),Z2070,Z2070⟩,⟨(R u121 Z2957 121),(R Z6777 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z581,Z4368,(R Z7830 u116 116),Z581⟩,⟨Z1430,Z5198,Z1430,Z1430⟩,⟨(R Z2342 u125 125),(R Z5717 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z6888,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7170 u116 116),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5345,Z1744,Z1744⟩,⟨(R Z2608 u116 116),Z6030,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z296,Z3881,(R Z7590 u28 28),Z296⟩,⟨(R Z1049 u53 53),Z4851,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1955,Z5441,Z1955,Z1955⟩,⟨Z2850,(R Z6674 u44 44),Z2850,Z2850⟩⟩,⟨⟨Z469,Z4228,(R (R Z7759 u28 28) u44 44),Z469⟩,⟨Z1235,(R Z4976 u93 93),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5572 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6817,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,(R Z4404 u93 93),Z621,Z621⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5224 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2401,Z5774,Z2401,Z2401⟩,⟨Z3422,Z6950,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R Z7254 u28 28),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z4745,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1803,Z5374,Z1803,Z1803⟩,⟨Z2652,Z6190,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),(R Z3996 u93 93),Z7615,(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),Z4880,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,Z5494,Z1977,Z1977⟩,⟨Z2868,(R Z6729 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z489,Z4275,(R Z7780 u116 116),Z489⟩,⟨Z1328,Z5011,Z1328,Z1328⟩,⟨Z2186,Z5607,Z2186,Z2186⟩,⟨Z3107,(R Z6847 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u80 Z682 80),Z4468,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1569,Z5244,Z1569,Z1569⟩,⟨Z2431,(R Z5802 u107 107),Z2431,Z2431⟩,⟨Z3452,Z7004,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,(R Z7292 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z4789,Z915,Z915⟩,⟨(R (R u36 Z1839 36) u44 44),Z5395,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u36 Z2672 36),Z6406,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4048,Z7700,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5516 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6757,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z541 u107 107),Z4304,(R Z7808 u44 44),(R Z541 u107 107)⟩,⟨Z1378,Z5037,Z1378,Z1378⟩,⟨(R (R Z2290 u100 100) u107 107),Z5633,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3257,(R Z6865 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4602 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1605 u93 93),Z5302,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5840,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3547,(R Z7097 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7147,(R u65 Z19 65)⟩,⟨(R u80 Z801 80),Z4666,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1703 65),(R (R Z5331 u93 93) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z267,Z3854,(R Z7526 u28 28),Z267⟩,⟨(R u84 Z1008 84),(R Z4820 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,(R (R Z5422 u93 93) u107 107),Z1931,Z1931⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6550 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4103,(R Z7745 u28 28),(R u65 Z430 65)⟩,⟨Z1217,(R Z4957 u107 107),Z1217,Z1217⟩,⟨(R Z2078 u100 100),(R (R Z5554 u93 93) u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6802 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z585 80),(R Z4379 u93 93),(R Z7837 u44 44),(R u80 Z585 80)⟩,⟨(R u84 Z1434 84),Z5202,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2347 u125 125),Z5730,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z4707,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5350,Z1757,Z1757⟩,⟨Z2613,Z6058,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R Z7594 u28 28),(R u7 Z306 7)⟩,⟨Z1076,(R Z4859 u107 107),Z1076,Z1076⟩,⟨Z1962,Z5471,Z1962,Z1962⟩,⟨(R u117 Z2854 117),(R (R Z6694 u44 44) u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z476,Z4236,(R (R Z7763 u28 28) u44 44),Z476⟩,⟨(R u121 Z1265 121),Z4981,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5578 u93 93),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z6826,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z632,(R Z4415 u93 93),Z632,Z632⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5229 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2407,Z5781,Z2407,Z2407⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7261 u44 44),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),Z4750,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5379,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2658,(R Z6226 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z4012,Z7631,(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),Z4889,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),Z5500,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z6740,Z2884,Z2884⟩⟩,⟨⟨Z493,(R Z4280 u107 107),(R Z7789 u116 116),Z493⟩,⟨(R Z1339 u94 94),Z5015,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z5612,Z2207,Z2207⟩,⟨(R (R Z3123 u116 116) u128 128),Z6851,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z693 80),Z4536,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1584,Z5266,Z1584,Z1584⟩,⟨Z2443,(R Z5809 u107 107),Z2443,Z2443⟩,⟨Z3495,Z7013,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3800,(R Z7354 u28 28),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z4793,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z5400,Z1893,Z1893⟩,⟨(R u36 Z2680 36),Z6430,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z366 71),Z4060,Z7713,(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z4937,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z5532 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z546,(R Z4314 u93 93),(R (R Z7813 u44 44) u116 116),Z546⟩,⟨Z1390,Z5042,Z1390,Z1390⟩,⟨(R Z2294 u100 100),Z5640,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6869,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4614 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z5311,Z1637,Z1637⟩,⟨(R u80 Z2487 80),Z5846,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3572,(R Z7118 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R Z7154 u44 44),(R u65 Z23 65)⟩,⟨(R u80 Z805 80),Z4675,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u36 Z1714 36),(R Z5335 u93 93),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2576,Z5994,Z2576,Z2576⟩⟩,⟨⟨Z285,Z3861,(R Z7537 u116 116),Z285⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4825 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1947 u54 54),(R Z5429 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z2813 126),Z6602,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z452,Z4196,(R Z7749 u28 28),Z452⟩,⟨Z1222,(R Z4966 u93 93),Z1222,Z1222⟩,⟨Z2083,(R Z5560 u93 93),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6809,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4387 u93 93) u107 107),(R Z7846 u116 116),(R u80 Z589 80)⟩,⟨(R u84 Z1438 84),Z5207,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2384 126),Z5740,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z7235,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z4728,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z5365,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2625,Z6082,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z317 7),Z3975,Z7600,(R u7 Z317 7)⟩,⟨(R u30 Z1087 30),Z4866,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1968,(R Z5479 u107 107),Z1968,Z1968⟩,⟨Z2858,Z6714,Z2858,Z2858⟩⟩,⟨⟨Z481,Z4254,(R Z7767 u28 28),Z481⟩,⟨(R u121 Z1277 121),Z4988,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,(R Z5585 u93 93),Z2164,Z2164⟩,⟨(R u121 Z3057 121),(R Z6839 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4436 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5234 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2418,(R Z5791 u107 107),Z2418,Z2418⟩,⟨Z3437,(R Z6990 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7273,Z88⟩,⟨(R u84 Z902 84),Z4774,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1822 36),(R Z5383 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2662 u116 116),Z6354,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z334,Z4026,(R (R Z7648 u28 28) u44 44),Z334⟩,⟨(R u7 Z1137 7),Z4901,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5507,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6745,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z503,Z4287,(R Z7794 u116 116),Z503⟩,⟨Z1358,Z5020,Z1358,Z1358⟩,⟨(R Z2213 u44 44),(R Z5617 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6856,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4570,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1589,Z5275,Z1589,Z1589⟩,⟨Z2451,(R Z5816 u107 107),Z2451,Z2451⟩,⟨Z3503,(R Z7029 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z194,Z3824,(R (R Z7358 u28 28) u44 44),Z194⟩,⟨(R u84 Z948 84),Z4798,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1899,Z5405,Z1899,Z1899⟩,⟨(R u117 Z2755 117),(R Z6454 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4082,(R (R Z7728 u44 44) u116 116),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z4942,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2041 36),(R Z5536 u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2947 57),Z6768,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4334 u107 107),(R Z7819 u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1421,Z5050,Z1421,Z1421⟩,⟨(R (R Z2316 u46 46) u61 61),Z5645,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,Z6875,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z785 80),Z4624,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5316,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u80 Z2495 80),Z5854,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3591,(R Z7130 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R (R Z7135 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u80 Z794 80),Z4648,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1689 65),Z5322,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z5866,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,Z7367,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),Z4812,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1909 117),Z5411,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6502,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4091,(R (R Z7737 u28 28) u44 44),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z4947,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2049 36),(R Z5545 u93 93),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2953 121),Z6773,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 Z577 80),Z4352,(R Z7827 u44 44),(R u80 Z577 80)⟩,⟨Z1427,(R Z5194 u93 93),Z1427,Z1427⟩,⟨Z2323,Z5712,Z2323,Z2323⟩,⟨Z3341,Z6884,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R Z7165 u116 116),(R u65 Z29 65)⟩,⟨(R u80 Z810 80),Z4692,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1729,Z5342,Z1729,Z1729⟩,⟨Z2596,(R Z6014 u44 44),Z2596,Z2596⟩⟩,⟨⟨Z293,Z3868,(R Z7578 u28 28),Z293⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨Z1952,Z5437,Z1952,Z1952⟩,⟨Z2830,(R Z6638 u44 44),Z2830,Z2830⟩⟩,⟨⟨Z461,Z4216,(R Z7754 u28 28),Z461⟩,⟨(R u84 Z1227 84),(R Z4972 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2117 121),(R Z5569 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z6814 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R Z4399 u93 93),Z609,Z609⟩,⟨Z1461,Z5220,Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R Z5759 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,(R Z6907 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7251 u28 28),(R u1 Z45 1)⟩,⟨Z882,(R Z4737 u93 93),Z882,Z882⟩,⟨(R u36 Z1771 36),Z5371,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2637,Z6138,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z322 71),Z3990,(R Z7610 u116 116),(R u71 Z322 71)⟩,⟨Z1114,Z4876,Z1114,Z1114⟩,⟨Z1974,Z5491,Z1974,Z1974⟩,⟨(R u117 Z2864 117),Z6724,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z486,Z4264,(R Z7774 u116 116),Z486⟩,⟨Z1316,Z5006,Z1316,Z1316⟩,⟨Z2180,Z5601,Z2180,Z2180⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6844 u28 28) u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4452,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1564,Z5240,Z1564,Z1564⟩,⟨Z2427,(R Z5799 u107 107),Z2427,Z2427⟩,⟨Z3446,(R (R Z6997 u28 28) u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R Z7285 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z4785 u93 93),Z907,Z907⟩,⟨(R u36 Z1831 36),(R Z5389 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2668,Z6382,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),Z4042,(R (R Z7693 u28 28) u44 44),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z4927,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z5513 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,(R Z6754 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z525,Z4295,Z7802,Z525⟩,⟨Z1373,(R Z5027 u107 107),Z1373,Z1373⟩,⟨Z2284,(R Z5624 u107 107),Z2284,Z2284⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6861 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4594 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u93 93),Z5296,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5836,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3524,Z7047,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R Z7143 u116 116),(R u1 Z15 1)⟩,⟨(R u80 Z798 80),Z4655,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1698 65),(R Z5327 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5958,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z247,Z3835,(R Z7510 u116 116),Z247⟩,⟨(R u84 Z1002 84),(R (R Z4817 u93 93) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R Z5418 u93 93),Z1924,Z1924⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6526 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4099,(R Z7742 u28 28),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z4952 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,(R Z5550 u93 93),Z2072,Z2072⟩,⟨(R u121 Z2961 121),Z6797,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z582,(R Z4371 u93 93),Z7831,Z582⟩,⟨(R u84 Z1431 84),(R Z5199 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2344 u125 125),(R Z5719 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z6889,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R Z7178 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5346,Z1746,Z1746⟩,⟨(R Z2610 u116 116),Z6046,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z297,Z3882,(R Z7591 u28 28),Z297⟩,⟨(R u117 Z1053 117),Z4852,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1956,Z5442,Z1956,Z1956⟩,⟨(R Z2851 u53 53),(R Z6682 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z470,Z4231,(R Z7760 u28 28),Z470⟩,⟨(R u57 Z1239 57),(R Z4977 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u107 107),(R Z5574 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),Z6820,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z623,(R Z4411 u93 93),Z623,Z623⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5225 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2402,Z5776,Z2402,Z2402⟩,⟨Z3424,(R Z6957 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R (R Z7255 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z889,Z4746,Z889,Z889⟩,⟨(R (R Z1813 u100 100) u107 107),Z5375,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2655,(R Z6194 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3998,(R Z7616 u116 116),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),Z4882,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),Z5496,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z6735,Z2869,Z2869⟩⟩,⟨⟨Z490,Z4276,Z7782,Z490⟩,⟨(R Z1336 u94 94),(R Z5012 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2187,(R Z5608 u107 107),Z2187,Z2187⟩,⟨(R (R Z3118 u116 116) u128 128),Z6848,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z683,(R Z4518 u107 107),Z683,Z683⟩,⟨Z1571,Z5245,Z1571,Z1571⟩,⟨Z2435,(R Z5804 u107 107),Z2435,Z2435⟩,⟨Z3488,(R Z7007 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3787,(R Z7322 u28 28),Z141⟩,⟨Z917,(R Z4790 u107 107),Z917,Z917⟩,⟨(R (R u36 Z1843 36) u44 44),Z5396,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u36 Z2674 36),(R Z6410 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z363 71),Z4056,(R Z7703 u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z4932,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z5518 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2928 u128 128),Z6758,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z543 u107 107),Z4307,Z7809,(R Z543 u107 107)⟩,⟨Z1385,Z5039,Z1385,Z1385⟩,⟨(R Z2291 u107 107),Z5636,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6866,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4603 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨Z2481,Z5841,Z2481,Z2481⟩,⟨Z3550,Z7098,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7148 u44 44),(R u65 Z20 65)⟩,⟨(R u80 Z802 80),Z4667,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u65 Z1704 65),(R Z5332 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5982,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z268,Z3858,(R (R Z7527 u28 28) u44 44),Z268⟩,⟨(R u84 Z1010 84),(R Z4821 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,(R Z5424 u93 93),Z1937,Z1937⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6554 u28 28) u44 44),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4104,(R (R Z7746 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z4959,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2079 u100 100),(R (R Z5557 u93 93) u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z586,(R Z4380 u93 93),(R (R Z7838 u44 44) u116 116),Z586⟩,⟨(R u84 Z1435 84),Z5203,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2377 126),Z5731,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z6893,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z7222,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z4721,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5351,Z1758,Z1758⟩,⟨Z2619,(R Z6062 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z308 7),Z3895,(R (R Z7595 u28 28) u116 116),(R u7 Z308 7)⟩,⟨Z1077,Z4862,Z1077,Z1077⟩,⟨Z1963,Z5472,Z1963,Z1963⟩,⟨(R u117 Z2855 117),(R Z6698 u44 44),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z478,Z4243,(R (R (R Z7764 u28 28) u44 44) u116 116),Z478⟩,⟨(R u121 Z1270 121),(R Z4982 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5579 u93 93),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3046 121),Z6832,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,(R Z4416 u93 93),Z638,Z638⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5230 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2409,Z5786,Z2409,Z2409⟩,⟨Z3430,(R Z6980 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7262,(R u65 Z69 65)⟩,⟨Z895,Z4768,Z895,Z895⟩,⟨(R Z1817 u107 107),Z5380,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2659,(R Z6254 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),(R Z4014 u107 107),(R Z7641 u116 116),(R u71 Z331 71)⟩,⟨Z1129,Z4891,Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5501,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z6741,Z2885,Z2885⟩⟩,⟨⟨Z496,Z4283,Z7790,Z496⟩,⟨(R Z1340 u94 94),Z5016,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2209,Z5614,Z2209,Z2209⟩,⟨(R u126 Z3204 126),(R Z6852 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z696,(R Z4554 u107 107),Z696,Z696⟩,⟨Z1585,(R Z5268 u107 107),Z1585,Z1585⟩,⟨(R Z2448 u107 107),(R Z5810 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3498,Z7016,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3818,(R Z7355 u28 28),(R u84 Z181 84)⟩,⟨Z943,Z4794,Z943,Z943⟩,⟨(R Z1894 u53 53),Z5401,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u36 Z2683 36),(R Z6442 u116 116),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4062,(R Z7714 u44 44),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z4938 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R (R Z5533 u93 93) u107 107),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z6762 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,(R Z4316 u93 93),(R Z7815 u116 116),Z548⟩,⟨Z1391,Z5044,Z1391,Z1391⟩,⟨Z2295,Z5641,Z2295,Z2295⟩,⟨Z3319,(R Z6870 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R Z4616 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1638 80),Z5312,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2489 80),Z5850,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3574,Z7123,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7155,(R u65 Z25 65)⟩,⟨(R u80 Z806 80),Z4676,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1720,(R Z5337 u93 93),Z1720,Z1720⟩,⟨(R (R Z2581 u54 54) u58 58),Z5998,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3862,Z7541,Z287⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4829 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5430 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6610,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z453,(R Z4199 u93 93),(R (R Z7750 u28 28) u44 44),Z453⟩,⟨Z1223,(R Z4968 u93 93),Z1223,Z1223⟩,⟨(R u57 Z2086 57),(R Z5564 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4388 u93 93) u107 107),(R (R Z7849 u44 44) u116 116),(R u80 Z590 80)⟩,⟨Z1439,(R Z5208 u93 93),Z1439,Z1439⟩,⟨(R u126 Z2386 126),Z5741,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R Z6897 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7238 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z4732,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z5366,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2626,(R Z6094 u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z318 71),Z3976,(R Z7603 u116 116),(R u71 Z318 71)⟩,⟨Z1088,Z4867,Z1088,Z1088⟩,⟨Z1969,(R Z5480 u107 107),Z1969,Z1969⟩,⟨Z2859,Z6715,Z2859,Z2859⟩⟩,⟨⟨Z482,Z4255,(R (R Z7768 u28 28) u116 116),Z482⟩,⟨(R Z1282 u93 93),Z4989,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2166,(R Z5586 u93 93),Z2166,Z2166⟩,⟨(R u121 Z3059 121),(R Z6840 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4440,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨Z2420,(R Z5793 u107 107),Z2420,Z2420⟩,⟨Z3439,(R Z6993 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R Z7274 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z4781,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1824 36),(R Z5384 u107 107),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2663 u116 116),Z6358,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4030,(R (R Z7650 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z4921,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5508,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6746 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z514,Z4288,Z7798,Z514⟩,⟨(R Z1363 u28 28),(R Z5021 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2214 u44 44),(R Z5618 u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z719 7),Z4571,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1597,Z5276,Z1597,Z1597⟩,⟨(R Z2452 u107 107),Z5820,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3505,(R Z7031 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R Z7359 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),(R Z4799 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1900 117),Z5406,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2757 117),Z6462,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z387,Z4083,(R Z7729 u44 44),Z387⟩,⟨(R u71 Z1175 71),(R Z4943 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2042 36),(R Z5539 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6769 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4335 u107 107),Z7820,(R u80 Z573 80)⟩,⟨(R u84 Z1422 84),Z5054,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5646,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3333,(R Z6876 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z787 80),Z4628,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1659,Z5317,Z1659,Z1659⟩,⟨(R u80 Z2498 80),Z5855,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3606,(R Z7131 u28 28),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7136 u28 28),(R u1 Z12 1)⟩,⟨(R u80 Z795 80),Z4650,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u65 Z1692 65),Z5324,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5867,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7372,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),(R Z4813 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1911 117),Z5415,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6506,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4093,(R Z7738 u28 28),(R u65 Z418 65)⟩,⟨Z1206,Z4949,Z1206,Z1206⟩,⟨Z2059,(R Z5546 u93 93),Z2059,Z2059⟩,⟨(R u121 Z2955 121),Z6774,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 Z578 80),Z4362,(R (R Z7828 u44 44) u116 116),(R u80 Z578 80)⟩,⟨(R u84 Z1428 84),Z5195,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2332,Z5714,Z2332,Z2332⟩,⟨Z3351,Z6885,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,Z7166,(R u65 Z30 65)⟩,⟨Z811,Z4699,Z811,Z811⟩,⟨Z1732,(R Z5343 u107 107),Z1732,Z1732⟩,⟨Z2605,(R Z6022 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z294,Z3875,(R Z7588 u28 28),Z294⟩,⟨Z1044,Z4837,Z1044,Z1044⟩,⟨Z1953,Z5438,Z1953,Z1953⟩,⟨Z2834,(R Z6646 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z462,(R Z4220 u107 107),(R (R Z7755 u28 28) u44 44),Z462⟩,⟨Z1228,(R Z4973 u93 93),Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z5570 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6815,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,(R Z4400 u93 93),Z615,Z615⟩,⟨(R Z1473 u61 61),Z5221,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2394 126),Z5766,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R Z7252 u28 28),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4738,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1773 36),Z5372,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2639,Z6142,Z2639,Z2639⟩⟩,⟨⟨(R u71 Z324 71),(R Z3994 u93 93),Z7613,(R u71 Z324 71)⟩,⟨Z1118,Z4877,Z1118,Z1118⟩,⟨Z1975,Z5492,Z1975,Z1975⟩,⟨(R u117 Z2865 117),Z6725,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z487,Z4271,Z7777,Z487⟩,⟨Z1317,Z5009,Z1317,Z1317⟩,⟨Z2183,Z5602,Z2183,Z2183⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6845 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z679 80),Z4460,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1566,Z5241,Z1566,Z1566⟩,⟨Z2429,(R Z5800 u107 107),Z2429,Z2429⟩,⟨Z3447,(R Z6998 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,Z7286,(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z4786,Z908,Z908⟩,⟨(R u36 Z1834 36),Z5390,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2669 36),(R Z6386 u44 44),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4044,(R (R Z7695 u28 28) u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z4928 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z5514 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2920,Z6755,Z2920,Z2920⟩⟩,⟨⟨Z531,Z4296,Z7803,Z531⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨Z2287,Z5626,Z2287,Z2287⟩,⟨Z3254,Z6863,Z3254,Z3254⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4596 u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1603 u93 93),Z5298,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5837,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3545,Z7086,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7144,(R u1 Z17 1)⟩,⟨(R u80 Z799 80),Z4662,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1700 65),(R Z5329 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z5962,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z261,Z3837,Z7513,Z261⟩,⟨(R u84 Z1004 84),(R Z4818 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,(R Z5420 u93 93),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6538 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4100,(R Z7743 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),Z4953,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2076,(R (R Z5552 u93 93) u107 107),Z2076,Z2076⟩,⟨(R u121 Z2962 121),Z6799,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4372 u93 93),Z7834,(R u80 Z583 80)⟩,⟨Z1432,Z5200,Z1432,Z1432⟩,⟨(R Z2345 u125 125),(R Z5723 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7179,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4704,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5347,Z1755,Z1755⟩,⟨Z2611,Z6050,Z2611,Z2611⟩⟩,⟨⟨Z298,Z3883,(R Z7592 u28 28),Z298⟩,⟨(R u117 Z1056 117),Z4853,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z5456,Z1957,Z1957⟩,⟨(R u117 Z2852 117),Z6686,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z472,Z4232,(R (R Z7761 u28 28) u116 116),Z472⟩,⟨(R u57 Z1242 57),(R Z4978 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5575 u93 93),Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z6822,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R Z4412 u93 93),Z625,Z625⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5227 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2403,Z5777,Z2403,Z2403⟩,⟨Z3425,(R Z6961 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7256 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),Z4748,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),Z5376,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z6202,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z4006,(R (R Z7628 u44 44) u116 116),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),Z4886,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z5497,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2876,(R Z6738 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z491,(R Z4277 u107 107),(R Z7787 u44 44),Z491⟩,⟨(R Z1337 u94 94),Z5013,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2188,Z5609,Z2188,Z2188⟩,⟨(R (R Z3119 u116 116) u128 128),Z6849,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z689 80),Z4532,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1574,Z5246,Z1574,Z1574⟩,⟨Z2437,(R Z5805 u107 107),Z2437,Z2437⟩,⟨Z3489,Z7011,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3789,(R Z7333 u28 28),(R u36 Z156 36)⟩,⟨(R Z938 u20 20),Z4791,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5397,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2677,Z6418,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z364 71),Z4058,Z7707,(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z4934,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z5519 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6759,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u107 107),Z4308,(R Z7810 u116 116),(R Z544 u107 107)⟩,⟨Z1388,Z5040,Z1388,Z1388⟩,⟨(R (R Z2292 u100 100) u107 107),Z5637,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6867 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4604 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1608 30),Z5305,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2482,Z5842,Z2482,Z2482⟩,⟨Z3564,Z7102,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R Z7150 u116 116),(R u65 Z21 65)⟩,⟨(R u80 Z803 80),Z4672,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1706,(R Z5333 u93 93),Z1706,Z1706⟩,⟨Z2560,Z5986,Z2560,Z2560⟩⟩,⟨⟨Z269,Z3859,(R (R Z7529 u28 28) u116 116),Z269⟩,⟨(R u84 Z1013 84),(R Z4823 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5425 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,Z4191,(R Z7747 u28 28),Z436⟩,⟨(R u84 Z1220 84),Z4964,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2081 u100 100),(R (R Z5558 u93 93) u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6806,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z587,(R Z4383 u93 93),(R (R Z7844 u44 44) u116 116),Z587⟩,⟨Z1436,Z5205,Z1436,Z1436⟩,⟨(R u126 Z2380 126),Z5736,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z6894,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R Z7223 u44 44),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z4724,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z5363,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2620,Z6070,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z309 7),(R Z3939 u107 107),(R Z7596 u28 28),(R u7 Z309 7)⟩,⟨Z1079,Z4863,Z1079,Z1079⟩,⟨Z1965,(R Z5474 u107 107),Z1965,Z1965⟩,⟨Z2856,(R Z6710 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z479,Z4244,(R (R Z7765 u28 28) u44 44),Z479⟩,⟨(R u121 Z1271 121),Z4984,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5580 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6833,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4419 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5232 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2411,(R Z5789 u107 107),Z2411,Z2411⟩,⟨Z3433,(R Z6982 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7263 u116 116),(R u65 Z70 65)⟩,⟨Z899,(R Z4770 u93 93),Z899,Z899⟩,⟨(R u36 Z1819 36),Z5381,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2660 u116 116),Z6262,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4019,(R Z7645 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z4892,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6743,Z2888,Z2888⟩⟩,⟨⟨Z499,Z4284,(R Z7791 u44 44),Z499⟩,⟨Z1341,Z5018,Z1341,Z1341⟩,⟨(R Z2210 u44 44),Z5615,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),Z6853,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4555 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1586,Z5272,Z1586,Z1586⟩,⟨(R Z2449 u107 107),(R Z5814 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3500,(R Z7018 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3822,(R Z7356 u28 28),(R u84 Z184 84)⟩,⟨(R u84 Z945 84),Z4796,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1895 u53 53),Z5402,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2688 u20 20),Z6446,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4067 u93 93),(R Z7716 u116 116),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1171 71),Z4939,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2035 36),(R Z5534 u93 93),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2945 57),Z6766,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4320,(R Z7817 u116 116),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1392,Z5046,Z1392,Z1392⟩,⟨Z2310,Z5642,Z2310,Z2310⟩,⟨Z3321,(R Z6872 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R Z4618 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1640 80),(R Z5313 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2491,Z5851,Z2491,Z2491⟩,⟨Z3575,(R Z7128 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R Z7156 u116 116),(R u65 Z26 65)⟩,⟨(R u80 Z807 80),Z4683,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u36 Z1723 36),(R Z5338 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6002,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3863,(R Z7548 u44 44),Z289⟩,⟨(R (R u84 Z1020 84) u116 116),Z4831,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5433,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R Z6614 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z454,(R Z4200 u93 93),(R Z7751 u28 28),Z454⟩,⟨Z1224,(R Z4969 u93 93),Z1224,Z1224⟩,⟨(R u57 Z2089 57),(R Z5565 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z6811,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z591 80),(R Z4391 u93 93),(R (R Z7851 u44 44) u116 116),(R u80 Z591 80)⟩,⟨(R u84 Z1440 84),Z5209,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2388 126),Z5742,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7248 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z4734,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5367,Z1763,Z1763⟩,⟨Z2632,Z6114,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3984,Z7605,(R u71 Z319 71)⟩,⟨Z1103,(R Z4868 u107 107),Z1103,Z1103⟩,⟨Z1971,Z5481,Z1971,Z1971⟩,⟨Z2860,Z6718,Z2860,Z2860⟩⟩,⟨⟨Z483,(R Z4259 u93 93),Z7769,Z483⟩,⟨Z1288,Z4990,Z1288,Z1288⟩,⟨Z2173,Z5598,Z2173,Z2173⟩,⟨(R Z3069 u107 107),(R Z6841 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z651 u93 93),Z4448,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨Z2423,(R Z5794 u107 107),Z2423,Z2423⟩,⟨Z3441,(R Z6994 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R Z7276 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z4782,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1825 36),(R Z5385 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2664 u116 116),(R Z6362 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4031,(R Z7658 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z4923 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5510 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6748,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4291,(R Z7799 u44 44),Z515⟩,⟨(R Z1364 u28 28),(R Z5022 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2215,(R Z5619 u107 107),Z2215,Z2215⟩,⟨Z3231,Z6858,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z720 7),Z4580,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1598,(R Z5277 u107 107),Z1598,Z1598⟩,⟨(R Z2453 u107 107),Z5821,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3506,(R (R Z7032 u44 44) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z4800,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1902,Z5407,Z1902,Z1902⟩,⟨(R u117 Z2758 117),Z6466,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4084,(R Z7733 u28 28),(R u1 Z389 1)⟩,⟨Z1182,Z4944,Z1182,Z1182⟩,⟨Z2044,(R Z5540 u93 93),Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z6770,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z574,Z4342,(R Z7823 u44 44),Z574⟩,⟨Z1423,Z5055,Z1423,Z1423⟩,⟨(R (R Z2319 u46 46) u61 61),Z5650,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3335,(R Z6878 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z788 80),Z4631,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1663 1),(R Z5318 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u128 128),Z5856,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3611,(R Z7132 u28 28),Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36393 ok36393)
