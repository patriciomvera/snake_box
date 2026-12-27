import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119859250413579) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1026920782679015478) (lf 15503581351) (lf 15503581351)) (node (lf 123709085556881) (lf 828753600028393480) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 104465953243198) (lf 2023543) (lf 2023543))) (node (node (lf 1206973497100812292) (lf 1080987065200279648) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1450033) (lf 1144046258828066928) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 972854491231715340) (lf 53332287332377) (lf 53332287332377)) (lf 3326221)) (node (node (lf 12013756563) (lf 8043744270026546003992) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 8634085149367948017748) (lf 104466155454618) (lf 104466155454618)) (node (lf 1585320401457315872) (lf 104465953177620) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440987)) (node (node (lf 87971467575436) (lf 125356406571108) (lf 87971467575436) (lf 87971467575436)) (node (lf 729169) (lf 9372026979807314968678) (lf 729169) (lf 729169)) (node (lf 1630361895557480490) (lf 828753601639006240) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12080873607))) (node (node (node (lf 1335431) (lf 1053954470104891403) (lf 1335431) (lf 1335431)) (node (lf 101166882275492) (lf 1008918478797406284) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916691) (lf 7231916385199915925512) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 972891881070067792) (lf 17114783959) (lf 17114783959))) (node (node (lf 139275) (lf 1117019160485757030) (lf 139275) (lf 139275)) (node (lf 12550856883) (lf 9150566945342316298294) (lf 12550856883) (lf 12550856883)) (node (lf 136903762026649) (lf 828753600296828940) (lf 136903762026649) (lf 136903762026649)) (lf 3490073)) (node (node (lf 118209782145171) (lf 8855473066865280729112) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926021586976) (lf 8855419057754612645974) (lf 175926021586976) (lf 175926021586976)) (node (lf 7181492323) (lf 999913472794427412) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 123705863938201) (lf 139650460385406) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314768067) (lf 7969624018563054534664) (lf 129207314768067) (lf 129207314768067)) (node (lf 110620845065368920025317422) (lf 8781505950983259668512) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12081004555))) (node (node (node (lf 4630683653) (lf 1026938371845161046) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1026938374865059926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14497259716) (lf 7969849198544423469064) (lf 14497259716) (lf 14497259716)) (node (lf 1720444884563509310) (lf 8781587032269226901566) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695919) (lf 1035913686403563544) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1117010367815286870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 909828289194442764) (lf 120410684874907) (lf 120410684874907)) (lf 3326257)) (node (node (lf 48930482233353) (lf 119858848301146) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311491) (lf 8486511200076538052698) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369781412) (lf 936849887629803542) (lf 15369781412) (lf 15369781412)) (lf 3424633)) (node (node (lf 12013887651) (lf 981902378054402134) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 6124994647185017716744) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 882806693175001126) (lf 140203773485231) (lf 140203773485231)) (lf 112162266734668))) (node (node (node (lf 1122313) (lf 1053962166686400523) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 1080987067951743072) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571222) (lf 8191291192222633558024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1974497) (lf 8191327257303536304202) (lf 1974497) (lf 1974497))) (node (node (lf 14026940557) (lf 1080962876816883736) (lf 14026940557) (lf 14026940557)) (node (lf 12416639157) (lf 8265105227498765598796) (lf 12416639157) (lf 12416639157)) (node (lf 123710025162959) (lf 82468069883924) (lf 123710025162959) (lf 123710025162959)) (lf 3260747)) (node (node (lf 7969822190145161576584) (lf 1035951070067343456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 98531217821735768159698950) (lf 8855491120846208843872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 8781623039076013375510) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 131950455947275)) (node (node (lf 15369281669) (lf 1080989266438127716) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 7674539163777948139528) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 936849888971980842) (lf 132507191877809) (lf 132507191877809)) (lf 131953476067440)))) (node (node (node (node (lf 548875) (lf 128655343566859) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 1116992775226589238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080978823360118928) (lf 7674593206973476683784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147447) (lf 1071961177267748926) (lf 8121147447) (lf 8121147447))) (node (node (lf 95117487743109) (lf 1144037459110920203) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030849709) (lf 1008908583326974006) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967257) (lf 675616914617319436) (lf 8120967257) (lf 8120967257)) (lf 3260687)) (node (node (lf 10182981044251920580612) (lf 9150548914451132366872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 9371972926716181774420) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 118759604551700) (lf 15101321433) (lf 15101321433)) (lf 3318163)) (node (node (lf 2214846487) (lf 136351522848888) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 9372063014101892137072) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 7674638256163890004000) (lf 131407411765419) (lf 131407411765419)) (lf 12483526667))) (node (node (node (lf 1597579) (lf 1144026463994478603) (lf 1597579) (lf 1597579)) (node (lf 101166882259080) (lf 1144026467618766924) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698569923) (lf 7969786148149640167432) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 1071978769453793374) (lf 16577650871) (lf 16577650871))) (node (node (lf 385035) (lf 1080992560946429963) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 8486529194683838267446) (lf 12550824083) (lf 12550824083)) (node (lf 1117012018962530456) (lf 7010528436916257636364) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3277083)) (node (node (lf 963870386017198214) (lf 9372062965723380514840) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14161584323) (lf 8634085150467459645526) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 720658408449245206) (lf 15369789603) (lf 15369789603)) (lf 3211631)) (node (node (lf 123156108116112) (lf 1026932876770050124) (lf 123156108116112) (lf 123156108116112)) (node (lf 8634058123378647646346) (lf 720650709317615624) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203907735787) (lf 972865486348402720) (lf 140203907735787) (lf 140203907735787)) (lf 123156846174304))) (node (node (node (lf 11074117765) (lf 1080981565829988363) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1117010367412633686) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 7674728314962298044424) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718431) (lf 936856480001867844) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214731789) (lf 954857689203769368) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 1035951072080609376) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 7453340366678639755276) (lf 120410617757850) (lf 120410617757850)) (lf 3408193)) (node (node (lf 119307817394327) (lf 128654941323370) (lf 119307817394327) (lf 119307817394327)) (node (lf 125907840311429) (lf 9150612001129799385178) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 855766397270605846) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 160531180961796) (lf 1144031964640034902) (lf 160531180961796) (lf 160531180961796)) (node (lf 112713499443340) (lf 675614715594063880) (lf 112713499443340) (lf 112713499443340)) (node (lf 9372026984762366017710) (lf 972878685722574886) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 117659824472075))) (node (node (node (lf 10268844169) (lf 1117012563415990362) (lf 10268844169) (lf 10268844169)) (node (lf 4228243495) (lf 1053967669210726500) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 693631310173995020) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 11879587985) (lf 963872585039921176) (lf 11879587985) (lf 11879587985)) (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (node (lf 140202699579599) (lf 855771894291628052) (lf 140202699579599) (lf 140202699579599)) (lf 3457357)) (node (node (lf 10404368998033136959498) (lf 1080989265364385892) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294601) (lf 9372063005305799114848) (lf 4765294601) (lf 4765294601)) (node (lf 8121098343) (lf 7674638252865355120666) (lf 8121098343) (lf 8121098343)) (lf 819738704125280280)) (node (node (lf 8412526040113556504708) (lf 1117019162968784998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714443) (lf 7010483398720960593928) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 8191264189316566958122) (lf 974931) (lf 974931)) (lf 139650057355275)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139650460008459) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 119859251150938) (lf 12416589991) (lf 12416589991)) (node (lf 1728595) (lf 828755799051681800) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 999906881764573252) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 1053967666459263076) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 1144016572148334646) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 693631313126834188) (lf 123709622509781) (lf 123709622509781)) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 9371927857734559154200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 9371981933915436531796) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321377) (lf 972881979022753812) (lf 15101321377) (lf 15101321377)) (lf 3440993)) (node (node (lf 6375596059) (lf 1026920782142144566) (lf 6375596059) (lf 6375596059)) (node (lf 113813212455107) (lf 6124949611188743929864) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 101165807747104) (lf 130857655943338) (lf 130857655943338)) (lf 119857237549146))) (node (node (node (lf 7158066364012550996100) (lf 1026937269984591883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1026937275353432148) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 909828288926007304) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 8191237178713918963774) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187979) (lf 1144046255204073483) (lf 1187979) (lf 1187979)) (node (lf 12349513906) (lf 9372062982216054931510) (lf 12349513906) (lf 12349513906)) (node (lf 52232909840411) (lf 7969759128750899150860) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 13745439023113) (lf 131952939335792) (lf 13745439023113) (lf 13745439023113)) (node (lf 1017928978064244931) (lf 9150611998930776129622) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15772442819) (lf 828752501456273430) (lf 15772442819) (lf 15772442819)) (lf 3342703)) (node (node (lf 2886000675) (lf 1144026467081896012) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 74771488473096) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058063) (lf 8191327234213792120864) (lf 132507192058063) (lf 132507192058063)) (lf 131952939196528))) (node (node (node (lf 1105927) (lf 1144031961552699403) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1035947773143072858) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 936823494653034504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310257855) (lf 972888576092618822) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3288473609) (lf 1026915283241828376) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 1117018064396681316) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 999876089399001100) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 101715631349897) (lf 102266796474422) (lf 101715631349897) (lf 101715631349897)) (node (lf 1026932878448541828) (lf 9372026973210245202010) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 882787995034877974) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 15369281699) (lf 1053962171115716698) (lf 15369281699) (lf 15369281699)) (node (lf 6376005711) (lf 8191029983444245594120) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 8191210143922015158310) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 123157383012448))) (node (node (node (lf 221195) (lf 1026943869403299936) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1053968768722354278) (lf 12819243183) (lf 12819243183)) (node (lf 6510288983) (lf 765688905285664780) (lf 6510288983) (lf 6510288983)) (lf 3514795)) (node (node (lf 1204243) (lf 1144016570135068696) (lf 1204243) (lf 1204243)) (node (lf 136901614280857) (lf 9372062994310682837068) (lf 136901614280857) (lf 136901614280857)) (node (lf 1144037465621446862) (lf 1071944679626637332) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3424597)) (node (node (lf 120409073868947) (lf 1117024659453182064) (lf 120409073868947) (lf 120409073868947)) (node (lf 729159) (lf 9371981942711529554020) (lf 729159) (lf 729159)) (node (lf 925797) (lf 972878684917268506) (lf 925797) (lf 925797)) (lf 981868290710913048)) (node (node (lf 10846928735012479320070) (lf 1144046258291196016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6510223439) (lf 7674566185375712411656) (lf 6510223439) (lf 6510223439)) (node (lf 1666396739890462770) (lf 972878686393663536) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008906381149601846)))) (node (node (node (node (lf 1335429) (lf 1008918475777507404) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 131953879056496) (lf 11879620745) (lf 11879620745)) (node (lf 5839151171) (lf 7969759126551875895304) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 118759604551750) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552966797) (lf 1144039658134208523) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 8412679167994082541622) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509721) (lf 6272613637970259607564) (lf 123709622509721) (lf 123709622509721)) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 8634103130781108699160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650796011694) (lf 9372026969911710318676) (lf 139650796011694) (lf 139650796011694)) (node (lf 15101206689) (lf 118753161953300) (lf 15101206689) (lf 15101206689)) (lf 3391845)) (node (node (lf 1318945) (lf 126456320852070) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 7231754255613330292744) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 1071957877122252832) (lf 62129856929895) (lf 62129856929895)) (lf 126454307283046))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649251) (lf 1117009267901005908) (lf 102816082649251) (lf 102816082649251)) (node (lf 119311307530437) (lf 1071957875511640072) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 999903577189695550) (lf 2089087) (lf 2089087))) (node (node (lf 1433739) (lf 98966516727832) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1008922877246570580) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 792710504929165324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309863)) (node (node (lf 48929945346057) (lf 12483723420) (lf 48929945346057) (lf 48929945346057)) (node (lf 6778626117) (lf 9150666042126304673878) (lf 6778626117) (lf 6778626117)) (node (lf 6778560549) (lf 7010555464011580047382) (lf 6778560549) (lf 6778560549)) (lf 3506547)) (node (node (lf 15235063971) (lf 1053958872580833364) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 999873890375335944) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773485287) (lf 7969930278730879074340) (lf 140203773485287) (lf 140203773485287)) (lf 139649520590974))) (node (node (node (lf 581639) (lf 1026940570868416602) (lf 581639) (lf 581639)) (node (lf 96768634421388) (lf 1144034164200161370) (lf 96768634421388) (lf 96768634421388)) (node (lf 122610110881943) (lf 7674755336560062316552) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089201) (lf 1071975465952673862) (lf 2089201) (lf 2089201))) (node (node (lf 5436219409) (lf 102266662223896) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1117021362931564650) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 8781559983183671934988) (lf 69825364451415) (lf 69825364451415)) (lf 3342663)) (node (node (lf 828750302635278472) (lf 1035944472997576788) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 5839052867) (lf 8634112177562782056544) (lf 5839052867) (lf 5839052867)) (node (lf 1108016365720846502) (lf 1071939182068809750) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506559)) (node (node (lf 11611185285) (lf 1026943871886327904) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 828747002958528520) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 999890383050162214) (lf 62129856716849) (lf 62129856716849)) (lf 126455917625355))) (node (node (node (lf 1269899) (lf 1035951068926492768) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1080992565509881962) (lf 16040452267) (lf 16040452267)) (node (lf 5973401625) (lf 882782497342128140) (lf 5973401625) (lf 5973401625)) (lf 3227913)) (node (node (lf 5570224147) (lf 7896161310237346398232) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276699) (lf 8634040113371674230868) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 936839987327189012) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)) (node (node (lf 981886983751221386) (lf 116560313548884) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5436383241) (lf 9372026978707803340900) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 8191291202118238208026) (lf 61030076604459) (lf 61030076604459)) (lf 1035911486239457304)) (node (node (lf 88859811120685952352403462) (lf 954863188640956470) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7584096337) (lf 7453223270889304653832) (lf 7584096337) (lf 7584096337)) (node (lf 1859795) (lf 7969930285327948841008) (lf 1859795) (lf 1859795)) (lf 1053942375476805643))))) (node (node (node (node (node (lf 286725) (lf 125356808634379) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 1035927981933772854) (lf 15503646887) (lf 15503646887)) (node (lf 132505178579089) (lf 7231871349203642138632) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 936853188446388286) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887797105876965343236) (lf 1117015861950873696) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 1144050656874578040) (lf 7583703087) (lf 7583703087)) (node (lf 8120901717) (lf 999876089398591500) (lf 8120901717) (lf 8120901717)) (lf 3162383)) (node (node (lf 14161240211) (lf 8265105198911463276568) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 9150593983432754987092) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457250336) (lf 107764488110100) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473755)) (node (node (lf 10537353356) (lf 126455918198886) (lf 10537353356) (lf 10537353356)) (node (lf 5973352457) (lf 9372063008604333998182) (lf 5973352457) (lf 5973352457)) (node (lf 13355938164155175485482) (lf 747685503771656224) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 12080873483))) (node (node (node (lf 1597575) (lf 1080976068271767563) (lf 1597575) (lf 1597575)) (node (lf 96768164659336) (lf 1026932877306921036) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698602707) (lf 792708305905909768) (lf 14698602707) (lf 14698602707)) (node (lf 17114783927) (lf 999913478834339920) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 1117019160754192486) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 8412724203990356328502) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930329) (lf 747674508655378444) (lf 136904298930329) (lf 136904298930329)) (lf 3162395)) (node (node (lf 819738705199775878) (lf 8855491081263790243864) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4765294659) (lf 9150566962934502342742) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 828747003898052630) (lf 15504023779) (lf 15504023779)) (lf 3441003)) (node (node (lf 123705863938193) (lf 954875282731991116) (lf 123705863938193) (lf 123705863938193)) (node (lf 8043708269824413548682) (lf 8190984947447971807240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361578709332567638062) (lf 882793492593016864) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 12483657867))) (node (node (node (lf 9463472261) (lf 1026938372113596502) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 1035945574119817302) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1761367) (lf 8191210127429340741640) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 8191327250706466537534) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 927837190414745734) (lf 1080949682677350424) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11437512784544503480342) (lf 1144031965579558998) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244874) (lf 936849886958714892) (lf 122060489244874) (lf 122060489244874)) (lf 3408183)) (node (node (lf 10330573015638421454856) (lf 123157383184480) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 125908377182403) (lf 8855446081551400173658) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 972878684648833046) (lf 125909249589412) (lf 125909249589412)) (lf 3449251)) (node (node (lf 15235113123) (lf 1026938374328189014) (lf 15235113123) (lf 15235113123)) (node (lf 114362968260804) (lf 6272568599774962565128) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773452495) (lf 101166210400294) (lf 140203773452495) (lf 140203773452495)) (lf 112162266251275))) (node (node (node (lf 9739988966106397196292) (lf 1053962168901124186) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 1117015864970772576) (lf 7449485359) (lf 7449485359)) (node (lf 1108004270019068054) (lf 8191327221019652587528) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139654621692128) (lf 8781650089261079969866) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 10805715081) (lf 1116991673835913240) (lf 10805715081) (lf 10805715081)) (node (lf 101717107974297) (lf 8265123241897275113548) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862871) (lf 936831191234035732) (lf 140202833862871) (lf 140202833862871)) (lf 3342667)) (node (node (lf 972878685320454280) (lf 1080987066341130336) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 5436399685) (lf 9150639026026098540640) (lf 5436399685) (lf 5436399685)) (node (lf 7584145509) (lf 720660607472500762) (lf 7584145509) (lf 7584145509)) (lf 85772108619800)) (node (node (lf 125906229502117) (lf 1117018063457157220) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966989007) (lf 6125039683181291503624) (lf 14966989007) (lf 14966989007)) (node (lf 16174948529) (lf 855777392386883626) (lf 16174948529) (lf 16174948529)) (lf 136351522545784)))) (node (node (node (node (lf 286739) (lf 131953878499339) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 1144014372990861366) (lf 11879637157) (lf 11879637157)) (node (lf 8855446076609906966672) (lf 7969741112153366380552) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 107764488126532) (lf 8523800679) (lf 8523800679))) (node (node (lf 112709673787525) (lf 1144037459983581280) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686383) (lf 1026922981836488758) (lf 16174686383) (lf 16174686383)) (node (lf 6510288921) (lf 7453160222693544607756) (lf 6510288921) (lf 6510288921)) (lf 3293455)) (node (node (lf 1243039678253408274) (lf 9371909843336049639448) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 8523341879) (lf 8634112170965712289876) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179297) (lf 122058139484180) (lf 123710025179297) (lf 123710025179297)) (lf 3342687)) (node (node (lf 4228128799) (lf 139650057732222) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 630578715964833800) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 8781442900588476366880) (lf 129207851638955) (lf 129207851638955)) (lf 12483526795))) (node (node (node (lf 1335443) (lf 963886877550231636) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 963886880570130516) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 855785093397463048) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 882809985267433534) (lf 2039929) (lf 2039929))) (node (node (lf 647179) (lf 1080992562758418538) (lf 647179) (lf 647179)) (node (lf 6863008549520194945170) (lf 8855464076158700388406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117015867454570648) (lf 7231889365801174908940) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326235)) (node (node (lf 963870385950048390) (lf 12081004700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235326147) (lf 8855446079352376918102) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 7674566193072293806102) (lf 15772475619) (lf 15772475619)) (lf 3244399)) (node (node (lf 123156108083344) (lf 1035940076024807500) (lf 123156108083344) (lf 123156108083344)) (node (lf 8634058124478159274122) (lf 747672307484491784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090831) (lf 999887084515278880) (lf 132507192090831) (lf 132507192090831)) (lf 125355869397092))) (node (node (node (lf 13221601413) (lf 1117010364392734806) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1144031965176905814) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 7969876220142187741192) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718399) (lf 972885277557702724) (lf 17114718399) (lf 17114718399))) (node (node (lf 3288473613) (lf 963864888458526744) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 1117015865373425760) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 882782497476739084) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506497)) (node (node (lf 101715094462601) (lf 131953476206704) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377182341) (lf 9371972930014716657754) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 7674701301061115166742) (lf 7449927751) (lf 7449927751)) (lf 3219847)) (node (node (lf 1315106069256880132) (lf 1008926174841929818) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114362968211596) (lf 7453160220494521352200) (lf 114362968211596) (lf 114362968211596)) (node (lf 8855513644349823500462) (lf 999900283486847014) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119858848129114))) (node (node (node (lf 684626317392527492) (lf 1117012563684425818) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 1080989266974998628) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 720652908340871180) (lf 53332287348821) (lf 53332287348821)) (lf 3293443)) (node (node (lf 14027071633) (lf 981886983549435928) (lf 14027071633) (lf 14027071633)) (node (lf 136901614297241) (lf 9371972922318135263308) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008928926708973774) (lf 87965628104724) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490125)) (node (node (lf 102814874558611) (lf 1117018062383415396) (lf 102814874558611) (lf 102814874558611)) (node (lf 5973352519) (lf 8634112179761805312100) (lf 5973352519) (lf 5973352519)) (node (lf 925799) (lf 882806692369694746) (lf 925799) (lf 925799)) (lf 918817895927611416)) (node (node (lf 1368103) (lf 1117021361992040554) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 7231844327605877866504) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 882806693846089776) (lf 974899) (lf 974899)) (lf 918834384642424843)))) (node (node (node (node (lf 1106053) (lf 139650460115070) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 123157786034272) (lf 11879637129) (lf 11879637129)) (node (lf 5839167571) (lf 765686708141637640) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1071964475802632260) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293049477) (lf 1080989262411497483) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686353) (lf 8043699250522946633782) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043093) (lf 7453178237092054122508) (lf 136903762043093) (lf 136903762043093)) (lf 3227925)) (node (node (lf 84023517438318590189256710) (lf 8855446045267516456984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015844192430) (lf 8855491114249139077204) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101272273) (lf 107756837699604) (lf 15101272273) (lf 15101272273)) (lf 3490145)) (node (node (lf 4228112407) (lf 1053942379906416694) (lf 4228112407) (lf 4228112407)) (node (lf 120410416455883) (lf 6272523563778688778248) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 936849888300892192) (lf 129207784521898) (lf 129207784521898)) (lf 123155772399712))) (node (node (node (lf 872488965) (lf 1035944471588290644) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 1035944474608189524) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522516036) (lf 936849886690279432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775325369) (lf 909831583300108350) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187975) (lf 1144046256076603504) (lf 1187975) (lf 1187975)) (node (lf 101167217918116) (lf 1008918479200059468) (lf 101167217918116) (lf 101167217918116)) (node (lf 1558297154224275530) (lf 8191120057635816423436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)) (node (node (lf 48929945346069) (lf 136350985846904) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 9371972927815693402198) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 828753600967917590) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 11208532131) (lf 981901278542774356) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 909801896485748744) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 828759099465662500) (lf 132507192058031) (lf 132507192058031)) (lf 136350985674872))) (node (node (node (lf 73735) (lf 1008926172358901850) (lf 73735) (lf 73735)) (node (lf 96768634470564) (lf 1053962171652587610) (lf 96768634470564) (lf 96768634470564)) (node (lf 103367511432038939215151126) (lf 972852292208869384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773386943) (lf 972891874627551302) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5435957257) (lf 1080958478770372632) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 1144039662160953444) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 1071933684510670860) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 119307817394313) (lf 123157785837664) (lf 119307817394313) (lf 119307817394313)) (node (lf 1026937276495052932) (lf 9372063002007264231514) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526567) (lf 936831191234428950) (lf 131407143526567) (lf 131407143526567)) (lf 3408255)) (node (node (lf 125905692565667) (lf 1080983768879988826) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 5903651732698609958920) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 8781505954281794551846) (lf 1974385) (lf 1974385)) (lf 123157383045216))) (node (node (node (lf 352267) (lf 1026943867054456843) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1080990366486626406) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 792710503452540940) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 1543675923) (lf 8265060162915189489688) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 8043744303011894837332) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915530088654) (lf 936838887815544852) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3473749)) (node (node (lf 837755303000948874) (lf 100067639132214) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5973270537) (lf 8855491123045232099428) (lf 5973270537) (lf 5973270537)) (node (lf 991333) (lf 999900282681540634) (lf 991333) (lf 991333)) (lf 1008889888475185176)) (node (node (lf 10847144907794593103878) (lf 1144050656337707128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223437) (lf 7969714090555602108424) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 1071957878195994672) (lf 2023651) (lf 2023651)) (lf 1008906378532012043)))) (node (node (node (node (lf 1597573) (lf 1008918473160097803) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 136351925567608) (lf 12416491657) (lf 12416491657)) (node (lf 14430150867) (lf 8191120055436793167880) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 122058139484230) (lf 16712130775) (lf 16712130775))) (node (node (lf 6346382602072256233604) (lf 1144039659006836836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 9150548930943806783542) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043033) (lf 720652910891106316) (lf 136903762043033) (lf 136903762043033)) (lf 3277079)) (node (node (lf 100615582834835) (lf 8855464059666025971736) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019321196298414) (lf 9372062998708729348180) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859683) (lf 122052099489812) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 6509830169) (lf 128655344107626) (lf 6509830169) (lf 6509830169)) (node (lf 129207314784459) (lf 630578719320277000) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 7674701306558673305632) (lf 69826572574827) (lf 69826572574827)) (lf 126454307315814))) (node (node (node (lf 1409392645) (lf 1144030862041055243) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 1144030865665278036) (lf 129205167055019) (lf 129205167055019)) (node (lf 118761551708356) (lf 7231979435594699227144) (lf 118761551708356) (lf 118761551708356)) (node (lf 69826438225983) (lf 1071961172301365310) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 102265051611160) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 1117009268303659092) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 855785093665898508) (lf 122610245066955) (lf 122610245066955)) (lf 3326247)) (node (node (lf 18143619751945) (lf 112162266906700) (lf 18143619751945) (lf 18143619751945)) (node (lf 6778691653) (lf 9372026971011221946454) (lf 6778691653) (lf 6778691653)) (node (lf 1603336999258325028) (lf 855785094336987158) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619)) (node (node (lf 11476983971) (lf 1080980470345105492) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 1071931485487005704) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 828755801064947750) (lf 131407411994831) (lf 131407411994831)) (lf 100067638165515))) (node (node (node (lf 1122439) (lf 1026940568519524363) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1026943872423198816) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 7969903241739952013320) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089185) (lf 1071978764487606342) (lf 2089185) (lf 2089185))) (node (node (lf 9731940489) (lf 963869286505037848) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1117024661466447984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105784551419033653416149022) (lf 8781650055176219508748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)) (node (node (lf 972865490711134344) (lf 1080980469271363668) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5839118407) (lf 8855473106447699329120) (lf 5839118407) (lf 5839118407)) (node (lf 130857387704486) (lf 7969930271034297679894) (lf 130857387704486) (lf 130857387704486)) (lf 83571943604235)) (node (node (lf 15369347237) (lf 1053965469650600032) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 7231817306008113594376) (lf 6375989319) (lf 6375989319)) (node (lf 7583965233) (lf 7969930279830390702118) (lf 7583965233) (lf 7583965233)) (lf 128654941151338))) (node (node (node (lf 1400971) (lf 1053965465221333003) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1117021362528911466) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 76970511728652) (lf 66526426882073) (lf 66526426882073)) (lf 3178765)) (node (node (lf 10403111059) (lf 8265096191712208519192) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 9150548947436481200212) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 855780690384781332) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)) (node (node (lf 88521223397517) (lf 117659825176662) (lf 88521223397517) (lf 88521223397517)) (node (lf 729157) (lf 9372063007504822370404) (lf 729157) (lf 729157)) (node (lf 1630363545429098570) (lf 8781587012478017601562) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1080947482513244184)) (node (node (lf 12282290339) (lf 963870387895713846) (lf 12282290339) (lf 12282290339)) (node (lf 6510223377) (lf 7674584199774221926408) (lf 6510223377) (lf 6510223377)) (node (lf 1859763) (lf 8191327243009885143088) (lf 1859763) (lf 1859763)) (lf 1080963973643681803))))) (node (node (node (node (node (lf 155659) (lf 125356808953956) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1053942380443287606) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898670284) (lf 747672309632122888) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147495) (lf 972881985465417790) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797105876965343236) (lf 1117015862219309152) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660497424) (lf 954865387798429750) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5973385241) (lf 1071933684510261260) (lf 5973385241) (lf 5973385241)) (lf 3211535)) (node (node (lf 945853788618670227) (lf 8412679151501408124952) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 102816283967642) (lf 8855464092651374805076) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401054597152) (lf 12348604436) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490139)) (node (node (lf 10738704524) (lf 128654941454442) (lf 10738704524) (lf 10738704524)) (node (lf 663561) (lf 9150666053121420951658) (lf 663561) (lf 663561)) (node (lf 131407411962059) (lf 7010555469509138186272) (lf 131407411962059) (lf 131407411962059)) (lf 12080873611))) (node (node (node (lf 1204363) (lf 1080976070084001868) (lf 1204363) (lf 1204363)) (node (lf 101166211170440) (lf 1080976072835465292) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430134467) (lf 7453277314084833198088) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 1071971072872398928) (lf 16577781975) (lf 16577781975))) (node (node (lf 385041) (lf 1144040758250029158) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 8486511180285328752694) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570708) (lf 8191102043237306908684) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195163)) (node (node (lf 963853893275631750) (lf 9150638986443679940632) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5033746499) (lf 8412724221582542372950) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 828750302432985110) (lf 15772459235) (lf 15772459235)) (lf 3457387)) (node (node (lf 88521156264080) (lf 981896880496263244) (lf 88521156264080) (lf 88521156264080)) (node (lf 8634004080183119200394) (lf 675614712372822024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110621361578709332299202606) (lf 909815090625691680) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 116559776374868))) (node (node (node (lf 11074084997) (lf 1035945571099918422) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 1053959972629332054) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 52232775721031) (lf 882780298453483528) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783967) (lf 8781623061066245931070) (lf 17114783967) (lf 17114783967))) (node (node (lf 1187857) (lf 1116978479696379928) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1117012566838542426) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 972878683977744396) (lf 122060489244826) (lf 122060489244826)) (lf 3424567)) (node (node (lf 88520954929289) (lf 125356406440036) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377247941) (lf 9150593986731289870426) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 999900282413105174) (lf 125909249589412) (lf 125909249589412)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 1053959972092461142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936861435992506508) (lf 828744803935240200) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452463) (lf 909828290939273254) (lf 140203773452463) (lf 140203773452463)) (lf 112162266767436))) (node (node (node (lf 9731907717) (lf 1080983764853276683) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 1144037462735044704) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568621101206) (lf 8781623031379431981064) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162371) (lf 8191327260602071187536) (lf 3162371) (lf 3162371))) (node (node (lf 11879456905) (lf 837769596450029592) (lf 11879456905) (lf 11879456905)) (node (lf 136901614297269) (lf 9150593979034708475980) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245099727) (lf 972859988789870612) (lf 122610245099727) (lf 122610245099727)) (lf 3375437)) (node (node (lf 1269787) (lf 1117015863360159840) (lf 1269787) (lf 1269787)) (node (lf 5973270597) (lf 9150666047623862812768) (lf 5973270597) (lf 5973270597)) (node (lf 8121016421) (lf 828753601236353050) (lf 8121016421) (lf 8121016421)) (lf 98966248153112)) (node (node (lf 125905692565637) (lf 1144039661221429348) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 6493974564656153624584) (lf 16040730831) (lf 16040730831)) (node (lf 132507124760752) (lf 7969876238833885413418) (lf 132507124760752) (lf 132507124760752)) (lf 136351522422795)))) (node (node (node (node (lf 548883) (lf 131953878720624) (lf 548883) (lf 548883)) (node (lf 12416508069) (lf 116560716267604) (lf 12416508069) (lf 12416508069)) (node (lf 1080987069898670224) (lf 8191102041038283653128) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800663) (lf 936856486981271620) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293082253) (lf 1035953267681312868) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 1035930181091246134) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 6272586616372495335436) (lf 66526963769369) (lf 66526963769369)) (lf 3326223)) (node (node (lf 1237015) (lf 8265123213309972791320) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 8855473099850629562452) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321425) (lf 130854232637460) (lf 15101321425) (lf 15101321425)) (lf 3375457)) (node (node (lf 6375612447) (lf 102266796605494) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 5534653800828964536328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 855785095008075808) (lf 130857656139978) (lf 130857656139978)) (lf 116558702633044))) (node (node (node (lf 1597587) (lf 963886874261880843) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 981901279079645268) (lf 96218878664867) (lf 96218878664867)) (node (lf 8043744303020015894674) (lf 882806691161735176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161176) (lf 7674728344649111994430) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647215) (lf 1117021359777448042) (lf 647215) (lf 647215)) (node (lf 101716973740197) (lf 9371972910223507357750) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454554264) (lf 765688907164893196) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211553)) (node (node (lf 1253401) (lf 12483657884) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 9150593984532266614870) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7969714098252183502870) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 2617548835) (lf 1080976072298594380) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 101164196724744) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 7674755349754201849888) (lf 132507192090799) (lf 132507192090799)) (lf 126455380754443))) (node (node (node (lf 13221798021) (lf 1117010364661170262) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1008926175378800730) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 8191237149027105013768) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114587327) (lf 1071964470836248644) (lf 17114587327) (lf 17114587327))) (node (node (lf 5435957261) (lf 981879286968041496) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 1144037463137697888) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 909804095509413900) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 119307280507017) (lf 136351522717816) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026937276964839618) (lf 9371981937213971415130) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449927719) (lf 7969849206241004863510) (lf 7449927719) (lf 7449927719)) (lf 3416479)) (node (node (lf 11611185315) (lf 1026940573351444570) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 7674521149379438624776) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 1071957877524906022) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 119858847760395))) (node (node (node (lf 1138699) (lf 1144034160575987723) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1117018063994028132) (lf 11879702699) (lf 11879702699)) (node (lf 5973401685) (lf 738667307118788620) (lf 5973401685) (lf 5973401685)) (lf 3318163)) (node (node (lf 14027202705) (lf 1008908581313708056) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 9150666036628746534988) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479638) (lf 936836688792256532) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3375445)) (node (node (lf 120407060603027) (lf 1144039660147687524) (lf 120407060603027) (lf 120407060603027)) (node (lf 663623) (lf 8855473108646722584676) (lf 663623) (lf 663623)) (node (lf 991335) (lf 101165405093914) (lf 991335) (lf 991335)) (lf 954846692946640920)) (node (node (lf 30239724199971) (lf 1144042959756312682) (lf 30239724199971) (lf 30239724199971)) (node (lf 1071978771065200842) (lf 720650711867850760) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 811091) (lf 101166881488944) (lf 811091) (lf 811091)) (lf 954863185621057590)))) (node (node (node (node (lf 1138821) (lf 963882479503720524) (lf 1138821) (lf 1138821)) (node (lf 12416508041) (lf 125356809289828) (lf 12416508041) (lf 12416508041)) (node (lf 6107603027) (lf 7453250292487068925960) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 111063023042630) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479093893) (lf 1080989264223535204) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 8265096208204882935862) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441764505) (lf 7674539165976971395084) (lf 119311441764505) (lf 119311441764505)) (lf 3162391)) (node (node (lf 84023517546404981246148614) (lf 9150593950447406153752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139650796044470) (lf 9371999948313946046548) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709622460577) (lf 111055641034772) (lf 123709622460577) (lf 123709622460577)) (lf 3514795)) (node (node (lf 6375596055) (lf 1116992774689718326) (lf 6375596055) (lf 6375596055)) (node (lf 129206509478091) (lf 6493884492663606050824) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 972878685319921696) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 123155772432480))) (node (node (node (lf 1409359877) (lf 1080980466318344203) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 1053958873117704276) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531272257522515988) (lf 972878683709308936) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16711884985) (lf 936853181466984510) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433745) (lf 1144050654123114616) (lf 1433745) (lf 1433745)) (node (lf 12148162724) (lf 1117004870257147980) (lf 12148162724) (lf 12148162724)) (node (lf 1558297154224275482) (lf 8781415867995595816972) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943)) (node (node (lf 18143619768329) (lf 139649520730238) (lf 18143619768329) (lf 18143619768329)) (node (lf 5167947843) (lf 9371981935014948159574) (lf 5167947843) (lf 5167947843)) (node (lf 8634112179769926238370) (lf 747680006213517334) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391859)) (node (node (lf 11476967587) (lf 1008922876307046484) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920104516) (lf 936823494652624904) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735759) (lf 936849888569327652) (lf 140203907735759) (lf 140203907735759)) (lf 136350985707640))) (node (node (node (lf 188423) (lf 1008926169741606923) (lf 188423) (lf 188423)) (node (lf 96768634470540) (lf 1080983769416859738) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311441748119) (lf 999873890375745544) (lf 119311441748119) (lf 119311441748119)) (node (lf 1148553160883421374) (lf 999913472794427462) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3288604689) (lf 1116987275789402136) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 1117019163908309094) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 7674755338759085572108) (lf 69825498701903) (lf 69825498701903)) (lf 3260743)) (node (node (lf 119309428072601) (lf 136351925371000) (lf 119309428072601) (lf 119309428072601)) (node (lf 8412670172895966150788) (lf 8855464099248444571744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 972859988790263830) (lf 135805726941351) (lf 135805726941351)) (lf 3441023)) (node (node (lf 125906229436579) (lf 1117012565899018330) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 6125012661583527231496) (lf 5302214727) (lf 5302214727)) (node (lf 7584211025) (lf 882796791127900198) (lf 7584211025) (lf 7584211025)) (lf 125356405981195))) (node (node (node (lf 614411) (lf 1026943869671735392) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1117019163505655910) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 101164465160204) (lf 53332287348761) (lf 53332287348761)) (lf 3178761)) (node (node (lf 1812111379) (lf 8855355973274968883224) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424628740248) (lf 8265105231896812109908) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1843297) (lf 101166210138132) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 981870491076804746) (lf 12483723436) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 581641) (lf 9371999957110039068772) (lf 581641) (lf 581641)) (node (lf 991345) (lf 7674701303260138422298) (lf 991345) (lf 991345)) (lf 1026904286984699928)) (node (node (lf 10847144912192639614982) (lf 102266796671030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7583965261) (lf 8191075019440519381000) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 7969849220534656024624) (lf 2023635) (lf 2023635)) (lf 1026920777309929483)))) (node (node (node (node (lf 1138823) (lf 1026932874555457612) (lf 1138823) (lf 1138823)) (node (lf 12416589961) (lf 139650460450942) (lf 12416589961) (lf 12416589961)) (node (lf 14698586323) (lf 828759097586614280) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 130854232637510) (lf 16712130743) (lf 16712130743))) (node (node (lf 7526974222789667537028) (lf 1053968765970890854) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 9371909859828724056118) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 7453205258689818394636) (lf 136904298930389) (lf 136904298930389)) (lf 3293463)) (node (node (lf 118207768879251) (lf 9150611964845915668504) (lf 118207768879251) (lf 118207768879251)) (node (lf 516129) (lf 8412697199984778100822) (lf 516129) (lf 516129)) (node (lf 6913040483) (lf 130849266253844) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 10625756950164884619280) (lf 131953878990960) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129206509461699) (lf 7453115184498247565320) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 7969849211738563002400) (lf 69826572574823) (lf 69826572574823)) (lf 128653330571370))) (node (node (node (lf 2483134469) (lf 1008923973335646294) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 981902378591273046) (lf 129205167022243) (lf 129205167022243)) (node (lf 14497259730) (lf 855758700689211400) (lf 14497259730) (lf 14497259730)) (node (lf 1720444884563640414) (lf 7969930293024530235454) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433735) (lf 963856092365504536) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 1144030866067931220) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 882806691430170636) (lf 122610245066907) (lf 122610245066907)) (lf 3178801)) (node (node (lf 48930482233365) (lf 116560313417812) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042086981) (lf 9372062999808240975958) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 882806692101259286) (lf 125909316706469) (lf 125909316706469)) (lf 3375481)) (node (node (lf 12013854883) (lf 1117009267364134996) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 5682272789415183171592) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994799) (lf 828759099599880230) (lf 131407411994799) (lf 131407411994799)) (lf 12483723275))) (node (node (node (lf 1237127) (lf 1026940571136852058) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 1035951071677956192) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568621101266) (lf 8191264170624869285896) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2040049) (lf 7969930299621600002122) (lf 2040049) (lf 2040049))) (node (node (lf 10805715085) (lf 1026919681288339480) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1144050657277231224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424395685918) (lf 720658405899026452) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195211)) (node (node (lf 972878685320454294) (lf 1008923974744932438) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 6912860231) (lf 9150621011627589025888) (lf 6912860231) (lf 6912860231)) (node (lf 135255434215590) (lf 8191291199919214952470) (lf 135255434215590) (lf 135255434215590)) (lf 117656804573195)) (node (node (lf 12148056197) (lf 1117015864433901664) (lf 12148056197) (lf 12148056197)) (node (lf 7449731143) (lf 693629114103578632) (lf 7449731143) (lf 7449731143)) (node (lf 16175194321) (lf 8191327237512327004198) (lf 16175194321) (lf 16175194321)) (lf 128654941184106))) (node (node (node (lf 1663115) (lf 1080987064931844192) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1144042960293183594) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 909804095509004300) (lf 6510288981) (lf 6510288981)) (lf 3195149)) (node (node (lf 12013723795) (lf 9150539907251877609496) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 9371909876321398472788) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 96761721258004) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)) (node (node (lf 87971467575436) (lf 119858848432218) (lf 87971467575436) (lf 87971467575436)) (node (lf 5973254153) (lf 9150639029324633423974) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098538) (lf 828752502127362080) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116976279532273688)) (node (node (lf 15503515811) (lf 981884786405228598) (lf 15503515811) (lf 15503515811)) (node (lf 132505178595533) (lf 7969732104954111623176) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 8781623053369664536624) (lf 1728691) (lf 1728691)) (lf 112162668904459))))) (node (node (node (node (node (lf 286731) (lf 126456320278539) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 1080963978207559734) (lf 127005875364007) (lf 127005875364007)) (node (lf 1008921229322190992) (lf 7453232278088559411208) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 999903583229689918) (lf 8121147479) (lf 8121147479))) (node (node (lf 1207006482449645572) (lf 1144037459715145824) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879702701) (lf 963872587053187126) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 6272568601973985820684) (lf 66526426865689) (lf 66526426865689)) (lf 3244303)) (node (node (lf 1243006692703223812) (lf 8855401009271242670104) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 855786745484361882) (lf 9150611997831264501844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025179345) (lf 114361557975060) (lf 123710025179345) (lf 123710025179345)) (lf 3277151)) (node (node (lf 2214846491) (lf 131953476337776) (lf 2214846491) (lf 2214846491)) (node (lf 729097) (lf 9372063010803357253738) (lf 729097) (lf 729097)) (node (lf 131407411962027) (lf 792721500045443104) (lf 131407411962027) (lf 131407411962027)) (lf 12483526663))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 101166882275464) (lf 1117004869854494796) (lf 101166882275464) (lf 101166882275464)) (node (lf 14430134419) (lf 7674638242969750470664) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 999917876880851032) (lf 16577781943) (lf 16577781943))) (node (node (lf 253963) (lf 1144040758518464614) (lf 253963) (lf 253963)) (node (lf 12550824099) (lf 9150593966940080570422) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905638552) (lf 828755799320117260) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244315)) (node (node (lf 7896026202252887867526) (lf 9372026936926361485336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13624713411) (lf 8486511197877514797142) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7010483406417541988374) (lf 15369789635) (lf 15369789635)) (lf 3506539)) (node (node (lf 123156108116120) (lf 1008918478260535372) (lf 123156108116120) (lf 123156108116120)) (node (lf 8634058124478226456714) (lf 693629111150739464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090855) (lf 936836688792567840) (lf 132507192090855) (lf 132507192090855)) (lf 119858311290970))) (node (node (node (lf 13221568645) (lf 1053959967663112203) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1080981570393604182) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 52232775720983) (lf 7453367386077380771848) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783935) (lf 909834881834991684) (lf 17114783935) (lf 17114783935))) (node (node (lf 1140957193) (lf 98967590469656) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1026943872825852000) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 999900281742016524) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 101715631349911) (lf 126455918067814) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111747289221) (lf 8855464095949909688410) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369535652) (lf 1071957876451164182) (lf 15369535652) (lf 15369535652)) (lf 3539321)) (node (node (lf 1351717) (lf 1080981569856733270) (lf 1351717) (lf 1351717)) (node (lf 114362968260748) (lf 7231799291609604079624) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372026984762366017742) (lf 936849888703545382) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 116560312827915))) (node (node (node (lf 10268778629) (lf 1080983766665396314) (lf 10268778629) (lf 10268778629)) (node (lf 7449468971) (lf 1035953270701211748) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951382) (lf 675616911396077580) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 8781623070961850581072) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 8412535036313332006936) (lf 14026940553) (lf 14026940553)) (node (lf 12416639129) (lf 9371954907919625748556) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612375) (lf 101165807435796) (lf 140202699612375) (lf 140202699612375)) (lf 3391821)) (node (node (lf 1270031589404983306) (lf 1035953269090599012) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 581701) (lf 9372026976508780085344) (lf 581701) (lf 581701)) (node (lf 843877) (lf 7674611231267590848538) (lf 843877) (lf 843877)) (lf 98966248185880)) (node (node (lf 125906229436549) (lf 1080990365949755494) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972619) (lf 828750301493461000) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 972870983906541610) (lf 974947) (lf 974947)) (lf 136351522578552)))) (node (node (node (node (lf 548899) (lf 136351925231736) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 117660227895382) (lf 11208532105) (lf 11208532105)) (node (lf 1080987069898653840) (lf 8781397851398063046664) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800631) (lf 972885284000301124) (lf 8523800631) (lf 8523800631))) (node (node (lf 112710479126669) (lf 1035953267949748324) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 1116994974384062518) (lf 16174686381) (lf 16174686381)) (node (lf 8120901657) (lf 7231817308207136849932) (lf 8120901657) (lf 8120901657)) (lf 3178773)) (node (node (lf 47832447000599) (lf 9150566928849641881624) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551866551) (lf 9150621005030519259220) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025113761) (lf 936853181466918932) (lf 123710025113761) (lf 123710025113761)) (lf 3408225)) (node (node (lf 2080595991) (lf 963870387358842934) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 5903588682303826657288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 882806692772347936) (lf 130857656139946) (lf 130857656139946)) (lf 117658214260822))) (node (node (node (lf 1597603) (lf 1008922873824018516) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 1008922876843917396) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 101164197134344) (lf 1744981) (lf 1744981)) (node (lf 16712130777) (lf 7969876249829001691198) (lf 16712130777) (lf 16712130777))) (node (node (lf 81605370723245044590002182) (lf 1117024658312331376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101167217918116) (lf 9371981917422762115126) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794139) (lf 7453250294686092181516) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 18143619768341) (lf 125355869569124) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235375299) (lf 8855464093750886432854) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 8191075027137100775446) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 2885984291) (lf 1117004869317623884) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 882780298318872584) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 8781587015776552484896) (lf 140203907735783) (lf 140203907735783)) (lf 128654404313194))) (node (node (node (lf 882795696314450053) (lf 1144031962157006934) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318390243469) (lf 1026940573888315482) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 909801896486158344) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 7969930296323065118788) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214731785) (lf 1008900884732313624) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 1080989267377651812) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 972854491232124940) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 119309428007063) (lf 139650057601150) (lf 119309428007063) (lf 119309428007063)) (node (lf 954875284410613892) (lf 9150666044325327929434) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6912794663) (lf 8191210135125922136086) (lf 6912794663) (lf 6912794663)) (lf 3359103)) (node (node (lf 12148056227) (lf 1035947772606201946) (lf 12148056227) (lf 12148056227)) (node (lf 5436465223) (lf 7969669054559328321544) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 855775193363628070) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 119858848161882))) (node (node (node (lf 106507) (lf 1144034161448697946) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1144039661758300260) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 747674506507747340) (lf 48934106603545) (lf 48934106603545)) (lf 3449251)) (node (node (lf 7674638256168252833928) (lf 1116994972370796568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 9372026965513663807564) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479630) (lf 972865486348091412) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391829)) (node (node (lf 120409073885339) (lf 1080990364876013670) (lf 120409073885339) (lf 120409073885339)) (node (lf 5436399625) (lf 9150621013826612281444) (lf 5436399625) (lf 5436399625)) (node (lf 8121098341) (lf 936849887898239002) (lf 8121098341) (lf 8121098341)) (lf 963853892201398296)) (node (node (lf 56628540137507) (lf 1117024660526923888) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712209) (lf 7453205256490795139080) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 936849889374634032) (lf 679987) (lf 679987)) (lf 963870384875814966)))) (node (node (node (node (lf 1204357) (lf 981896874993221643) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 126456320917606) (lf 12416589989) (lf 12416589989)) (node (lf 6107619411) (lf 7674611221371986198536) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 114361557975110) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835717) (lf 1117018061242564708) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 8412670160794827784246) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 8781343810401557757964) (lf 136904298930391) (lf 136904298930391)) (lf 3211543)) (node (node (lf 84023517546408279848181766) (lf 9371954879332323426328) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139650796044462) (lf 9150666041026793046100) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272225) (lf 114354578571284) (lf 15101272225) (lf 15101272225)) (lf 3375461)) (node (node (lf 6375858207) (lf 125356809224292) (lf 6375858207) (lf 6375858207)) (node (lf 120410282221763) (lf 828739306377019400) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 999900283084193824) (lf 1957999) (lf 1957999)) (lf 125354795688036))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 1080980470881976404) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522401300) (lf 999900281473581064) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708208312) (lf 972881979022819390) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695889) (lf 94568470216728) (lf 1695889) (lf 1695889)) (node (lf 12349513892) (lf 1144026468021420108) (lf 12349513892) (lf 12349513892)) (node (lf 1558297154224209946) (lf 7010555458514021908492) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260711)) (node (node (lf 48930482233367) (lf 100067639001142) (lf 48930482233367) (lf 48930482233367)) (node (lf 5704884293) (lf 8855491115348650704982) (lf 5704884293) (lf 5704884293)) (node (lf 1876069) (lf 8191102048734865047574) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 12013838499) (lf 1026937274816561236) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104460) (lf 972852292208459784) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203907735727) (lf 972878685588357156) (lf 140203907735727) (lf 140203907735727)) (lf 139649520484363))) (node (node (node (lf 319495) (lf 1008926172627337306) (lf 319495) (lf 319495)) (node (lf 95119165653132) (lf 1117012566435889242) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804653084887) (lf 1071931485487415304) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089209) (lf 999917870841004102) (lf 2089209) (lf 2089209))) (node (node (lf 5436088337) (lf 1144008873553674264) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1144040761672581222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701855) (lf 8191264172823892541452) (lf 69825498701855) (lf 69825498701855)) (lf 3293511)) (node (node (lf 119309428007049) (lf 139650460254334) (lf 119309428007049) (lf 119309428007049)) (node (lf 1026937276964839556) (lf 9371972933313251541088) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135255904018658) (lf 999881586957139990) (lf 135255904018658) (lf 135255904018658)) (lf 3473791)) (node (node (lf 12148121765) (lf 1144034163663290458) (lf 12148121765) (lf 12148121765)) (node (lf 6375989323) (lf 6272586614173472079880) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 972868784883286054) (lf 7584210993) (lf 7584210993)) (lf 125356406300772))) (node (node (node (lf 1155211) (lf 1035951068658057312) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1144040761269928038) (lf 12819226795) (lf 12819226795)) (node (lf 8120901719) (lf 855760899175251980) (lf 8120901719) (lf 8120901719)) (lf 3211529)) (node (node (lf 1812127763) (lf 9150503878454858579992) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 8412679184486756958292) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 91264163037204) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 981886983818403978) (lf 112162267037772) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 663621) (lf 9150666049822886068324) (lf 663621) (lf 663621)) (node (lf 1925227) (lf 7674755346455666966554) (lf 1925227) (lf 1925227)) (lf 1026904287253135384)) (node (node (lf 10847144912193109417990) (lf 918834391621926966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192781) (lf 8781370829800298774536) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 972874282441424944) (lf 2023603) (lf 2023603)) (lf 1035927978913873974)))) (node (node (node (node (lf 1204359) (lf 1035940073810214988) (lf 1204359) (lf 1204359)) (node (lf 828759099600830600) (lf 954875283268862028) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916739) (lf 7010555456314998652936) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 936859785516154954) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046280383705464964) (lf 1080990363735162982) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 8265123229802647207990) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493337) (lf 6272640659568023879692) (lf 123709622493337) (lf 123709622493337)) (lf 3326231)) (node (node (lf 118209782161559) (lf 9371972893730832941080) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259873) (lf 8486484176279750525014) (lf 4228259873) (lf 4228259873)) (node (lf 7181475939) (lf 972891874627551252) (lf 7181475939) (lf 7181475939)) (lf 3359083)) (node (node (lf 88521223381137) (lf 136351925502072) (lf 88521223381137) (lf 88521223381137)) (node (lf 129207314800843) (lf 7674476113383164837896) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324327) (lf 8191210140623480274976) (lf 69826438324327) (lf 69826438324327)) (lf 131951865454704))) (node (node (node (lf 2483200005) (lf 1008923970718318603) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 1008923976355545174) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295908548) (lf 7674701293364533772296) (lf 14295908548) (lf 14295908548)) (node (lf 1720444884563640382) (lf 8191291221909447508030) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695879) (lf 1026906487148806168) (lf 1695879) (lf 1695879)) (node (lf 11437260579116744491030) (lf 1080981570796257366) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 101164465569804) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 48929945329673) (lf 117659825045590) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289283) (lf 8412724223781565628506) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369781444) (lf 101165136658454) (lf 15369781444) (lf 15369781444)) (lf 3408249)) (node (node (lf 15235080355) (lf 1144030865128407124) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 5903633718300100444168) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485263) (lf 855785095410728998) (lf 140203773485263) (lf 140203773485263)) (lf 12483723403))) (node (node (node (lf 1368199) (lf 1035947770391609434) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1053965470187470944) (lf 3288719399) (lf 3288719399)) (node (lf 999917878962176150) (lf 7969930263337716285448) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2040033) (lf 8191291228506517274698) (lf 2040033) (lf 2040033))) (node (node (lf 11879456909) (lf 1035926880543096856) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 9150539935839179931724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195735) (lf 101165136265236) (lf 123710025195735) (lf 123710025195735)) (lf 3244363)) (node (node (lf 972878684850667656) (lf 1026943870812586080) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 6912925767) (lf 9371981940512506298464) (lf 6912925767) (lf 6912925767)) (node (lf 135255904018598) (lf 8191327228716233981974) (lf 135255904018598) (lf 135255904018598)) (lf 123154362793995)) (node (node (lf 15369412773) (lf 1035953270164340836) (lf 15369412773) (lf 15369412773)) (node (lf 7449862223) (lf 7453178234893030866952) (lf 7449862223) (lf 7449862223)) (node (lf 16175194289) (lf 8781650069469870669862) (lf 16175194289) (lf 16175194289)) (lf 131953475846155))) (node (node (node (lf 1155085) (lf 1080987063388209163) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1117024661063794800) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 936825693675880460) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)) (node (node (lf 14161207443) (lf 9371900836136794882072) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 8412724220483030745172) (lf 104466155454634) (lf 104466155454634)) (node (lf 1585320401457315920) (lf 936845484885409812) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 10738704538) (lf 123157383315552) (lf 10738704538) (lf 10738704538)) (node (lf 565257) (lf 9150666050922397696102) (lf 565257) (lf 565257)) (node (lf 1630363545428901930) (lf 738678304516898848) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1143997877296545816)) (node (node (lf 12282355879) (lf 1008906384169500726) (lf 12282355879) (lf 12282355879)) (node (lf 132506252353741) (lf 6272640657369000624136) (lf 132506252353741) (lf 132506252353741)) (node (lf 135255098540210) (lf 882809992917844030) (lf 135255098540210) (lf 135255098540210)) (lf 117660227125259))))))
set_option maxRecDepth 524288 in
private def p28856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x674041867d0d593d9e39c83529ebf0fac7af42d185a20b2c2ff4e9784fe3a5a7b2c5250b253d8e349867e9ec314ac2ae4f079e0e06727afc6531eb11d0e34986990e853d7629e85fe9eb700bc1a84f1589f2111c0ce8f1502253d6613f85ce9eaf044c79181689eab11640944f3f8b26149429981e89e4f06e40f44eff808a01aa77ac7370b213b8e13f864b062d1d4601580fd056207a23a6c27f01851d2e37d85f08cf319e4031474981c20f0404f4743821211b4089473b9dd2018a39cc32b065217fa39bc27f0c960c62399c71309fd0b76075840685ab0b542fb82dc8e63015c77140af80ae02ba397c0c91dfd1cb61eb8ef48e4b062479f471583123c9a042c06f0109018e029806282cf01c40b341f180ae07c2043c06f010d05a60388168810301bc040438f80ea0e3a1b0c05906c107d602b81f483f3015c0fc41f780ae07da08cc0550231044e02a8112822b015408a411780aa045a088c05502210e3603a838c810701bc04146f98e861cda373c7430df11b6e3a686e680231cec00846938e761a4a341c7490d0519963a486648d9f1d2436d46cd8d9e1b32389c7150e251c1638a87048df71c5437d46f58e2a1bd2375c7150dd51c7e39987248dd31ccc374471b8e661c6a385c7510e3d1b1e36387308e131b1c38547078e121cba358c72d0e0d199e3a586668cd31d2c35845f18e7217c2008c6690021199e33380108ccb19940084ee180ae3b827a5c1871e953ab603d8eac9d5f01ec75743a380fa0e8a04fc077013d0e9603e83a4875301f41d4420980be0822123c07b048d08fe03d823e848301ec1204e7f80f639fa122c07b0489048e02e812282530174094412b80ba04aa04ec0770139026e03b809a824f0174093412580ba0492738c0791ce105d603c817482e701e40b94f53808e3a42735c05f1cd53d4613f8f0c9e9f01740a381229e9b149c1984f4b80e203d40b34f498a6200c2780c0d11e013b76021805b1db93d1e075840c9e8b13bc2788f43884613227a0c0eb08111b8e26989c08d731b1c37146a38e921a8a335c0110cd61ae279fc0f3025e044279ec0791e653cee016801706a53ce608d8104848701ec1214e85808e3a1279bc2790ba107ce02b81f29e6b038c035c05b00d53cce07683e301853cc618589509ddb0a2c06140af9dda02ba770c2651dc13cbe36886dd8e961b72796c07b04da030a1d3c07d074d3cae14880c29ddf02bc7778112875701f41d54f2980be09bc061408580660212346c68d015d3c9e029813502251a0e34180ae9dc73b8c0f947358e9a1cd42f8403780a600dc0314f2589f620fa76fc0531dbd3bb677681f69e471a643534eeb80f63baa790c0c108193c7e0da82548db31b1c36c46858d0a02ba78ec6790cfd3c6e20b84cf09693c662678b569e2f09c418b4f158d321aba335c7090cd519c633886f4881f103c2804f138ea61bfe3a686fe8e831d0c3a0468b8d1602ba788c6fb0e2a1d62377c74d0ddd3c3e30684d30c811d3e3a8874f1da93c361f280c29e170fac2774ef981b63be2784c05d058e048a35ac73b0d693c1e35786798e7619e2780c0571e013c1602a80af1dde0462781c0eb0a2a06aa780c03500c519f63a5867c8d7b1af41424eed9dda1ad277bc0571ded3bfe0c38efd815e020c34187490cf53bee06582849df301dc021809a8d0f1a1c05746d38e761b4a77bc1b103e53bd6192844d06c13bce03e8ef187c2030a344c689015d1a6639d86989ddf1a64776c73b0d0d1a263448e9f02211a563a486949dbf018c0578edf0ce91aa639686a88d4b1d2c3524eeb836a091a0bbc07902ed1a6e34d872d0d6d3ba634a87490ce93b9e35686918e961a4274cc07d1d3119b633686b89dcb1d4c390c74d0e413b8e35c80af0cda1a2a0bcc07902f13b860d881f082f303ec0bc46bd815e1af476fc7490d053b7606d806a9db701e40bc41bf88d218b20dec1bd037e17fa76cc6f50c5a19c633887448ce719cc3a74ed7823e0b6a76ac6030c8119ce339873d0c593b4e308835f08a13b4614c82b09d9f0c5c766c0c109e13b2e301862c9d9306e40184ec78836124c21e4ec58c1e1902761c29b05e30bc41584ec189fe3afe377874d0e1d3af60cf817e9d77105c25a4eb98836125421e4eb785360ac239bc7370be11bc63a186f08d4319c435046fd8dda1b163a886fc8cdf1bf43a8873c858319bc36282c09d6b114437686f78ea21bda759c30106060a9c1204eb18bfe00ac01685349d5f09dc11f4ead84ea0902755c39b0785103e3a087430e21101620280b7081d3aa62368ea7882610ca752c017005a0d3a0dbc1b7036a0c12751c301060a01ec0da827704813a867508c5f06da314a750c38106e2314274fc72d0d353a7614d82ae9d3702ec05f8030837306dc0dc85fe9d330f9c1d54e8f80b603ac7474e9787d6030a74ac6190c6d3a4e26885029d23038c02d8e8f82a601aa746c0b303513a2e1f1840c9d1303a414a446584e6173a22fc4650bea117a741c07d064e3a0a743c3e309dd3a1602d80e700d53a0e1dd83e107453a060f381d50061090e13c82429cff06ec11f47198e9a1c6273ec38b097139ee081817e9cf318fc73bc73d1ceb1d443a74e738c0e11ec3164e71820605d2737c6090c5939b620f8421006139ae0dd8275041139a6267841709652b961fa83f915c9) (q (ReplayFast.packedGroup 6 0x1032309c6130c6a04b405f80b30cba06ac20687ec9bb3017402d8bd117ea04bc5dc48a580ba016c5e882bd18851fde61b8d450262342a3b2c7651bb2152c6ef47658a9e153472d46138eca0bcc30946f7a06e1c32309c49b0942195c23490fd2206184c37b87f68c27195c88190fd017e126c2788469017a386c18c8e07114a184c1af9100914b0c2c4525103817e02f402f86190aba157c32e8f9ca203213c41e884509fe1c3473a854b0c7943fe39986408ecb195c3b290fd0ed21dcc32b877f08d20c2c76287338e661d6287ec0bd00be017416a861d05b60a8418b476585de1d9287dc16f02fd43e61e0818499c704d409d8ce2a1ef017c2d7855ea1eb3b4c1a950f39da61dd2878cec1086543be3bc835f0edd43b602f805d05320b6a3f6c05d00b6350461981351b251bde3f887ef0dee1fb2769c05f0e97148c2ae46118c221d2c76946f788263b4c27f86f70e1943ae2c4858b0aad1cc612f8730a1d3091c873c2a1060143960d690e384d607ca870c0b7029206aa86fc5bb0a56155a86ec3bf064e0e8a86dc0f502d1436613180cb0d0d435e21290d5865e17fa0fcc26503f104660c98118a1a70e4c7d04f57831e03dc0978f568b0b0fa42c2832f0749434638f8702a19f017409280250185433620d90cb8c5217fa864c441083e0d42863c2e31da1430e21184668bd3134486185ed0bd243162bd8ee50c79430e26885e7216d43061cd83c88dd71bac38e50bf8a8214fc0269018a17b1494118858ea17718a422e50b9853e0ad285bc4d1096542d62cc85210af542ce04c82549ed701f403d8f6aa16330046e083691b8542be6dd8dc50af23732856c1d7056d42ae03e8077078d222e03e807b0be6164a437c07d00f2131a42bc88b10ae134c437488b899e136444550a780fa01ec7b280770052005485345f18be21bd421950a98c4213aa853c3530791429603b807b04a9428e0ed82508e0f0f642d287070d15428603e807707fe0f1a84fc38b0965427620a8434a13301f403c9098a1370e2c2c05099883a132284bc07700f6095a160c2c10ea942563a28e6ea12710341e3509189a212d2847c07d00f23d0a846c07700f206023c5c78b211701dc03c8182a1131be43aa50879dd20442842c04b013d420e08f90818836118a0e0c1c1038617fa83fc2a720fb17fc0e18304a0f71bfc3878500a0f3142c278507780ae06b4332507581ee3bba839c07507ae1a0a838c269032e1a1a837c0cb01aa2e3a836c0df0496027a835c60b0c7d41a607480c2a0cf09b41249065836a08fa3a7c74f0e79418e20a84b4a0c3017422f505f88463f8a82ec4911fe9416e28f853aa0b3414406180790609356632d83188bd73c4c25a42c39ab2153469a42bf857e17ac16150578cae0c6282ac0b50355059e0c780f702cd414e78e80809efb031c019850f1efa101a828c07b04ee030a827c0d100c541360808eda9ddf01547774f23831e059c7918112a097013401850498a5a189c2ff504781220952822c0fb0255410e17d82770625410617d8eaea07f13fc38786ef06ce10da81ec57d20770c2411582fe8bcf1c143ac87030e3e166c2bd85e70c7940e6248834e941f037c04f4a0d81320612317c5f705e2187430d86170bea0c5450e8a0f13ea0c2c32f8a130c5e18c421e8a0d08d6381281bce750c7940d628090338e261d62818c2ef056140be0eb82aea05b0bb4158502b88461312814c59b0c7d409e2fc853ea04b09dc18c50238926404a810c49d20253fa61f585ce86af3fa41dc434d869a006c1ab501f877a101280ec0e1013d406e02583bf20330c9c1a750178bf6151280ac4d10a01404e20e843ca0230a6c182500f867a0ee2806c41d087d402e0f182b4a0130a6c15a4fd381323f4a803c099200b05bc0c15003868a10fa800c11f1fff18a42334ffd8c520b627fdcfe91fdd3fe638f85809fef17e42a0853f009a0ca41a74ff5883610f27f9c3450a893fc611b83049fdf166c2bf4fed8a4a16327f5c39b09853fa638586e49fcf1bbc2698fe58e1e13fa7f1c16f09893f8629480309fbf134425b480784ee0c5a3ecc73f0c591eb640387d905360ad43d681d70fb13f760eb82b49fb7066c2824fd98a52149c0184fd787de13fa7eac47f08660ccc7e9c185079606641f785049fa310742614f2b85123caa2dbc5b70185068e0d180c29f9f077c1574fcd846e163a7e5c5250a813f2611b82fe9f8f1ba43814fc5846e3f0e14d82fe9f8309e47dfc1b504813ef603a806f076d3eee03a80731f613ee63a08722876f0fdc1db4fb79e363ed63808fb38e8218b27d8c51f0b013ebe20a84b89f5b015c36b86d30cda1a1c00381f29f5701d41ec86829f5301dc06e80c29f4f012c04e4f7581d63dd27d2c03b00aa032404087250d2a19ea7d1c52b0b193e862728f9f8846130a7cec52b0b993e6e2ff81b90062149c0f44f9985ce04aa7cbc193057a04427cac17302ee040c2614f938cd607ca7c8c09903013e3e2f0840c9e9314cc7a44f8d8a6a17fa7c5c27105293b8615e80f31dc21a6c0884f898e720d3a7c3c41b08753e1637c870109653e0e14c82ae9f03149429f4f7f8b5216427bec3ad01053dee063803300c53de606084069eef14642034f758a1e06a27b9c3171ee30c6415083049edf03940354f6d8b9e17347b5c52b0b253da62d580c28d5b) (ReplayFast.packedGroup 6 0x2fc059840d00a218d42f184ad094a33f409684432259449602d9125175944e65d68d0506de341a89bc5fd0bee119a89ad135185e0df4705513586e60d9461651338c0e18b2338c671086544c61c38d54a25f0e1c6fb4d59817a3562896c0d104be1a0c77786750002018a894c37106f63112841c05b21062ec41b88bb6a1070dd41c38d18a07f016c1ba8ea09def0dfc1c38e4a9a37221c5dcc37508ad221e02d8ea084cb099477b48718c52420a419c2b906311c1e1b38c2c8abf19644434457870a0e1c72943d980b6115c5d883d9070a345a1ecc45707b2016c5d88d1b017e02cc1c38d190a0e184c441840d0ada15cc43b887121ee0fec278445786ea115c32f861288af115c02d805f17562ee41ec855f0e0e220c2a7857310ee0fec438470780ba016c383849902b5157e02d855f06d62ed42868773091e220a2afc05b176e142402d8bb72252157a22bc05b1772115c41986131abe12ac5db483380b601745d2870717521d7c5db85070abd1d7e09b84490edd1c1e285850f176e0dac5da445780b62ee402e8ba5175a0f6422b8ba902aa2edc1b58449176a143c41e445780b62ee402e819902b6142402d8bb907b202fc309875f107a13c427584a506be107443b843f08ae157e8848bb488af18e402e805b174a062402f8bab017e02cc028840d080e174c2d783bb07822eec5d98b8b04d6032438343d9817e02cc02d84f503de0f64309903f176a2ee45db840d080e0eb48948457094a13ac20e843f07760d142af445780b62edc02f8bab17722ec40118013092a115c1b3854f175e0d4c7698832a2571b543698e9f0d0e00140895129817e02cc20383ad081a016c25684ab0832106c21f83bb0abf2ecc02d805f17562ec42af91138a9e2234450503f89ea184c05f805d08d2122423e8471106e212c22f9113202613ba624c367189120ce81f8832a1e71df4316856d0c021de42b990f2a24f148c2a0488d8ada15cc4464f2f8bf217cc231472f80e21cba77ecfab0ce934de3128d369a3b177420643d986ea0f622afc32507aa02fc2a490f709e213bc22184af1e5e0d821ecd12503de02fc0598d17081a101c1c3837f075a346468983bb0782345463d8033018e0f642ee8d1c87b301d402e8ce100be33dc028826b07b2446467581891df9156e2af85f30ab544660599118a24b0dd46825121870e0dd470c511b86fe3d5e1ba8e0a8ec30da4706468d8bc6089a0f7c36d00b607bc308c385185d169605981aa8b470174694813119d507be1c281ee8833106c80143fb8c4a3b4a1f8c6030c790aee1cd858c83df184c0f78469091211f4238884b1fea20da0f7c3f907e60db402d8c550ec2017c602805d17920fc41fd8613017e01440118c53224204b40aa8bb117da03cc0c48f570886129427584f1095e107431c843f22361a2434386850d1a0aec15e86dd0d8e30f43298c570b4616942bb852103de184420c8011071a00ec6278b9b077e0e9288dc05f00b63014135826918ae194c61e4f5780b601745e4818901e6017c60280bf017a3bbc135826504d2315c6098c3d0ca613bc18b84af05f63d5c5ee476180b602fc03a80710ec2313c5ee84bf223544861b6805b01664484891c1ab17d94486309836d00b6314c256805d17920fcc1bb8c45176204bc3be876b223f15cc1a28774a23b02641e5511b8cb213ba87bc61f21ed44660aa81aa9e5f3cbc1c6507580e2063c1319074a22f0c941c651158aa216927a5c41508661bb43628f4b0969444e3108d36a2230af4344510f816604b40d58e5aa21b19642784f6381063d8c084475d9dde1d7424a875a9a5f441461746138c2634bc059812d03560e148409103025e4422885c05b06da30ba884c05b06da2ec2883c65305bd440e02e805b06da2f22840c05b06da2fb2697c613220634bc05f86570cba13c424d90809cb7017402d8e5aa20b0dbc1bc8e0aa207016c880c36d070a3152697cd2f0c26441402d8c6321db0dbc72b50818ee60fe43bd50579a5e0bcc8828e269a5f34bc02e805b05e6057a697cd2f0c36357a7cec61d05ca43b26eec61b1a6d229623e846d10791fbe02d8c650aa2314a309c7ef114a184c32b8ddc9a5f3e746af8d371a5d3e763b98d5f1a6e11f43b64ddd817e0174278910309dd357e6af8479091620f26afc77308e21dba69bc05d210134be242848b105d229605f861b22011fbe309805f1a6e377402e8d5f0fde229488380bd016634bc0d58db1026a0ba43b482bd20ae390a69bc6130fde34dc452805d06e6355a69bc7ef0c26229409c8d2f08e21dca697c2f3220d229602e805b18c62f442248c548fdf0174309845f220e02f441e86571a6e34bc7ce876f05d60c6445287ee9f3b02cc02d812d033606ac5fa4dd18aba3e742af4d2f80ba184c22f8657109e20f488380bd1ba234bc3b782eb06321fbc1858d4e9a5f02cc02e812d033606ac6974dd180ba184c22f9107107a02cc17981ab0ede066c09c8db09a6f017422f884f017a017c02d8ddd181a34dc09c876f05d60c643f7830b1ba1441e309805b220a30dc30991051c4e0dcc70d5105817e017432b84f109de186c881c42308c5440630b84f0a1fb30d409b8bc49cb7339c72d8bad00ba016c81bc12f1789396e02e8ce700b62f9a673cce7026a04ec66f4ce799ce04c46924ddf979a04bc5da47ed8cba))) (q (q (ReplayFast.packedGroup 6 0x44c219ac335006d21a601b80a31dee1e4c3b84837867611b472547938a2a44623b8c37f070a392233cc2170a81168e19a8457017e02cc28c85e3081910c622b83c11ded0cd628b9118806f028c1ec84311b221dc46c380370f2602fc0598387070a36a426e8da6806f017469480f300be360c2d1803500a2008c0098c9b00de031c33c867f01060eb410b8d7f006e06b433b86670d220cd40848da3105710bc1a746799936031c2d186788ee30f64218877101451e4e1c2837f1b4e0f046d1477180ba34a407985a300be360c78086770d2219f40688035021210bc1c28da70ee20dfc6d147718046004c1a783ad0782020c64d44318ee210c238ac4f5106d10c621880a307b2385c02e8d53031203cc09d80cf006a346c03188690cea19dc27a86950d221c540848443085e20aa3b8c38501451d0e41b8792886310c40c4805d031a355c05183d90a1a017409d80cf006a02fc0598407075a0dfc6a88063078219dc644867d0a2110c605183d9017e02cc2188407081a1d0c3b888a48cf300d433c48a5875a04ec067803500a2178c2ee837f00c619d433b867d0a2232e46698ccb04be0eec7d58ccc8ee302fc059840d080e0f041de813b019e00d402885dd0ee209ac1bf8e471dfa018a3a1c0bf0166101c05183d900be370c3a18ca307820dfc6ea474380ba017c69a80f3017e02cc20383ad0276033c01a85111ec619fc21786990e861c546eb8443105718d4252477186fe3932218c0a307b204ec0678035086219e4357443189ea028c1ec813b019e0672051c05b07b230bc3b880a318a610c45f6882b177613d402d805d17920624079812f02261a6435780d7033920ae02d805d17920f64617877108622fb40c480f3025e044c34c86af0d2e20ac62880d7033a20de27d81ee905702fc0598407075a1a4433e805b00ba2f245f6812f01e61e345cd83c1188a010408347a580e606c4333478d8076144606480828863016c0518c532232016c051851718a5028e23480a3090610c46118e8d0a22197c830884a8863028c217805b08623114241847d00ba2f24099878d030a11a43d284cd20c21dbc0d088a48f4b02cc02d8c550a2206ac82b88828f1b008c009834f00b60f041c08c508147016c02e8bc9026611a400f882b01462e6c3c68bdd02ea05ec41b478d905611a43d2878f1fea1e32611c05b00ba2f24099846902b61d8a3d2c05b00ba2f2409980f3031e044c34b86910d4a028c5cd8469017e04240b48041188a437462784b118aa1e9441bc15b0eda3fd43b747a5817e008c009851109d63fd41a780990f49028e01d805b00ba2f2407981090d1e1a4c34a867f0226028c040482b88d20174809882b08be133426f8613105f20bc24488368ee3016c6118c510ee20e046294c05807604223b8c05b0ee20f6402e8bc9180a04bc6704c05980a1dc42218d15093a1df433085750ef5345632f84a8980b0f6402d8c2f0ee2308c0aa8c5117da035c02e8bc9031213d4079805f180a01440ce86af0d321c947cb82b91ab230f2611c7710a26016c02e8bc918a6111c2868c5490a700ec3f8c0c91ec51dc63f880bf01661034203805b07b230bc3b8805d1792214c629815517da110c02f8c051a2a12941738c231abe315c2a688a117622232783c5f9087d357e3f880bf01663472611c0bd00be016c2ad90f70bc20c64611831f18793456179877097630d145d7d027087d1fc602d83d9185e1dc4179805b18a20f64617877100ba2f244298c5302aa2fb45d784fb1106017c02d8c0500ba2f2461780bd0aea21f42b6887705ce43dc18c87f1057a30f25d7c05b088602fc62a861303de13c4441857510fa15b487b887690a7111c23884770c26220a3b8c44300b601745e480b31abe314c25586130ee23144891812f09f61dca3b8c44300b6357c62984ab0c261334253805d179202fc059840722322fb40978773099e1dc420e84c3077610fa1ecc05b07b2214c5d8805b06ce2eba007c54f04be03547d683610012003c3984d13895a12ac67ec41b087d33de02d8ceb974e31141bb8c5099c3145c5f64c498a2e2fc25ddc51318a12ece02f86250ab92e9e1b68c4890a70dfc4294869826a3c1c031485386ea0f64689472d8ada15cc3bc87750d63148c29f455f8a2610321ecd0830abe0f641ba805b017e02cc8848bb509bb144c20343d987b2157c8418869174e33841ba844d032a13d41d683db017e02f402f805b00a22ed45d5885307760f041ff85150a9e2ecc5c58ba90e5a0c9406486d10daa1b4c36e86b10d0e0e3c26e826b0aee18e42e68bba99c3016c02e837517492e9e43483d90abe4494841837500b60eb41ed805f00ba014400f8bb5174a2eac1dd83c117660c942a7872d0da21b741c684af09622e9c0ba9119030921a61b6855e90a701bc03a8b8b077e2eca2afc55f1a2e016c1c28bb0909f01742fc85f308cd157e8418513224a420c1ec84cd017e02cc02e840d080e0eec6708d15032a0f5c67b8439098618d46758495109e20f442984d90abd213e84183d9099a449402e80bf0166101c6708195077634541eb8cf7081a10e4261863519d612541a2884f10b215cc434484f89a2133c32c884e99d70174670805b1762133488c84ab19d6119c09a86210ee21dcc268877e99ef02fc0598407078231ec037805d19c2017c67b805b1762) (ReplayFast.packedGroup 6 0xc940c480c9015a0eb41a7842f093e128408486710d1e1a5433281ed0e491c1e33c833302aa04b43ad83ad068a157c01d846901e6017c02d871517c6301c06487068e2b00ec03f805b00a202b45f28bef20de097c1ea83250a2206545fa85070c26129422184570da21c52288c051007601bc07984570ec502b601d806f01e6062406480ad0a2119e60aa812d01e602fc02f805b00a219e4434875b173a2e3c5c883ad00ea0f5419281890abe2e5406a825f0fde1d8c221844d0dba2e8c1c685070d4712bc275455f8bc6157a33cc155025a03cc02f805b18b230245f88b9f07aa0c940c486a3184e19e4089869f0db21c562a783608cf3055402d8bf10312017c604812d0026110c2268c610a12184c33c84a5187e0d148368ee1182d1a8e0c4805b18b20f5403a805f181204b4079805101aa097c3f786890886113415c82bd18c230fc6ac8679817e193427841ef808210c41ae811102aa04b41ec80f3006e02fc059805f00b6008c009875f0e2a0d3c1d183a5085e127c24a81ef18122fc40c48679184e1a8c12f80d5173e02740bf84bf18c20f6c226875c8cf31c54009804100460d4405f83a50a4a19e408841ef806e1da440c8815089a07ba3b4c05f07e60fd441e887d06be21dc2d3855a8d4700ec25780f317e20624084868f0d2a1a8c051816918c212fc5f0471586ba01043af84310222055409683d901e600dc02f805b00a20eb41df876b0ed21c546048bf1031203243c680ad8cfe19f434c8763022602b41ac80108e2b0f6401d843106ba04440aa812d019a42040c487150d591da6218803700b61da23b5c05b00de1da61b68b9e8ebf0eec3ad404188620d740888155025a0f640798037017e02cc02f805b00a21d7c3b4876b00821e3c0c48513080e0eb41de8367180630845cc825f01aa1e3433e87628f1f016c3bdc36717d5010601b835d08621da43b5875f0222055409683d901e6017c02d805100821dec1ea836718062fac6108c3b04be062406a91108ef7016c3c74041806e0d7421887690ed61d7c0888155025a0f64079805f00b60144010877b17de301c6238c2503120c8c02080d504be1d8c352867d0cce1e940d68c1517f220bc820816717bd20be126808117391fbe0c480d51ddd1dee01b811106ba10c43b4876b0ebe055428983d5017e02cc20680bd00be016c1b38c0317d630842a7818901aa097c32c8833015d1dae3b5807500b61dec1de878f86ce311a3bdc0bf016613723b5c06f00b60d9c5cc47638d2e1d8c3424769886233da338c0f31dde1a0c221868f0ce11d8e1ad81128ebf10c41ae811119ee157c2f0805f0ab60bcc14782170a8e22343d9455f817e02cc2af475b817e02cc0118013080e127c1a747078a223d8c1ea83250cfe19ec34c86a30d9e028c7a5838c8ce3042421784a48a1f1054338435d88620d72286c7130a090d7601b903f07b20d7409980370892044428687070eb6143c0d090610f1d1d6e3ad883d09120bcc425475b80ba117c7fa84cd0c2620bc23e848311051c1e02e876f08be133428787068a1b04cc224805d00b6056c3b7845f099a1434383c7730c2612243be435d87b203cc01b805d00b61c1c3af8bf302b606243ad83cf06ba0d6c1ea8c5f0ef21dbc0898c5b1a6e1a5c611876d0cfa312c19b80410ed614441de8ba08eb71c1c02d83d900ba1d7c0ad8bf300be302c08880370eb60ae415e8c410ed20d9c6258869030a1d8a3b4c05b00ba056c5f98c5f0e2a35643b9475b8eb6062402d80f300a21da43bd868901ae032462f888717411dee02f805b1816097c1358c2918ca346c2f0877b05d215d43be475f806e40fc05f80b307b200dc383875f080e0eb4206805f00b6302c0798111114a2e8401d8b9b08862eec34b869d0cfa19b404180cb1852178463287ef042e43945fe4bbb80b6017c60580bd1f2e045462082b90cb20c625cdc05b006e02cc383875f017e22945d0840d173644346314b9b87b200ec079803701461a4634b8691020d1b2e38986ca914b016c443c86906ce312a3afc05b0a1e4184631844d0ede06843c7470780b60f64096812f17e6221c28c85a482230f6402d81110e0e1d7c098813318691d7e383803700ba016c5e283731a851c1e0888e5b0a2e443a088c05b086204448858c328d1b417424f876e8223016c21880370e0e016c02f80bf01661d7c346840c802300ec03780f303121444064867f0cf61a64008868303da04423afcb9b075a0f6402d843110d22e5c01d805d178a03cc4528be70ebe062428884430cfe1a6408948a5886200dc02e805b0a2a143c61a815f20c222925cdc431006e02fc059805d00b6008c0098407069e41743af85150a1e30d40af88a5986e11143b7475f80b601742188bc5006e05645f3875f0ede30d42268507186d21a605f80b30782168e2038661081110c61ba8036866b11343b740a3832a1134089403781460cd488d843101460f6402e83351a7e04c401b8035017e02cc1c28e170a2a101c1d683c1197e031c031867708af19f404144318146448419ac0370146168c19a912f066a21a401b83d90146229405f80b308623ddc22b48a5914a115c5dd8c23070e04c406880bf0166017c0288dd71ca2097c78086750cee19f47be8b9b1cad308e011801317930eec7419013069d2eee1c38cce9737065483948a580ba)) (q (ReplayFast.packedGroup 6 0x18fa417c07d0712196c32b830f127a25243c0803110fa250c4228945129a24dc28f882f1cdd211e2628233045e10ac1c9839700fa211c3c080c290fb0d24200c1e50a89004e0098939046605c41c9839700fa1e0443880310802024443e484781660244018840305220f2c02682588027211c0094b8f83b61512384c6030b3e148438485828027004c49c488783b6151a009c23302e2004c1c9839700fa2e3c20680b3110d2e3e1c9807d08061e044384887910e00c2446c33b20b5004e009888d00fa0f2c2608397171e2e545c84b999dd609625cac5f30fb3076c2a045ed8fb21bbc39084330bda16025c8c1c1048e02f4136803104b204047ae4b8f911a0d4a009c23302e20f2c1cb807d00260d243c0803080270f2c1c9839700fa0d4c009804d10ee21c25b7c8690ab522962388af8914306ec13a8246911b005c0b9488781da076412c487d8796013443bc28d04b1211e1cb8097108d21c611780c290d309e42e64847908e05c449c484b92963fbc4a7484780fa1e0401882331271211623f846b149120f67378a0a905f3ee42c04819831a3c52040c0d5010101460648050902b01bc86c47f180ae41c23d2c49510e11e662fd83008f2703d4602478f86ea2e9a3bfc3751ded17a62cd85e88efb03dc791477b807602023bcc30b1d891c9602a8724810b031c0424775892637723b6c2751cfd1d7e04e804b0ebd1d763ae876d013d1dce02481e88edf0c9c21f476d8032006c12080c107491dae0b784c68ed305bc3b1c4c50bfa0c123afc01b201a0ea23aec0b5016e090401783a48eb70fac13c80c28e8701d44238e6910c11cb60b785c88e530a8416b4715802e00b47fa83528e133ee431647078bf61572356c5fd05b51a7e14d83008d2b058c094468f87d209e42c485ca83f30fac32984ee836306c40fc468d89ce40aa33cc33d20b519ce2b8856b0aea2dba338cbb91d41199618282491d45143e019850e8bc306b413481f08b93107426245c78bfe1ce42afc52f00610c6e182831a8a2306ec756450f818e414c03141038206130476d450d87ce12fc27744e381f63c2223dc53107321632237c035209d10c60d9820887b3171c06085c886bb08dc12943358096026a088c46f08ea11ec58140ad808e01aa020c55121c500de01b8041015a0dd402e805b06e22f3a056c05d00b601040888037066a02b41ba9119177d02b601b83750082017402d80ad03320cd401b80bf016606143a18bcd081a016c02e805f178217742ad854f0f3102b602d804100ba00dc056805b00ba21a41b38bc6866b144c02e804100b610c4056d1031799010621883d9006e04441ae80ad008204bc19a44db82f6027219ac05b174e1e4c3bd4041815a01041ae803709b60cd467e84ad0c26138c266884e89c72ecc3bc853f0ace1dd219ac3350955136e056804106ba00dc02d84db0efa125c5d3876f0a0e11341b38c4c89b70104056872c83df105421940ad815a01041ae8111006e0f6405f80b300be016c26d81ef0262143431a84e30a1e2f8c5f8854f114222341a2840720ba141c422844d1bb1143e02f805b0f2630242a7911920ba142c422844d18c1138e098805f0ab602fc059805b09c6446468e8bf08a1b016c31a84ad09c7144c62441ef80820d7401b81ef09c612742498335866a184a271c11106ba07bc31984db015a0ccc0208469006e0174011801306a61db476990ef092e1dcc30984cd08ce104421986ef0e1e14120f7c0410046004c3be81ef06a6138c769850e89c701043be81ef06ba12a4312850e83df01043be84db015a0d7423481ef0ee643cc286874489b7136c1ec812f06ba11a402084e321e61d14389877d09ea12ac05684ff099a213c5d9850f8ada1de2271c35d0c6a044226dc3d9025e01041ae8111006e008c009877309b618cc24b849d21ea43ba26dc3d9025e01043b9818906660d7423480f3006e008c009877d03de0d4c254876d0886044c34f87090a22138c31683db0a1e136a288c6010c0a3b4c3bc44e380820d741ec812f0efa07bc254876d066611a401b805f0c5a1cfc39e86ef1cea138c3bf863d0b2e156c2a5877889c7017431084e308ce104421941ef83de010488f41ef80820d74234803700be008c009834f06a240e424e868d21de1df4226844f0ab63b4c2cb861f0efe07b6339863c815b0db401b405180761ab2020c03707b204441ae8431008207bc1b68155025a03cc02d80510046004c0f6835306a210bc24f84a1092a0eb405685110abe31645f88075064a178405280d5184e085c5fd854f007e06b47c945e1864a01d4079805b0bc2309c10b8bfb007e41dc34781088bc3062419283d500ea02fc02d805104be1fbc3b1844d0dba1784630455f825a05540f6802300260d4c24f84a1092a02b42888351075a03cc05f805b00a221a45ce8b8f00ea0f54192855f03122e5406a825f0fde1d8c22686dd17461786351838c8a23017c02d8c0910d22e42056c01300460d441d68353085e03cc02f805b007602b43f88be2815b00ec03f801300460d441d680bf0166016c02880ad17e22fbc20683d50ba619942f08be520de14440ca819317ea2fa427884570c72194c394911517ed178602f85e10ab6444a332c25f04d62f942f08bf683db055409680f300be016c0288023002619e4037803b0e0e31646048bf107aa) (ReplayFast.packedGroup 6 0xeaa6afc3e917f135660ba83049a533cac69481d304a5354e14782549aa30ef42f182549a6f01f4009839707261d8c0b88d1d8f023472694cf2b0062025c12a4d1d9e56094c12a8097039a00c268dc6210bfd34561f0840c997318642b04715927208b6116871518a23454119809917be01f46704bdf80fa0c9c65c4715845a2f7c38a4ce19cda10fa5efc23300fa314468a8e6d20051c5638a86610cbe33824a0c4d909651c564a48715045a08ac1c48943128a3ec44a0872717be24fa5cdce6d08791c56119807d045a314468a8e6d0e2a124c2488b9b19c1345600d8347012e309e1d583e107951c5603e843b068e0c9c38a803097372e6c119822f045a196432e8ccb087a309c255822f0466314403e876f00620aa4180810502360c62613cc51184d332e00d8347012e0eac1fe83ca984f01f421f832700620aa45f1831906012e6e119822d18a201f45cd8e6d087a332c613849d19c1309e6658c2719c3252c2ba894c984f08b44a48ccb0712195c6134ccb8cba400c5d3c94d0ae6251258ec4d316392e6e00b8174845b01f420e8397072613146658ba7199e02640b6868f045a2e6a669c6031f65333e20e84c5199624e2116c1b5045a096406180e91419332e1cb807d02de1e040b88233083a00c4347c347087d146e5c0856716f1004e009851b01321a3c6328c899db6060a632c02b005a091c06083aa98b71bfc7f2468f8a36004c3474c518046334a5f2c3090c812e8e14782588d1f08cc665868e962729e42ba8a7a8d1f08bc115838917461a3c5f28b1318b631446328ce098a3160428f8a6f1fde29aa589cc9b0712197c5898c5118ca160428f8a5b191229aa632c0990712333a628ca4f14aa29642cd8fef0e3e1d5c62389fd0ac63452623c60f061618fa5f2ca6914f22f945298a35082a29f464d83890cbe314452f84d1216e1c143ac87790ab6080c502468f974608ac1c48657188e1a3c38e8c5b0cb63194670ca31146e15bc51c4c658132338420a8d1b1402319452d4d1b8a3e160439187270de21c4c7ea856f14c1338604c8d1d14d9316e5278a570ade2952347c09907d21a3c1d5861f065a0cbc0c182fd0bfd311e5d1865714d229e45f2c56f14f52e8e119822f04560e2432e865917ca33845d18a31145a28ec51c851f0b021c9c38f87050eae311c3308a2e988f13447ef8ed50ef2059418490e913f12e8e330865d01320e2468d84151746316c6238a5b1a3b147c2c08ccf8e4e1c146674c5b94de299428f85810e461c9c3788c5a974729b45418ba314c5346e32e8389149e295c526851f08fe160439187411cde15944fe8d1594a233de101855a99c30fa41d583270bba44725f2ca5317ca28d2667cfaf02ca060a665c099199e0d046658cd3817e0eaa667d11d07c214fc19783aa98cb11fc6328e6e8e3b0c3c38e4ccb80fa0d041a48cb98062328e0b5818298cb1cfc3a286ef18b71c4c7ea4c47882a305c38086ff0de21c3c7ea4be5871219743308a7b14fa297c5f2847f182e0ccc37f870f1fa5146e28d893890e3186c22e471d8c4619522c1c6f50e3915fe197857e8387070c0da85408a37004c115838910e2311c632851b0b0624f2589ca2d162628d22c1c58312952116301847f1f6a305a2c1c94d1292253c7f787230de2250420a8583128e148c2418ca28df3126422e45838c16167c2c186f90e3e0c2442246f9882a148430585830e461c9c37c8705052e316c7d74ca388660ccc29f466f81f605d22bfc3270a7d146e4a4894d127a196c1c4894b1282250c23f851b0c42188c49f89371cd219bc737451b84560e242bf8655061e24dc737873f0e4242d42c0851b128d15fe11583890b2e0fa4347857f0756148c391832d0e8217fc73782a1126d146e28d861f0aad3196623887118c9326e1f485cc96272c4c51d4c89949e17a45374ba39746305a632c94b129a15bc4a24c5b82ca0c0262cc5231851314652f8a7914fa28d45298a7109a2305c7898c498c16167431e4b13946e17a45174b0b96162c4a623c0130cae21c41c4865f1292309e4a18c27129d09261138249044930a630c8556961716745854c27928217a44a54c258b36167c5ad4b0d8b36167c5864af389a2134c5794c23865a00b430d846721ae0a840914c218b36167c539487197f621c260bc415216d3026219845106c613fa602c03105522ff621385fe97f70fa41fe8bf9851e179237ec4150dfa3eba5fbce751e1d2f965298a5f14f629f420a847f216e1bf637e8432964f13645934be3884e04847ff4be1809a0d4a438c28f10e12f7e3828e6890e3004c1d58327004601f45ef824d10e2100c1e54bdf80260eac011822f00fa096404880c2979b39d43bc4bc18d8a1c325ddc6c51f5d2e8e28f8ff90e05004e00980990306401c1c9839702da2e8a5dcc69502c12e8e04c8ba3177209625d1c07d17452ee65d3828d1e592e9e01080bd048d2e8e0da81d917352c4604c8182905f1664588474f8e9e18b2009c013105d160e290859f0b052e860da8544905f20bc49c4b9f86763aa25cdc247109702f40184847809a0f2a417c4c50bfa0c041848233085617e4815839704560e24423882f1096197c4a4894f12963fbc2cd871f0eae18fc301860d1491212e1cb882f06120e244a4894f1286212c49f871f0eae3c3a5cacfef0b362e4638f88458eae)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c73150618dfe26144bb8e7d12f9415e180830300f640e2829c07900f60c0a827c41b1a3540fe05881ab211940f681c80311b3f05ac7bb44fd891e11dc48144f9a11606140bf908502d602cc01844f789ee38fc27e8d9e89ef13e427b8d9a9b3b367471e84fb1c8540e615382a900613f860cf818501b6056a759c17f030603740d54c2787f20e2c7f0484b984e0f22322c16f072e1914326907f10963aca773c1091dce0672813c34520070c9c1d24fff854e14a42ff4ff9871617a27f0c4cf18b639a2290c5210b3e40f48354e5f87e6397a7eac38b17f53c0629f8f010a8d3f4e1848bde9f730f9c2774fb18a463ec23b7c32d0edd12ce20b84d90bce12ca7dac16509713ec662c855d07d209f42e64941882e25025efc61d05420bfc180851102d62f7a7aec49b1d293546150830f0601332e150830f05fd1d763b48ee10eb92fde19383a88ac3106c2b041bf837e332c5fb422d8246119a0dfc1bf002626141168949037e3d744c24ccb80261cb44a481bf8cba06fa58ec4d116392f7e16f872905d60492438c30b1e1d15862498870837f19840df8bf70cb215840df8a5714c6004c6288389150613447d88ccb045a35444a680992166447412b85df17be06cc5fd855b14e93ec62b0898895432a841858b529f5b13443bc4fab8c4e14bc2ff4e4989b213445964d538c4a12aa391c60314ba294446f84d103361c8a2b0c1bf0ac22fde1d48327065a10fc00945618cb206fc5fb802b005e0eac060856104663d7469b4561837e2fdc01783ab07d2030415380190026314403e8e490ac215946a989828ac30a9c01783ab07d203042b2843f0bea17e42b089829f27144417f4e499f2626026a9cd530a22156a2b0c5611c9214442f64e498bf217d47244f93868a3dc6294853e97ef004c03e81bf18a23dc46658e6d045a2fdc21f4f71802606fc628807d12563dc47c98e6d18a21a3c21f83bf17bd3e4e04a8f7d868e0f2a7bbc305060209dc1204f7187c23a0c1d5832d087d3d8e24a845c9cff0a848664d538a5e354c17f85f50632392610285609aa700ac15385c705fe189c18c4d2987020dec1b88e48999f13645924bf7877e354a49fc5fb05fd1c8e207862c8e1311dc5924605802e34da0dfc0130e5a06fc4a6457b8a5207442a041bf8af606fc009872d1256004c3968393072e396c03e8ccf006e34a20dfc57b00261cb44958013083a1cb472d866112860e243848659128e253c5fd8e8d0c0a39fc269830b0e4624fc49b8741037e42ea384d12703a61c2238ac6250bfd15ee2bd80130e5a24aa2bdc57b0026396c396871517ed3476150830d05fd2fde1c9839700fa34723afcb691cfe2d722bdc0130e5a2534009872d0cb2253c3af86590712251428f8565126e251c7b18bf705fe17dc2fd857b0aad3d8e1c4822b1f621c8c3a08e6f08d2404a3afc2a10026107472d872d00fa25143c08565128e189c6ee85ff074a14bc05b80310ebe2e8c772c41d108b013421f4013908a004c51a4e8d8b3e39fc772906a9c630a8430e85fe97432e841204d5f8bee15722f6c31905fd15fe15083068027198432c85ed108a28b45178389147613440098e310afe0eac1fe8d5e9c630e241d383e11abf0fa47468bfb1465004e4228a2f0bda28b451d84d1071228c45fd8a331abe004c4bc4d5f8bda21145168a3b09a20e9c1d48a1f01820cb41938ddd147627e418c830b067238c25fdce7f1dca2fea422c6591089308e1968c228023015c0084c239846126c22e4ba18a522e82422c65d0cc221125fdc59f0c1618f2422cbfb0bda0e244c5897d12fe21144c44bfb8bda004c1d383e11abd004e5fd80131ebb0a3c8594f4b84820bfa791c297060934de0ba8d3706053c56269863c9c9b151c2a083491fc115ee2cb857b1dca311a604c7130df61bd4306841309a630222f6c5ed1c9a24ac770c3931dc13c062fd8ea29dfb0a8477bc62705b53bb62918d838c4e360a775c4c10bfd3b860b78769098a17f41808277048200848288ed3811e060a149c2931dd91bae1dc86eb0a7539362f68e4d0ed224aa756c32d21a93a36893855b0416179273fc5210b3e15ea3aec75d200939362f6875d200a24aa6eac05d08cd36a6024809c8bdb19742f64bf797ee0c622f6c5ed1b5239fa33cc28f04a517b632c85ed1b52375433c4d838406157233cc661128517b62f684f5127619e25fbc0b501820a241d282550036027249dc28f1b0519e66d48dd5128636a46ea89491b5237544a685ed1b5237543b184c108fe0e247468945129e24ec19e8bf7126e39bc39f87190db619e41dc81c700fe095a5fbc2a105fe0c247568e4d127e2fdc3764ead8c4e3a8622e8467023e12b2746c9450aca251a2f6c6591b5219742f68e7f9baa24f22f6cda90bda37544a447098a46150429f81e5064e3a6c1d245ed8bda36a46ea822b071219844a7894d128611fc38489470a4642fa72dc42b02e21312728c3e1074917b632c865d0bd9393649d893f067a3a9a2f6c661071236a46ea822b127a25344a4894f0c0624ec4a28943067a11fc2f64e478c4a155a6eec2a1209137662fe83009bab05bc262876308560cb411983a51d36024c0c14da980261da45fd4d8383b6094a6bfc327171d34de0ba8f7097f7004c5fd8303060a0a846a887370cb20c6414485e497f734dc0ba802d17f6) (ReplayFast.packedGroup 6 0x3a042a14fd5884a3f523bac29b0e4600c43ba80bd1fcf0c647e149ed866e3c0423e84d10dfa0e2c4f64fe587f626cc1d683fb0f960a6c7cd824102d63b0c1f9847d0cba3fdc2028fd509da129c09289c11ab639942268e529fab186c05f85fe9f37079c15a4f2388fa3aa67f38ea88f9725fc4be897908fa1f2a780c33707e611f476081ee9dc31c0437881ee9db3297c76bc04b030539fe2cd8c469cc30ba431b44f9896613e272fc2eb0c6d39761829025060137560b783fb05420902613c15502fd2ebe2cc8b5e8fa71f4c26686130c8b3c041a487cf0c89291613682fe94430f9c1d24241860a0c0413b8240943f0cdc754401387f60ed40098a1e8ebb05bc3ae84c6943f05bc52290bf1fee1322502c1fd0ab927fe1738ed68deb08ac79143b580260fec41e8a1f13fe0ed45138a3914ae29ec20a8c26876b004c1fd8a1f13fe20f4510897d12ee105419b83b503de0e2c37a909514091f2e20a833707e60ed40f7838b0dde1f2c7f24a2187f625e24ffc83d144227fc5318a2f175e2932628c415071611f41dac33707e60ed2613c33707e60e2c1dac433076a1ba43794baf866e29f63048a7c97430ddc27f4a7d9db207ba51ac33703dd287e00983fb107a2e846a88ccb02ca196453e84cd143e25fc4be841520c21c3c27f83f9130d287e50f8a2d146a41fc5174ba187f620f41508013174225fc4be8baf0e02262c4c289770716305a5d7c6f103de0cdc4bb4ba187f6287c51d8a2d146a28bc1c584d107e642dc5e04a7d8e3a09e41204a5f82fe060c06e809e94a7105473e42419742090446dc019005e0d3a3a0c04704451a3620a90908a0707842a342398a52149c81e4013802608e4281868d0966291432c87cf0a7e0d043a04645948a14fc2a08341036e40f2281c0130cb21f3c11c816f0966140c1a086450e831d042a0484f806e40e2425c4850fb9191631085f90bf614a432287750c9a0bfa281c16f0966004c32c87cf09f3140c7b884f9207912ce00d80950692212a05fc16b02de01e429485271d36297c81e401384720fec331801306820d2405f884f148a150475185fd0bee236c1a4834109660f040c14a458bf614a47bb48db8846132480d8182909f0c041818647054e1dd2259c5ff1ffe0aa417b8e9b07560f1c03b9039017a3dca05fc2390cc6004c1a4834100f205bc0b580bf09661d060e88740896739344278540817f01e427780bf09663a6a41ec83d14c611f451c483d8912120c51747dd922a11f447e464580f23ffc6ea903c80273c041fd816f002613bc28683e30785004e0b5807900260f2404a853f0a8e17e42fd85f3109e3e6a11cc23902de1f4c3ee864d06020c0c2fe82a900f6132432287e3812a060a3eec2390fa605bc27887db06920e4c264842b017e02ec1a080310bfa42023edc3e307260f0a3e9cee10ed51f461f384f08f9f01dc03e80b10176424a3e2c3ab078d191e03c801d20ad18ce31986468f83070c3ba4767a0720bfa088c64708fa122447e811115f5191e3b384830c8d1dd6837903c8ecf2bd423b8b02896707447264239847200dc259472380f2009c7bb44b386920d04845857b207908e6259865907f6140c11c464788da2cb2281c0b30a0508e611c84f98a4e14fa11cc84b09f201dc04a85f70c8e08e417f44f9909613e403b80951ffe40f2319c47d091211c457d44b389da12cc33145a5824a0b52281c0bf18a210341e14239974202f411c903c89f317e42fe842d0a8a05ac75144b387f6004c1e48077012a14fc29485270e810fee5d7834506860d2c1fd84b305363b0c84582b503aa13e42d2903c89672ebc1a283fb0cba10141a1872307520d2c259841b1d72124c3ba861b1ffe40f43e087e10fba1f143b387cf07f2122c1c58e5c89670fec32b8baf068a0fec32e84050e460d2c1a184ed0966397c83883f90c26140c46d8e650872422c81e8fff0c66388a281c4a11d7a10f40b2841120c21c3c2818199030a421406d8fe102c60bac82243fb975e0d2c1a183fb0536422c15a81d50e8300dc81e43fb975e1c8c1a5834307f619643a0841b0c423ae47ff903f207a41cc3f147c18fa61f4481e4741975e0d1439183fb0cb241ac8418c268e471074396816f09920f9c81343fb975e0d2c1a183451cfe1f0420d8eb9207e25fc1fd87230912122c47147238e4625fa1fdd12707f618940dc903c8e4725dc1f9872314f62a0c52b8a7509a23f52391c7db09fe1c443a0883d0ada1c8a3edc98b09a225f23e5ca7d09a2294a3e0cbaf06860d141d4834b09da25fc85d9071210629140b28ebd207e12ac81c8e610f961f6c1c587c09d7b3af484281829cff2ebc1a58343054242ec20d8eb90c5239fc81f8fff207a02fc52f50bb975e0d144bf8a45216f059485acf772103070c1824a45a10641c44bb83f3210228f4522838b1781420e2448471149142064be8c5b9e36133c62d507f87160fcc5e050778536077c15a506ba0d6298a613d07314f6295c53f8a27184e2922839c575130d2f0627f8bc1096d3ec62ae85570402173246dc48b08e2236a72fd07120e6397c30c8fb09cbf289452a8a790716397a838d07114b2133c5255073948e289452a8a79150229cc2678fd4a0e3134c2688a3c94bf13bc42744b3949a28fc5108a5f14ca29841c584b2a0df02f4120506b8aea2982731c4d10b3e)) (q (ReplayFast.packedGroup 6 0x147c44187230a422cb4724860d0e4211a4220843d0666013429d8e6d0e2e06d473a8be505fd1c863d9842d0e4240b448a472184720ad4751816f085a1ecc5a289cb16d22d8c2908b2d082e3924158845305c22a9a229c60d021e1de478884528a430ad40e3851f1106106c21f8333009a14ec38b8e750e1614845ae86250e41272e3d9842d04720ad4158888311ae1c8c4e447b38ae61eca3a7c6030e9d1d567878cd30ea927160b78e5c8f671ecc4ddc42d131119460b78301083a1cb44d9865113611ece3d989ba8eeb073c0ee82e10ee91ece2b987b28dfb11cc37e47b38f6618e421682b51d4605940e382b111ae271426881cf03ba0b843ba841f087e0ccc19f89af13d6416c1c587170d8a12da4e4c2ed138d1ece15a82b111ae1c8c21682ed13e61ecc4e3c1dd039e26fc736843f087a1ce431084aa938b10b415a8ea302de27524dfc1cf03ba00c226ac4d709aa17624ddc5730471264e18c875f84fe09ec2ad4239885a08e44c446f18c5227fa11cc42d13ba264c21686550de2431c4f988d50902066c3af89d509a208e24cac42520911d7e86387d28de30a6c4c98655085a1d7c4f989d5132a0c2c378897b89a21a347898ec48cab26ec32a87ab8026276232ac9c51376004c4db8981002625ec14d847f132239bc39f86ff0ebe27344df89c30c420ac415a8ea302ca418c2668655099a1eac4e346559f863f0432a49c785da0a6c46b87231e12073c0ee903d084a119a4bdc30f0c4625ea4e2c9bb1383004c21689e2937f0a6c78d86f182ca1bc24ddc573085a15c432c89ee8d7b077415a45d981b2176413186bc932710b44de497b85c225ea4c7c16f0d3e0a6c4d886511fc51f063e0905a8b07160c82d45f18c2a17c24bdc2a11f261ca22bec60d082e13642f58640885b10b42be897e91af00ac6cf48d389b22b82466c0950309232e6128baf16cd1f6e81a86408c27066c2408500885b004c216857d130110b62b8842d0cba261a216c6570c261974216857113e2274c2688ec31d8e234c4dd819b090208e6280870f0dfe08e2371c49b0c36190a11cc2391d65190e17986368afb0a6c818442d885a059432e86130c863b0c37189871d8615f44be88d712f51b8e3ed8643885a059432e86130dc615f432189c713a6234c78d819b08ea41ea321c57d119a235c46589c50336166c32187590e260fe474946438ef2190c7e9898e91af183478d87050eb21de4787863d0612166c5ef8992919b15f446689c113a2066c23a860d0b361bde37b85008e6b13442698b208e4305ac03c829b0b8e10fa172c2e505611b8e21681650cae184c4e489d711ae11d478d84cf033641ea216c42d1d663b0c4d2442d8cae184c759842d137d15f626886e2885b15f4150861d05d610b425086368afb3b0c838865d0afa261237ac60d0c1e27ea2bec51f12fa25cc4c3897b0c1e1de42cd84170ea61c8439a86f50af926fe75987db9d861f6a4dcc4a10879240614d89808fc7134426989008fb7195c4c547cb972215f628f857c8c27195c0b786130fb6417c21184e50f9613223edc16f136617f47bb801914bd184e0b787db0c36423c82f8423099a1324309839713621f8c81c49b1a0fa3dda3edc16f0cae004c4d885fd083a10a47bb801906a626e43ed84f0937305bc32b89b10bfa3ddc7698301060a0084263839320a126ce0b78fe30fa31f4426449b182de13247f1839309e1269600989809347066c46847d382de3aca216cf77060a00ac21647c18d8a1c5a216c02f085a07022f8c4130be11d760b786f0817f02dc2784013817e05bc3e080130cba1f4c3e08013017e195c0b7875d1baa39742fe84c907ce1f2e1d2801b14bd1f0605f875f82de0a6c37847019cf218b237ec6071f6d1bc675182b4817f02fc83b86570025191607f81268a8703ac0d544f9884a346a259c3e7074d0ed621285fe84830f841d3423982ca1a3205fc0bf04820ed401b829b216a05ac7cd8723047214fc2a083411d010fee268860308fe3ecc38087550d1a3b540b283090d3d09061fd84b3136a12cc4e589db07f602fc1da829b09663e6c391824102ca05ac4d3838b066e294c37e8703090618cc38f84f90ebd12ce1fd80bf076a0a6c7cd8723048205940b584b3137e26cc4dc829b134613441c583f317f62f04319848909f22c3a259c4b313ae12cc4d280bf076a0fec259829b1f3609040b58723066e0fcc7918543139e15b44ea44b387f602fc1da829b048205942594543938213e62918625176617fc212854289671bc44f689b0817f02fc259865d0f9e13e41a087c112fe02fc259865d0f9e13e41a087c107f625e405f84b30cba1f3c27c83410f820ccc4be865d082a11f421986ed0d8a262c268868d0c26059432247c18f820a6c182816b0f963a7472682e500421dd23e5c1d515fa3a0205fc0bf134e0fec05f89a3017e269405f8977017e0fec14d824102ca26c4378c47d09a21a3438086ff0de21c3c5d081ee817f0fec1d687cb053609040b280bf15e626d476189cb066e2be437e838b13b52be6236848512052bce1d683fb0f9602fc14d824102ca3b0c7f28fff07e640945798c5b07162be205fc29b1f360fec120816b0e4602fc7ea854300422bf67ce877495e740945e08c5b15e62bf2812c471091623e27ffc3fb075a1f2c14d824102ca27b47f24543869e) (ReplayFast.packedGroup 6 0x1543444fe580aa44aa7eac18917e53b260228ec885e32c841784fd381d63c322dbc49f087916d62da85b69f8309cc8344fb79a1230d40988d429d8b13447624fb3816a02dc2e6401f803e008e0ef8b22803f007c011809903b62e8a011c6610045309603b807d07912e4603c807d099127fe3bf8c251895191e09084628a07048416d428b80f201f47a2886e8237046c16d41c3851616cc2f24023804625d20b0caf3172102f61a485028047004c00f85250a7e0d241a080230af600dc1a083491e8640e4018816b060a060c04783bf20a216ac7f6402380f201ec05c8f730c8d007e2bd802303b60a3c49d91270a8e150412c807b0bf617cc2938525009602343308f89017a007c0b089ff03853eb606d809e9f3b3a440c24f938a8e1504293834e973700dc5cd4dfb84220b7a5efc5fb0be60b622aac5550bfd2a5616e8184952706ac0c249ed93a60612011c02312e9275670c8375186920f67d080c2863b189c2ae40238cc2004c292853f0a8207840e880230686422c169c03702c340e45ef40238cc2004c292854103c214fc011809f0e92036c0b084ad0ce1058633080130a4a42fc7f685ab0a820784011809f1fee14fc2c9906d108213bc06d80dd063a0b9c15089ed044e05841698f88863b19840098525217e15040f08ff70a7e210441e80131fda165c18e898b00263fb42cb834f0666275476581ed0e7e1cf43778e75188e2a5426883f31525008e33080130a4a42fc2c98fed04f216ac29f854103c20d3c01180291bf617747c98185095a06ac7cdc0e30ce13e4e0cf80c300d203ba7bbc0e7044d0c76199898b107a262476587010e7e1cf43a286ef1cea1c4c6238a95063a1412587c34b161d2f7e7368bdf0061392629481d30a812d161528eda909739244258b449e8700c40b590569e4710941984ee18a1e30aa1dac6290769305e7708c1699cf339c5f3903717593c4e1a283ca9e230d0c20f843e9e13169c2c74bfd8c4a2ff2780c76d0ab53b565d081aa9da701e403d830493ab0d044ee834f13aa0e8419488409d8737fc708863b1c253a8658185e499cb01f4672498d8616263273ecaf31cf93a4e7a184c71d030f8c27849a582da269273ec423219539e613682730b1d37ee29285df217e3fb26eac04d0a7d34b607d812299df1b147ef4ce5864e00c25e7c3a90a4e0c9c2a24bb7979e33bc5db813519c92fce0798112979f2a7c5e7813b1a592a7e097813117e52a5654a81ef153d2bf613b824693ab26bc4ea89bd15fa3c026d8c32d0745367e09282da8ebb17f42fd875c9aff17e42644cd384fe1742629c3a11fd92b866d88e43063e37ea05ece9b0062101c05e8ae0984b0d9c62943a5885605b41d28be5944213221d2c4c3098a0e940b68e9a97bf2e6c0b5810502fe05247594bc196420ac25d9c62715e617fa27ec48909f92ebe16d80ff0bfd2e8605a83168c230db43084b918c522ff25b1c5410bf60aba5aec5930b5a08fa591c5410bf60ad2590c29d053e00c2587c34314492bce1518af28e93012c3a4411d823a0562581c0b5016e174257ec9dd09a2275257dc6291d412bce152803095df0f8c2034ae18ba2179254dce1b1c460dbc61b47018c061c02543c3eb1e8907b630181ec94a7066c54341c38386294c2f24a8787e61412425c4d316451f7642587dd09162c0a529cf79048d289685c82b5053a00c2502cad90b3e2b524ffc2790386091a4fbc099078d27ce08f82d493e317f416b49ed895a400425249eb86162a1a486ce051be20c7c6ca47e38fc6243426c890293cb11f481249119222242e267890a93b70c2c54749d787e62bba4e8c61d13a110b6301842c93a702dc0d549d1854a0b5a0cfc19f0185273e18589f6939714943ec49c787e6271a4e0c08d0309269621584c48ec7149411b858f134a05bc3b1830304fe194c7b949a5938226924e4c3f31449271e19b847d1c9d2716185897a938308dc04c89bb83b6095a25cc417097126de04682548c9f193c2ff49a5846e14942c9858f07d235fc1d1499188ee291a4c7c9bd090a2352480c98f090a240247cc483091e23e24c7cafb08f223f2480c46d1211235e091846290b315942b78a72908305bc26447c18f8239f23d5c0b506311dd60fd82da8ebb0cc481c4723844e3bfc11046fd8ace2dfa328c271063117ae330801287f715cc1fd80130cc217aa2c1c58303dd17ae2b889ee885b18343078a9a87f7197c00942398c1a136420b85eb0c79004e11c87ab0472004c48082390026260415882e107f60ad437e841b087e3fd423482b10ca2235c21689bb0472004c3ba87390c0218b439e89cd1cea26447d689e48dfb08e400989810dfa0fee21689bb0472004c3918981139a26dc1fd89e48e47004c11c875d13011bf632889bb0472004c15a8ea302ca270232ac30b0af910b6216801304722402216c2390026260446b8723131e19544dd8239085a004c15882b51d4605944d288590dfa21044e4485985620ad442c89c89383273437e89c2934b3ae401b89c6931f195420e898f047226924ddc239138126c6259822c847315cc11c829b13751ece31285ff0abf14b42af46518e5a194427387b2910714bc50247b3883a05bc32889b10c52271211cc57304711c867368521867e10fa11cc7b3085a298c3d9842d13962da411c82b51d4605bc5a281c716c6))) (q (q (ReplayFast.packedGroup 6 0x44240d885f70c4e0c6a0d8d10917ba02e403d807903620b2422785570bf6116a227cbdd036202ec05c807d00f63db2164c0bb017237420d8c6a9099606c4086910906122f7443182c90bf2119c32e852b00fa22d443588ad109a1124227844d18ba0e2c41390a1110a0db487f42c9a2122f742ae86d70592264a36bc07b0aba44245ee80b900f2116a354cbdd221202e403e807b00f213242fa85f90bfa157422dc203063506c64318029002a06c422d84cb21320d9c1a98bc68997116c5ee8863017600a400a84ef09e6451c31284cb0d52141c1a9878e8d53225c36b86a88997106c248846288b744245ee80bb00520054265845b08b2423c2779147112e1b5c354835108751b5e8508c128d5320e444b8863005200541aa8827067a0dc462544cb817601f40128079025613cc1678d7f063906c68848bdd00fa01ec03c81b117ae30545e18c1b0962132a0d8c6a917ba44240d8899300fa0b1c61841b197ba44242658863017602e401281b107161b5c0958627059e156c18e90e90a56197445646d78dae132e4c980bb017201f403c8627059e156c18e90e90bf2132c32e886a8363218c19283d52212152401286e110ae0e3436f86d30d6a0d84221836702560ae416781b11805215e03c836717b612c462646d7864a0f542a4807908860d8436b866d171a264a370c8632212152437084af22122f742a48863017200a4012801500f601e41a8835310ae1b5c3368b8d0636048c09585fd0bee3d8a42bc32507aa152405d80b9004a0d84221812b0c4e0b1c167855b21d2428442b8c36971b0ae416781b117aa12c460646e1864a0f540148025002a0e3436f86d30d6a0d842218371025604941a982b9059e42640d88c0b094221aa354c86300fa01e45de8bd1179612c41ed8191064a2e341c686e10d52436c5d24b8d80fa2f2c03b8b8d005200541d683b306a22f1a8a3c0bb0cbe13ba884c029003a005403c90570f15404605c80b100ee01ec1148257052907262bf880e835f06bc0e44c4f8c4e080c608c55d0bf60b5a5eecb9117ba195c456807d00f630446188c4f0af230e2627c657189e225a62bc07b00f240425eec657112e2f74627c5af182715c44574bdd80ee01ec8a4855a9723187c295910890c7451c4318c2f17ba2e4430f8c130ca6313a5c8cbdd18ae2e4405d84f30c4a203c03b807b1da617ec2ae9149841a084486ac2510f69315e05c807b00f217d42fc85fd1826157486a865318ad435603c807b060e203a62bc2c506352f7603c8bdd00fa4522627c079003a00a400a9057101d304e03d8c1300fa313c62b85570af214ac456486380f22f7403d8c1300fa313c05d80b90cae197c32e8f6b1eda3d1462b90d5098e218a8a3d145228e159c44b5149898e4354435514780f22f7403d8c1300fa313c05d80b90cae197c32e8f6d1e8a131c62b859121aa218e2bc8862a28b228c44785710cba227a8a1c02f005a0aaa7f9cedd04b13c1e1a28f071fe53df6048825704b208cc0768f7d0061450613880c2a27f44f41198766a27b00c40b89056a2771494016823705523f347b2830507d205c41d1513180f601f47b2440186961002897c23706ba44b612b80df013944ae0eb82529e3b0fa47ac40859e3a0212891d123147144960718efe822b04540314ee987f2291a08ac0f31dd2045242cc85914ce15a45355123867a289a275c4bf09d54486079811483eb06b40fa511f877a03841f08408a237024412c511987823e9a88ac19317e5444e07482589223037c0c247e38fc6244448b51118a56163a887c08d04b1443619684bb0755442e1198304a21316e42ab4f5b80323d6a0b0c16100613f061f58fc0a2070e6c3b550fd8c3e16e42ac4021805e009c01080190ecd0fc626883f09dcf03cc0c48ee69f5b010c7d64a7d8092407223fc47f14f93ad675384131d69427e20b909e9dd73bac1824f098a563c227c1c2e11f0543de2d38fa2a1eb01ec13c8fd2a1e738042a78dbe83ef09a40fb49f18bea27c2877c279048d43a62e68f610b9d439687e8141026a350a871c02906a103de07b8112a1b3070411f50d785f63e5286acc550962313a865c4af02e9431e1958350a17717342ac4eaf83823aba85bc0ff0255400e1f090029b3b005c6ce50b580e601c46464d9d805a0d424b0c02f005a0aac39c48c192c2066c460496f8ae225ba3aec75d05fd13de27b8d9ca12b03ec09249af81c606aa4d5c39b099126a602681e892ef25dc4d589af212626a432e85711359424e17781df16c542262fd8540935742242b689aaa1134244844475588e61d52848c1df224d42262b989a8a10714b42ae49dd8bf21314264832f144123268448640890f121c467847f119126d64de89dd09022352243c48d090e26d2172c29905c942062958558a0ff0e84261507d9cd60882837c04d19c941b62738f9e80bb017482b80fb006141ae11d822f00253bc603c80eb1de11fb632f87ec84eb01ec13a80c2a0d3039c2838aeea0c31624434505b8a4a163a81ec5a90b1d40de6e482bd1c093c3e2958fcc858318341608f0e9bb305bc6ec443585ce0b5207cc0f901e610d2228c41308a140d66e19031889a372a813c5fb0be60b6a812cf070a8940067e68237127d3ffe2ef82588cd706b433585e0810300ec0404fd5825e3f527fbc09907911dee064877a8d13) (ReplayFast.packedGroup 6 0x164c12b83e921b91bf64258b688ce719cc37e85730ada2db237ec67316ee14dc33986fc848b00bc11f824504f211ea472c23704ad22d619783a8916707645d148af8b4e3c3a456c5ad1ed10ace14c82e30565057e2968556808b01140af48ab83ae3e0a453c3270755228e03e83e70185227e6a08d07026230ca44ec4cf1675225e58f84d3168122565a1873516a122465ad84d11701221601683a291030a845a248799f6e21e466f813f178921e609c8133175921d62fa85fd05b1179e84a84ab0c3a0b6225bc38b0bce12da435cfed218e16320d9c05f0365219e0768e8a8f7343943dc485d8cb2007a426c3a10b1920e611b8592904b00c4299823d10270e6c2c947218e4200c204dc3c30792038404d46d98bf617cc16b46bb83b6449a006c0d500191a6e472830b11e119ae07982bd0cd507de15e87250d3607da1dec3bd203a006c72846b7809633921bdc3d90b9e0fa42c941b38366217a000c00118f501060a481248003000402041af87761022006c2630d0d000641c800d18fe039c00e81af18d6016c0008c8507ca030c13f831f18ed000663d800d18fe204c63688251d0a0dec000468b8a4a15122dac03721e9155607685b489d70f9c27541f18b1243ba0abc301048d01061ba8b8a801b0db463d40098aa61552000cc6f035a31ec02086b70d7619b474f86d9001200046418445089a07c2000c12d000231fc0ab836b18f500261ee826b0aa204b402b81af18d60d84004800d10ce320c0008c7f109a0dac345885d1901219e09680a318ce05341b88c808b6b09cc786426582923c0a000c83918f60004642854b07ba016c1f180e7003a030c12d88671902141c2069069035e31ac42e80d506ce196463c84f10776110c22c8c7d18ce0c947f283608003016c1f180e7003a030c4338c810a0e10340d78c6b10ba31ec13e82790b6a31bc63884f10a9e099422184590002319a426c0d301ae21322f0c2bd0bc1219e1b88c7a90c70704123484d98d606bc5c5437b842a31d20d7cc7b035e32047a98824835f06bc1bd8c78835f21340238f348003016c35986b70cd23a7c08b8113057a000463a8c770436414463681af18e1217e39c904a90bb06240c38c6718d2215e0a68459212907c6633814d1901002e00581f0909b054463a483998e6087463a48278a9e07ca412c36718f1207e1f3910c82af32040ab8c74903b0eec8014813843631d23eec7dd0906123c24488fa901f106c233480d851e44aa402c30b15151f5e1858a8c8f7f26344d04431886208a23dccd9517ce04e469247b593b62b723d8ce6f1559050609c813f02823372243c48713691ebe09a81168d1303cc3444355809a0d52383c70704ad1ea62d390808f4f17fc17b85928f470c2c544479f89de0a2c0614173820205ca3cec3771ca51e4685f834c859300640178352834b31841ba8e54803b007432c82c8803b1e440d2801d01eb077c1768b62803b1e44164801d0c56007c07a892a8f37106c38a4791803a15cc3eb8c5710090b26164879082b7058c7cc815a8f33080c11342c98f320b243d847998aea00723cbc2991f9d1e4600e85730aea225207ac28f01e906960d2908d0f211e561708ed08f231e1400e856d0ae61e5c848879a8f1f0d146124707802a009c38341a58162422c0d24707851e07a2145c0bb051515fe03e8077078e30941f7833321e10e3605c807b00f20c6c2bf401d871a315c00e80610e0e0bbc32e901103ae1e8a3c5c21104a11dc62fb85fb0aad1c1e1c686e198ae203a36bcf6d0b210e361c687e68d57363409a8d3a8d5304c4680438d8cae1efc05c807b00f20e342bfc31906050e3603d8079071a15fa329c3750ee1132e30e8e6088b702e432b8ed3062d0e3605c865706360c5a00ec38d003a02ec03e807908b6197432f86571e8a44c407a807900fa131c3e787af0f621ee43d487a71ff225da22dc01d071a03d43da438d803a116c1c6828f0f690e3605c80b100ee01ec1c6445b817202c403b807b0cba0e364dd8294859301dc03d89ba836319742e640f580ee01ec851401d81ea06c400e8897017201ec03c8567114615c445782c9071a187c2d785570bf60c14189438d81720c62164c07b00ee0b24109820f21a90b26164880e860f17dc38342c980f601e418387991abd007632e801c839302c400a806a803b195c00a807901720c6400e802920ae02ec32f807d1e8a131c3e7807b1eda164403b81831026072440e8571104907263ce87950f3e3fe43c841b18362072432e861d017602e403e807b00f2197c7b68f450b22131c16487cf071a116c40e85631049116e03e845b116622044558e6310cd116e2b1889b10ea22447fc885c871b227c43c889d114e217c7fc881e8593080c16441c9836201ec03c81c9017201ec03c8f72836306c432b880e836301ec03c830f0afd03d60d8914501ea20142b1880f0cba203207ac0f506370a8476940f58362218c05c80f50f160c6482940f58172009c104807d00f603d41c68c070636303c2a5888f113a3dfc2b8889e81eb03d41c6c54f0cae228a07ac0b9004e082403c8bd5071a03d45d5438d8172009c104807917aa01f460391090ca63034258819100fa301c19283d500f22f54014801502d21aac35c838d06ce0eb41a88c02889f01f403d859286372ffc2bc8c0e836302e403d807917ba)) (q (ReplayFast.packedGroup 6 0x20f2672c03719c939f601b8e7c964300dc5904b0f806e2c3a512c03714492bce01b8af2937f00dc4df4e4d806e39322e3c0370b8d3cb601b8f2c9e8b00dc8284f3d806e4162795c0371e553ce601b8fa8834700dc0d14e97806e3a5a79ac0371e793cce01b8f32818700dc0614031806e00c2736c0371cd913e629884f89e63425416c4f1585360bb48174f0d9bfa3f32207c4cf081d3bc616381289dd700dc04c8a0d223a3fdc77881829dd30e2487b4ed181323fdc0c183891f693b2604c82569cef197c2534b3b81c21022412c33f068e2092045c037135605c47f5839b05f62cec2c88e970806022c1e3493f846e24fc41c4dd99bb22102733c5fd1081398e73182fb1355398e1cd88130b2214ac7af4e619fd6440c2fc8e609b1336248094e618736204c86b84c68f0300dc3c0907f0061209601b8351135605c44124e518bfe37f601b8f489bf3077c7e54c7b8b723c3a086c10d18f5374e0468cd28ed300dc3b48fe304661e026e8c2fb02ed36be01b8cd3046e15542c84d2f9a5e0ac2649cc93056936360eb90089a9f374c2a78e3a910b22146a74d8b81320962365c6cb0641362628590fa9b0f40dc6a14d7f887e17f41584d618b1e004a6afc44d1ac135364428d4c9ab308f41824d49846e3fc418185fb05421cdc7e64d31883a39c2697c5fd087934062c6859304f2436254ec2771539324e2fe843e98d30a9463445db8baa176c6fe4c839142094a56dc57115b5303e03c80c2949b41c46418a4c8f3b0d9c3ce460381b2180a603c06f00ea324a25dc4bb07ce36c2301c0d71b0d0ed6303860282c30ed40b04885910a11342238e36910b38e42248e428f0b17fc3c0c42b085200c2302c5f9180d16b629285a9981e2bd2059c0b30b5a14ac680894b0b5234ba2d6c0b3125624e411b8fcd207a16e469840b3927224ac4428fcd0b5a181466f8839046e1e143c0831901860bfc18182a9016605d22d6c5bd0b5a34c6680894a910b18144958939046e17ec29582ff1a020c644a5827f1a5d18164958939046e1e143c082a105fe0c34442835d11ca037c0618cdf0a5634044a588ad0c0a164266fc83907d23f32442c939125608dc15082ff061a1e0469888391f9a0fa482c888512960dec66f81db128922164958939046e1e143c08f2b19a6024405988849a6314942958945128e34044a585650cba2532697c65d128e25344958939046e416c2b289448c0b08dc1ae8f2b072a0e7c302912e9a03251c49585631a01337e49c892b0a56337c2b7894c9a03272c4a24cdf99be3f3411b873705fd337e41c82371c6218741508eeb1ce23fc2059c28d19a602241ae80b301620e84605903902e23fc2442c0b7016a221469b4cdd8a6608d42c746a98d5230aa669c23704a92d864658b60999f05c4656c42b02091d6e03d875a990b3cc44ab4c8394ca136451f4c81999e2d5a63fce6f1cee311a63ec1bf1fa131ee21184608b2b14c41d0859498f3399c2eb8df896fb0c5481c8e5c80c700d4067813b00c50976039825d0d0d2dde5be8b7698ef01cc0378cac98eb08dc82d4c738bfa107c21089bf056931c622284471a9131be2fb85fb0ab10cd61e38335078531b61528f3898d7182c268864098d3047c1738ffc98cf0f942064c5d802a438a626c3e90745312e4808258974b04dc5d24c1b84fe0c5a60ac2310b21304e0908104981f16f47d14c0d90ea09ec3564c0b839a07640184c098dde42724fac30b13e9301e082855e980734c429c8d3c97ff2ffc6c485d71b5d2ffe2ed85d51b152b4e1e98504956334046c6812f1a7520164028ad2953b17dc2fe88628c1317ec2fb85fd0382228487785588c0718243018a9c8c2b10b430a8ab096ab15d45aa4b5390962d4a571c3f907ea2b8a5eec0eb1ea12f6e2368c088f5f06243d74bd78c1a3c521d2c02b07492f561ea911696c703b45b14bd185e63d720afc62502bd2f2e17690ac978f14ac87e4bc3828a26ba5d7c625210509d61f4906080bf017c13a4a9f80de42d2480c0e12231016e02d8ec88bb30a945d743d387a61762008c12f00210e9600b83a48ea3005c3a8413382662a7a47cc8f912012ef61518faa96271db411344318862089a26dc0dd09b529ee76e8eb9203503de0c780f6904f097c413400b8d321ad40058f9694f3012c19383bf06a106be1f081ae94e312fc74c4a6984f216247df4819826e2062356c5f50d5926166978e169293252453489850ae629ea4a4c94914e229e44c2885c94e3174c5898985930a197453c4985930a15c4534865d14f21aec2b58a709757134c87f440f881e44ca5d1c1b521dd2e363078b8b89a243fa5c3d0b70879172e0ff82030b952e161f585cc946b120c51a4b8384fa089a5bfcb431cd60bfa5becb7d16fe167c5c24b7d8b3616745be4b7797062e242cc8b868d571aac6154b6387ca3e3a5adcda9073605da5a8c83d073e030a57cc52b0a5e091a57ac5930b1a279613c85ce91f311dc47c48fb93ca2be447d847915e91c562918714968b03a40d54b4384f608225a0c4e708463faa029c05500a6050a36cc6d90ab12cee7a48592963f06240ce48a787ce229a46dc02b005e236c7268352951b012c7b34a8b87b611341b04a898092060a4edc0b1035126ee11b913b0ec635624dacf3719a60bfa37bc4d10ded2686268907b096926367748a3e92ef) (ReplayFast.packedGroup 6 0x240eb80092012050c004828f101a0abc12c88a11dba088a004c5730cb207b40048709076a18b439e8e7503da280481c903d10e22902329d05906a104363298cea8013412c0a1810d12da287c75c814303b20734086828f0cb207b431582f500122ebc10785dd0c23184454ccc3306ea385a004c41b0c4a007442780090e461eac7b4805d1e16203a50fc96d03b2106c14781ed0c56057c2f28eb905ea287c54bc351087d287e846801d20b125b614781ed0c56096475c90f48c2738041ba8c2a88ff2d2c2678b328287050c89381df08fe050a086c10d0d76184a48dc0131339184e30990910219184e839810d0d760434848861291cf264c7e14613821a11fe3158659213104362b98575021a2784239d0fd14d5043632c810d03da11cc2b9857508fe2de45978aab06161d3c53584d9168e2b3c7e9896888e7043431584730cc218ca23fc57308ee120c57b44738ae604340f68473152e2c2457b830b0eaa198457f4473821a050c2b981ed08e62ccc556828f1cde1cfc3778a1f15d640e47ec896c88e715cc086814303da246c23f861308e60c2c3a7875509b21984563895f1fa62cfa239c47318fe39bc14785970e8a179438983ef0cc23f6c592447f83da2a64473847f1ce5246e08681430ae60abc309c6611d3911fe3a28bdb0cc22a8a0a1c57321ca265a086cf150ae615d408684830cb22c12086cf150aea15cc31290f10cb229ac5e5865b0aea15cc0f68aab1cde1d1438986a112362c143158b55095a184c0cd84cd0a0a0ddc1c2847f028604345a34f158ae6417c87885751e2a43f60eb9009159d3c5678a905f21e2075c147880d04b23b74111900911413c568788bcb20bd0abe0eb8f1505da203430482aea1eb3b7417a8228a0bf40e482f8573090628c282fc57320be15d4535505f8ae643d4765873d1cea0c2c3bc84cd0cc228544a2903d20be3b1452750f583da2802878c573132e438c872c5eb125d438e2ba89e0a11b02d410087229ddb16c42ad47978a7a42320f6c1ed0f2e3bb286ec0931f25415e05b82949ddb3bb482b865921ad435682d8f650b7e0e8a861c19f03090b1611482c50445423e27390c28c8f109c3234afb86862bea776c57503da1e5c0f6908f1dda435286dc2030e95435e2ba90d58ada29ca863d127216b15ec0f08030a14739b42db4afb8a460d2c57d50a19f66319a84cc01f12553a864808fa701be3a82847c1ed211e1e5e1708796a11f18ac0f6801f20ae15b44a346478c52191a846c4390bfd288651081bea10736a412a50819202179283fcc351a1204ec6ca507b868214fa726c54706823932838c4cf16bd41be1e5905988060ff406150579dda07b2828c0b703510a4e149822283db15b40f65037851e0d720f6c57303da299c45589dea0570a3c11b90b29e6315b45b84c8199022cfa63ec41d0bfd2bee7368bb2951b08cc12949f3861a030a34fd0950d3d1ea621e8e6d068e11022d7c5f908790b5e1508f3106010ace1e18a8d078d07b681582b313e6080c31387a90c560b5c82b9059206e40f467b85970b5e40e40f684cd18fa414457d4c7d8336196481c8ecb0e8a412c3898c7d202a41862b98a4ea0b315cc46e5057a0560acc16b903720ad0b5e4f9865905ad415e244903ca0a317e418e4741809a1d024f9c203023e0b9c37889f31dfa31bc2d785b3062d412e2b98a1485af080c31382d6856740ac32c8661056540de330902a88e715cc48242b38406189c1598473206e0b5e14c82e105ad40de27e8a41206e40f2239c79520710ace10182e7056640e45208473207b15cc52d4a418ae6290281cc57314dd40de765873d1cea2f5c2cb855a961315cc5845003883a400a384c4890ae61c2274eca6f14b629047658bdb0e890b5e74e82d717423c5c39142b385ce080c313811b003a0aca7fec56f12950ace1598ffca05715cc81546d98c4e09c413986d882370a9408d502b8aea1e545354205840a0c72808c16d1959170e2e285c3018511ce313875508e6165c18486d8a0073b947934e9d9d3a077445582a1003a189c10182db0ea23ff62af831c9ff317646cf42b383ba0aca3d9caf302c111ce269847303d9109621287b29fcb024c1a84ee7825e3b9a7ecc1d71b1536266c4872c9fa705bc14d8e5c85830b048154fcfa11631ca7e0d08b1f810b062568d2d08bd043e08782c09f8331cc21e4fb7834205fc0bc815c9f6b16ec2de80c29f57367401b4fa988361eca7d1c68f00613e66143828d01853e5e05a81a89f1f13a40614f83a02610f42108c889daf404c21e84410842107c76d8ed692c325841a84ed79dae0d427b7c2250442011c7b74f7fa12a3aca7becd2d1d652e0e1398b8299c317e46c14037806e33823adc0370eb5303e01b8c0e8f0b00dc3c24605806e18120b0c03702c131ce01b8c72981700dc6054b7d806e2df25a8c03716a12f7601b8bdc852700dc14948a3806e228a46dc03711b5157e01b855e8f6700dc3d948ad806e22b2779c0371de51ade01b86b690bf00dc42f4f73806e41ba2aac0370aa91d3601b874c8e4300dc3904f6d806e45027b4c037227d2ece01b8bb29ec700dc89e4f5f806e3f623cfc0370f3d3d7601b8f7c980b00dc6024767806e1d9a3aec0370eb93d4601b8fd285e300dc1784bc1806e2f027a4c0371f813d0e01b8f42833f00dc0cf483d806e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7420382dd00d2058a561c07d14820c9c6bf84a5125a08b415885f7179603d403e8a41064e0cb400d83e9062a2b7c5618b7b152b407454a4ac39f5a054c0a6817d0a1a119a553d0dd17f908b611682b093d727ac561422d80fa2904116832707d21e7420380e70efd08b6116892d0a1a3aca116c07d14820c9c6bf84a70bee01f4520832d005a08b2417cb19105e2c52550c9150aea15cc63f8aaa834b44040d2463d8c7e18f455084d1188e2a9a5b8c56d0ae62dc463f8aa88f3b34a43ce8e4f06da392a621cc431c720dbc71f4b07a25a094a56fc8050ae61ed2498c93115be2c1a5e0c00913c52d2663c8ceb1692429c15b8bc1039e14c45744c79893e34ba596c52d18f109be114826f04492ba62c98b2d0b192b7e19b833b15d124c619c833b15bd24be498856f125d04e609c8e04a1bb083c1834bff97fe25c286bc5f9089e39b2864c36d06ce38b2620ce2f06fe3102846c7b516ee3822841cc4106de38da46bc5f711ad41ee073905e9aa718646a950778182415a496d0ad12593e8682f8edd1e33039412c4d7385362c841228d729e033c242d38f0096bb2d742c64e9b99ca2d74435492d9d6e24b26b9c5fb169a2c825a5cf19169511fe23f8734990308fc1bd4c0f832a35ca44bc4ed112d2d4e29889851d36173a5a6c3990b252cd61f38590964f166459347d18fa2131258ecc0f02bd225e37e8e2690970e7c7d0447f9096225c2b18b1d08fd225e44b8b4d099e2cd2425c84b0ac63202425c89716bd1bf642586fd16a6133c59e505f9dfe0ada69dc65d003d1aa63548d3a95b72b6c5684f6187323d92778c7cf1bf931966a08e03057a371a5fec34d021926c64d8802d07512e26289840493ff0efc12a858b18c91dfe4ff877f22512dee5bd88d391a60da41bc8e3496f738b461d836f1c552d3e2958424966318947b0442597fa1094018479b8a561e6a573d08b15792426845890891e73f041a648d3987a0d8c61f43f587ea0fe44698ae689fb13f448983f511e52b8e5988c0091eb04c469f478f88761e3c73644fd87e60fe447a447989fa11e2469c73515c60fe44694b4980fa0e645e04b398bea0cc258bd13516512bb6576854d0a9e3872576cdc30a9637324e3cae515da2c5c4e38b649663370c1b78dc686f70dec2c7469f9de21a7a596c279047d2c064c2846506f614c474d49858b1e164403e8dfc9247381c6a282bd1b95246649289230ade246204dcf67013500ce01a8033000125b6106855c922b24542b88b31169213645bd491596722d3c26c8b888ec3261458087611865242619f896c88f311e42458471121111e648a847916592d9e1a28404912b113470e47358e6a2252595c5fb06612ca682f8e0e913b0fcc576489596562d9c26c88948e6b1cd444e8894960344141b18c2c881703ac20548a5914a11f42368b28914b2294580505f986a0da470c49059ebe2bcc8664477891e11dc4824be5883a2f9419384c8a0a741242af8bb2a097362c764826d10c540f60b789dc9907320c0f7470780f601dc3838254a073425c795910f01853f0e7a18fc3006111ce35d8472964b11dc2448b24951b00bc1478c0b151940960d08185012628342db849f219125b64b682b097cb10745f285c89fb3007c3314e999d3206fa7e1c16b16f93db688e8ce513ed269e1fc89a684df09bc1044c939f9e10fa587c1db2049050e0ef814292c7066c4b1496d8bfa324a3b4c96d12551b6613786d88c2b21bc3b446078c0e185246dc02711b5050e587908b02850e9601683a49ed3149c83d4c0780e2301a54ec2f71539148620f852092ef25dc2c7466b80ae19aa7aec0b11eb93d8e179815c9e4701dc7b6475da0a61d7246dc01911b53c568298f6280bb414c02e4c238c36308a3b3d0530ecd257e45f819b12bd2c3e8458b0e9e1705ac4df4877812221da768c3310bea1572123c259048e095a639cec91b16091e1438246957b31cc2908a40950b2af41858a849d431af47b34e9d839e07745cd4e738c5611a421e88f8914f229c2334ceb83ba0ada667c29b1ece07748044c938d1e2c82188c3111e792f061768bc098f30e447d845db8bb631e20e2c1fd0389320e1998ed0981f08040f3cb850459050e649843f03ce050a5aac18313a6303a5a3c52d1e45283e4548fbb1125093e1278a0e967f049c210843c838b08cc0e24b278b362dc2584c8831cd904e669d813918552c161f285cc95ff2c746404af79cd6094a459c09311652b5e6418222955b06fc26347d78fae2b5a44bc89709a22c9a551c2a9199d290615b81dd1781277e21189a50459235e2fe829f11ad25b6009897483ab0a7415a4009801225b4315867303aa277c50fc7d90bf6402a4efc00912da15d42b689e692db07540118573001215b40ea89df03da1c2640681d7051e39ac12c822304420bb476e43b582d63d0c0c1830502fe0414046851721c23d120eac1d5001218ac2b9856d21ae299c42e85730ada299c1da856d13050ed61da8473851e221c0ed82590cb23a821dac345110d0abe841825283ab00242ba856d14e607542b6857300120abc533828f03b6362c86e8258855f15b4004894683ab15b4004898282870754736400980121aec1574009876a00242ba814320ee261a1dac0090aea2672157c0090aea15cc2398143801215d42b989e0801319840a186bb0286) (ReplayFast.packedGroup 6 0x1022027c52d1926165401482ed05de013c004810d055a0c543da88d2855b002401482ef05590fee0768f8b148a0a52156c3fb13c5013e2968c9300520bb4177908b0df20c54086804f039e07741568b4f111a1a7c3da404f856a013c2fb90de809f0ad4845804f1ae640747a08184809f013c04a8b3a8d5700a414d9009039e083435588f3818207c47a5422383fa088a473c9150349234e4c788d28a5b00a4177852d12d615c44b848d38a263102355cb6f11cd14b634f85950a5a315c8048e9d0a2600a4804820d0ab6165c62b8e9d08d2075c82e829b05de1aac17f8a690a123f4438dc5750ae606945508b788d57165c1848701126914b6296869f8aea15cc567452d80121c6c2ca802905de0bb48048ccf03ae08342fa86250d5639cc34f86710a3214b238dc00900520bbc37c8adf0e35223625488f918811c6e18a82b68df300a417682ef201208343bf86ab966212a2309c3270b1916c67a981848b2b00a41778662847f08fc0258c888b07420c71e452d976e22da26fc9c71262393a24cc57b04dd0ade15b8c3b06ea38aa15bc37f06ce30f204fc533013d093e6968f550b9104e609c85150d55068686b843e82c741447a340f59a2a0f2204fcdfd16a601ec4c2402981ea198475b80f50cbe00a404f83d900120c54846409f856200a407a892d0bf6113c520801b02c62f2c15b81a116920614127809f1f5a22320b1c92d0bf6113c520801b056e12641d081d71ae6077c581816311e616542d89067162512660eb823f853e35cc76d8a5e82c7058c014ceb700520ac20f3c99d0ade265a014c0f503ce24b401482b7034205fc82290dd02b100a66a982b703be17f407a865f03ce24b43b8830704fa083c0148b851936130c11f4029856e0c1c107877104fa00a414f8127062a16ec0d18ce70d36184a11fc92d00121ed415b81c7215a0a7c093801b00520c5407a8edb02fe297c28c8abd11a61aa447c891911fa24742c1890e83cf3adc158862501ea24b42fe8499047e354c49680f50c4a17f414f815f11ae2ebc13e81e70a5a37e426f452d803600a46b983990a2627da26fc01b11ae41742898bfd154e3e842d8449989be1be44ef423f89323eda07aceb701e907c6060831882c734a482f8b1881eb24b40f880f502c624b411f852d205e203430487088a5b24b407a865d003e058c11f80090a5a278c2b38ad4847f08fc81787710e11177e5028adc847f006c016802f08f62d744c283a1047e02d456143bd93a641e207ac16301ea11ec496802f1212177c38d8315077a3822417c82f161a2c2a38dc92d02c603d423d80090f6a424c01789090bbe1c6a484c1d718e51c6e40287d70ac6246a2efc1630a5916ce4f7857113c514b63b882b0877b26744cd85991331050e2a6854b1b9d03d618a892d0a5a00240b185df06561c6c1de8143212603d43da8b770b650ef64968163077a177c195871b0652006c016834d11e60adc8568ed90cc63b1c4dc8c5d030a3eb4842824f111b02d4218471b9852198a2efc3bd0bbe0ac2379c5f50be60cc22efc5fd165516ce25687dd1c8916c67d68f9c8a5b058c298858d077b1014193810d077a075c5e58fa0877b101418a87bf219238ac1bb8e3483e3422c5204163925a058c0f883bd0cba17741e389f7078601dc04a808f1482177c7b4852d1782159c4cc452d80ee16c42d980c2877b07c40b1892d0cc6424c1de83d90c322b9c2968ceb06a624b40b181f10cc60ef41ec86190a5a33ac4418e9515ce424c18a802d06520cac7d890a101820fac7b684c312120adc5e881c70de6381c39a8571132d1bce4028a8513d62e7c379871b111a266a484c1e7094d14b61ec8c25078629041f2852d1f610ef684983bd19d624241a985df805e00b41958ae903ae3db45b18d8a877b30947fb8a410a620bc61228b4c83e3058c178865d125a01f4520802f03e2058c178880d073200241938d7f072e00b418a87b50bbe03d464489bd17820ef419d90c91c55177e0b1807d14820e6400483271afe1ed418a84ad0fba38bc1b38e3685e301f4520839907b2198c30c8b2c82c7177c32e85df2126058c4968b3919d60ac42fe85fb13720d34198908b05e12ce62ef909302c624b459c8ceb069a23cc1a88d9d1f9e3b1c19590ad0562297c2fb8c5d030a42146808fb2967340fc520802f005a006c5a38e950c6e2d4c59c4b479afe2e0c5a384a69a5302d405b85ce98bb274c76d907909852e0e1ec8b0305612d4e1ec8dfd0b0e02e45a94b038bfa17ec5c145df82c624b458182b101ea17f42fd85df11e638e22efc92d1606058c33182b10bf62f2c14e85fd01ea38e41a68c5d1d723af42ef90451a52089c0ac827d041216c40cf4e398662354e00e8a409a533eb40a9818497070cc42278a40960724b45818d2917052d762988b5c9a5f14b47684d299f82007c1a6877f20f61e7263cc27305292e0e4968b031f8210143ce8671069a417c0ef8fcb1f652c0e496903f148242b45c18663003600b4017892d095a35fc1958e9b160642145494b838cc6058c29690f7125a00243da83151aa60adc2ae8f7d041e1aa446a4b199706173c82b8430845b083c3084163925a08b415881630cba2f2c03e8a41003600b41f4858514be2c6458a83d8963317dc0168fb1162b0e8476d4ac3813e32220b1c22d00fa290419383e91586)) (q (ReplayFast.packedGroup 6 0x3ab46974053891e00a601481df02be0a6408882e1132a014c3708a4082bf0a4c088802302be196c27382c10222008c0af84e70846077c3129013049e119a0afc1df0046079c32c805302be12240eb86bb056a0a7425482ed121212b2176c0231722077a0afc1e70046077c08886250912075c85c84a921163df4644808d0126057c2e285b282bf075c0ef815f14490446088802985de195c014429380a62f2c4cf41118222014c856899e822312a408882930b29044625482e105da077c02982930bd60a5c280811115762ad424486bb0bbe2b4456c833d0a3e2b042f88a8e8bd73f7424445df83be0b845c880228b673e3c407448f9b1a123a2cac48903ae2f2c24344df9d5a0f220efc1df1d6e077c26f80298f2a00a226fc1df215a195c24444ad869a10143ee84ad09bd160e10782d48ab307ec0ff8c808a5b17e42988a96891b43541938f6483bf0b84011865905de077c0eb8b230ce5077e170802305de12340ef85138cb219ca280c2ed05de12ac7e044f399c6377a26bc33d0f8113567ad87390a6912a60298954891b4024246448f80a624ca246c2ef0913014c4cf41dd8b1e164429883a280a7014c455800900462e440ee448790ee02646c5828716aa0612207c39d0b7e16320eec0531156008c32c862b03ba19ca158cfcb0011014e02981dd9bf200220eac8ad0b1d014e0ee81d500a6077614c81dd05610fc61f58af485e31884847429385c2079e32d802283bb0b84011865905c2014e004862b03ce008c32d80230cb2014a0eac6590045014e75b80232012013c02989e10aca279a029c92f2012014c14d902d090e15bc14d902d0fa6402462b8023139a2764468819b081e270c27c81d480a707740e7829b205a315c0118fc105a613e4255404f841a2f1a011c02905de008c02981df1f9600244cf8053009e42443844053809e1984011804f00520bbc02980090f6a2b644cf880d045622845478ad115ba183c3e585970ab6177a029c02900460bbc56f802905de008c0298acb00a6013c149828f03ae096403f8023158e2b3417889531d96362c39f8ab30db60fc42b283b91dd22b221f8c333067a324c55c42f1804600a4176848f11d9014e0278293051e075c12c880d0462429401482ef00460bb402988ef03362a3c56e89550c1e023417887db08d212047e08aba85e3134c2688ac116a22b12029c48900520bb40118293009e0a3c0eb825905e2203411890a5062a014c4788ab7152239bc3a2871314a5014e3a787010eaa3b2c26b84d10e8a1d1c35087130d9a0fc4046848d0336014c282832107a620045a887fe891b23ac5a888e887e3069c45d87890f0e066c5698d8485e30c5404c81a7117625442468e6f0e8a1c4c0cd878912ae1e1c6c285010a0a135438042b78f462b32149c02905de008c4cf804f00463c0401189970aca266211fc19b12c9068e5f481311a4d008e6c68023009e068c2f581a305e200a4176829b18ae013c1778fd30cc208fc15a8c931f823acc0e381cf03ba3f0c199832b0e720c9c234816b0e4218042c685970526278c15b870f0ea618f44948b6914a62bc215bc7190a7614744f442938ae618b43a287130e7a39d415b829313990ade5758b5714a6247a149c3f113b108fe027866100520bb417787dd047e00a417782f113c6159c4f4423f85e208fc2cb8b70847f068c0278661005208fc80481dd042e0adc2f28531152a0f842c6423f809e198462b802905da11ec80481d59e163aca0d1c2f1034607546fc829283ab0a6c4da80c111e608fc0ea429380520bb42548293091e22da254c02905de24ca149c1a30b2e0bc45b841a385e20a6c62b804f0052068c25481df1f9615ec14944a980520bbc27984a885272dfc479829289e700a402781a30cc2013c01482ed05360ab462b82ef2012073c0ee82170bca144c27980371d061644435823b20b1144e0ee8c57154626fc6fe884c89e712b42798509869a1dfa279c47b06a61dfa178cd8d09e6013c17885ea89e73634178802905de12a6004893285e300a402785a70ab60834804404f8046013a15bd0090536315c4df816b1cb90ab66968e5c853f165c862423f9f7e17b20d2c52b0b1e1db42ac404f80520bbc02786728347086c804404f8052013c10d8215060e0ad2027c59500520bbc296804f0346075c80482b5062a17f42fb85fb053a0a7c0d2800920961ed41a6905d0c1208fc67287711f620f941f58c431fa2245211fc0930f1615720d2c1a303ae14b415a829f053a17dc01482ef20121654845804f21be08fc1a68ed720ba145c2898509030a0694049869f0f02245211fcf991b15068e01482ef0346002456d86ab034700a417781a30d3e16ca0d1c02905de14b411f8fc108d2165482e908b1b1240240e781dd041a3f0c2ad85210b2e16f42dd81a3030a13cc53e871b11cd08fe027852d0b2a00a417682ef056e08fc37c8ea0847f1654296804f047e00a417782ad00121ed418a82b7069a422c17685fd0bee0a7c17884a90b062c8458e8bae8b07145c46642f191ae23e42c1423f809e0d342ca852d005214ac15b888d05e208fc35e8352911b0bb41778ccf0df318942548670856f1d2428c8184847f0a7c14e85fb21162ba41cd823e809f14b42ca802905de013c0eb9009062a1be400487b5056d1be615a85f721be043428c89c1141a) (ReplayFast.packedGroup 6 0x8a2237c0650956245430e84a708de05ce48490271c6205ca237c4ab0c3a210403289150cba129c16b85210d1e1924018821f13a209c414a80ed045101960f680650cb2019423f828f0bce19742558479051e37c4237894c88ff019432e898883f729d41af8a4880cb080c33980650cae1c4c0fd84050c210fd620284ed1386227c3fb83f50e690b5e202822883f7080c33981ff03f6132c23f82d68e27084c2f3c20f1fe511fe04c84a703063bac290847f11020d1c16985e685af080c33984cb094e148410181a703f619cc26584a705ae11fe339861d0e2610744d28fa2845313b45268a9a80cb080c33981fb0452019426587511dba1f8c25381a708fe403416bc4ed05ad11fe0d380471b3a01ac67280bf1fa20b5e16b847e8ea3080c33984cb094e24ac265820303fe07ec45d8f7f0ee624bc0eb88750ea2004a114c2030cae19ca032c2291dba01943f1c9af030901961148edd040619cc26584a703f61f8c01b83cb00ca03d23f1c2030ce6132c2538521034e08a476e842f0c3a0eb40fd80471d0a10e40358031078e02fc07889a507361f8c23f895f12c6158c460447f88fe365a3f1c7e3138d0b5e4af8567118108a610186730996129c114861d0996080c0ff88bb0ee619240098eb305ae1d462fc82fb06f511be7bf89111a8611bc0c78189032635c46ca8e0502de3b52114c1a704521d4467388c30ae222fa114c1ff04520a540768610934f269c4d649c79a16331c4298d96938713b420284fd0fc6388a4dfc3e50b9d26f609d84fc934b0a9475849a3934627622f3c3170bcd044644e8110922313b45268e2690f317d4488446f9a8630d415c88791a1211bc0799086934300ac00b81e88ea31d44092499f9296253c2ce8946933704147284999900e3c5c12a49979c9200c40f28e4c880317e42008e6c932b1344760909c931f263c80a4847981a211a4c7cebf2139140e3148502911b0a9444649778a4a0dea4b5d059078d25964a483331f01255e30587da92ab134c4a9c4ff206631224a8cbdb0eb124d630e90da926714fc2a0804d02c124be4d4843e8ee718742499003108207a43b9859486930d041a48af2925b16745ba49299cf22c0248fc4151341171688e89f706660e2460b40f581ea10120eac2a1051e334c7f88237011a24740ea428d85423f244758ff1061a24742e2828d1ba52476298816b1bfa302c04988e48a070a94281491b8bb200c248ccead075123de3138841040612ac47b8b9a920b05ec12a45a593a216923e8c203120a42543e889158c3a24462fc85fd1ff1243e7bf89049213425446b490584063bf477b82d511d3306c6374713883a23a47f589ab0bf602fc84a8e8b05b21c4c76748fd840614ac18e48f98d1e0b4a47bc017087a17f46cf48f385423f22478caf1067a2c6a394c6230e5123b66948c78913b2b9444e8b6491d70a841878fc8857b0af401848e99fd60aec40980bf0eb5239e2508e9491af10743e848d38942132a324c68f0c9123461018ef6919b30844a4474d930a164c1f4874c9177089411481ff052a3a2448848b78bc60f1a455c3eb0bc922362138c12804308cc0104307860e217a43bc0930b29213688885930b7636c2423c31710e91ca61878728908300ac15181fb1b3d20961478cd2901b011c1a947dd812a211a3e9c1e9036a3cfa3aac16b06090fc61f8858c87330e64018404f809e1d523c0c0670fa51d563c085f90ea91f4e7488a0c809f05bc0274609934a18223c4c52b0f111f2e0b5817e8f830e541f283c28f4734a463341918322303c6914191831e06446a2479581b20344619478f8aaa326c4fb478b88f6163c11e80308f133ed40f347879dba0f223c0c39b1081079e2c7858d20d6079a3aac39b0576440c0b78a868e331c647a147479a5a048c15483008be308dc2f886f90d3e0aa46054311846e239404b80910d3e01dc42787670622073c1ca85908be308dc1ae88e50d3e025c3b381f10be11d161cd828b0846434c7f58745078e02443cf88ad18291d162ee8c1520b11c6e11b85ec8e3308f43b34713883a209475547098516022a380c5971e1d022e1cd8839127e17e404546f9846e3c3c2de85ec8dc3008c35e82b112891b362958bb28d7b008c004892b127215944a388af1ff91aae2b98f308d430d143c742bd804e2a320e2c52f0389002e15e800a881f14c420746078886181a34fc53116990ed601583b48cd7422c861464980463c9a31ec03f0cd5071615381c48c1321bc3c0408b8116398c73045ad818216b2302c60d1755002e134800a8be3037c79145eba25e122400b801b201a177c2fd81751fe1177e41c8cdf0745171611b8fcd1f6a0dea2e0c0230ed116fe06083168b670d2c1a1890482e710740b98c7c8b2b005c6444425884a17f42334501804625d2273c84f173639b41da803082e705cc3e844ad846e25da042c0851ef512a64f5835f0fad123e7008e0306de30aa244d12f00962392177c02312710bb64da8f2b0bc90b8639c81de85831f3c736429d921e0e2c47b42938bf2188423341e7872a030a0efc1b91f19075e5448a5e839f17042df80c282bf188427389de8223101471040538bf61812027c39b1356131c2fc8649057500a67c0800880471e54011865703be008c30f80290536315c75b9009039e075c027820d1d46014c0b589bf10be))) (q (q (ReplayFast.packedGroup 6 0x37146e183d508d233d428b83c119421e3433f86930d3213740568187029a014469981091faa112c397857f0f2513761ba8c00830f061c0c4877a848716241214365895e0eaa1a7c51502a62694255409d923a027465089c30199041e7a98ae2813b19dc1df8107013a371c1f084dc813b217c0258677077e02748428107064e02b41a78a79093e128442e81db0b460ac444e8dc6820f37246e1810706ca1b3c6e041078712041a275c3651b910f3e6e48677028a01ac02383651b81041e6e48dc51802041c1c18dc6820f3724600810707760f3a083cdc91802041c1e7c37d1b81041e741881d20261e44292834c819b2b8c1e78cf5019a03cc6998dc70cee041c77f43cf844a33d406680f31a66271c6e38f6f020f053447e40cd819a19ec6e440cd95c6271c6e380cd19ea145c33b80471ea602b46c0814d1a66370c1e781071b8a0c9c41589ad09d520ae0c4803b00a23b9c1d6882a89d701f46e384f509f6372c1f384eb1aca0fcc397c05519ea00ec33b872f04b6030a083c0cd00760ec4041867f0d26041a4e3cdc706ee37024d6c9ad1b8e270e1dd85a2935b0c9c1f784431b8633d433b836b15c637240238a7b1ea602b424a834f194236040a683ad0f1a34cc33f86991fa91b3e4d6867b8702371a084ccf500760fbc28b8d3301e6062434889c70d2604244e183ad0f1a014433d846b0d9e316c5ea8dc2938734cc348818919ea066428b89cd1b820ecc02884f5138527366998e8502ba370c8349030938719dc4e149c78d2233d406485170cee19fc357878d163e0eb427a89c395de40d2348ccf501e600ec28b86911fa9168e1f086770b4526b61938047179126ae2578e8290bf0e1460045199b9a098c6de45178cee04b442f8d810356217c6c085170a32371a4d4c5151a26269628a865d03e9145e42f8d81025a19dc0d5885f1b0233d44d28c01027e145c6e449a586ee370409686770159265e32d81f092db0d9c6e0485f90be30040968677015a24766e083671b8523f61c08dc88cef19dc42bcdc706da370a3bdcd6510ae34ca33bc0e101ce328460088fd1ef603ac6c080e1194233d433b867d0ef523f607380eb1b02300442fc13b19e90aee04c90c1123a0e6c15d8cdd0b2217e42fd85f3046226ac47e885f04b1258e0b78d48925f076c158491d82da10ac4d5404f809e004a48ac1cd0c111e3e48a82730f1d24566c58ba3216524467b490b51c99230e4b188c2921f33b41c28ba89213008c4a648fd93ee3cd426148f7939623f404c81db212e392447b899691fb0d042938b8e91ef328c12344898ec61222473ce79055d17661c48839123a17620fcc1f91f72164246ac08d2226270245fc22f04a922ee0118a74912b0eec741840520420d3243ece29112a351a420cf6b1f6911761ec827d1cd60dea213c45d08be109c7a7447f88fe3532399c4d30e662f5a3bac02312911be60ae8e848d9b0f8c06141058bf217ec082468b8d160dd41b68bf08d17369c1c28bec8b9b2f141678c008b7312bc27645a780622bcc3ba43f187e2130a256c49b0b491226292887d011608dc7e688391ec21d9c4278f1d1fe21be473886cc87eb14943b182370d1612b440984888453148c30c896c836723ac2d84041808206c617988e68083210421085fd0bf217d432f89d3034e010432b84410cba1f8c7c181ab168a02d40d88cd3045106c62e68013197206cc12c40418bea197c4e98421083610742fc84390aba155c13e80410cae06c2020c9d30aae01040d385b90b4e3d1c1e586350fc60fd2442c5f50bf2157421085fd088206cc89348418cbe1f4684589da8f8b008c3ec89748ee707940e980308ea317cc2fd8dfb17bd1ca66eb84471a691c4e2ff81b902023dca327c05900ea0f543434649986230dc2588bd88a27144c57f8b328c47197442e43dd87ba0d9c1bf8bec8bcf06d401181e88bb33fc42fd88388b5b3d942d690648b63022c2928c75046e21f434f8767109e09fc7f8871b1ce2193a2d2c61b0c6d0be617c904c8a272bfc5a541419a5206aa099cbb70282144c099813d177d144e0a08ba5175111fe638888488f308c412b446f9832379c1b48de488af361469c8135183d0f766d1837517d50b5e5a28184845319c43a4865f03ea06120fdcead074507d64e98f4683c702d47bc4173a016078c80b4111997e2e5c1b78cc2818f0f7c1ee8e1a80cb07b403281730c461ca442081f50a92196432b84ab08f224e447b8307165230d46e48111018e02644d48228818f342401a83ad057233140638db713522f84506832713a63d1c1e341f582e6195c289417382e60b5c0fd40c783ea031c22b86b2860f3b743f142d79d2a243c4a64229843e23545a2907e83f705cc265847903f638620b9c0650956129c0b988fd189e1f4430e8841122a10fc7b78307005a0a946ce8ef7212a08a411387231dba3a1405b87c48453199478b417380ca12ac48a81730452129c76e85b1087d08a60b9806512563b7425589150c3a129c21f8229043216944cc82a119a60b82114c4ab094e24547b7843e82e7019425584a702e618744208915087e3dfc16a902705b638c42ec8eb31d9e3c5c4408fd11ee6087a0b9c0650956245425382290c3a05ca114c46f00ca12ac48a861d1082197425382d70a421a3c0188af313a2269416d90951fe22e8418b80c1081a) (ReplayFast.packedGroup 6 0x7e482e90cd0a621494314841b212e0fac728888d19fa0d4427084e5090e05da272cb410e8a198a270c8eb206e198a1f5cff5219a1e6c20d843f0926012c12c8525066b0a3c33941f9a19a047e08f84951e5d058620d81611da63fc411b81f902de05c4384900d1ca201342f54161862e201c4cc8ba11e2e02e4060827f04a613bc2c88c0b195a05b45ad411d911a138427284e902ee0f8c1f583e7016e0a9400b80250056414419a87a51d4a3cec0b09009023a31a43788dd104260d26129892a823b0b9c08e43358c8e005c03583350c6a184219ac01700d617bc1a483351b390d261a482b1047e1a2a303c28f0cc517be5fc8662869300b400b8025005614f43d9423f847e23120b0c3490a7a05822e8cded1c020c7c6c845ad8042004a2d1d08b088216260238b9a885b10b43038b3c8aff02d4790435386a6012c12c45078a0e36722b7c7b5091d156610b85e48a5f159c568452d88e20d8228cc5250b1e25dc69488e6830f05bc0c34517804628ca285c8cb16b1141e01580250f523cea27dc16b0d3e37f43b387370b1d0bd601182f489130ba4011849300c906ce0d9848886c30fe44aa425ba2620d82102c25b144107362978204838b07340e244f9819229fa1dac02507691096312842485830b0421e44eb8a4a14b204fc52b013d1376087844b8bde114a224c2a1019626ea203c57b05d21874292913113963f2c7c0818f126a15642d683271235091e2bd81db110e24ec147824721de4202201caa506162d7a1ebc525226220e43b18f730b6244ea1d9c9f311e50ec61d98a61076229744bf86bb0ae2296a1e7ce7f188e1c044a440838dde1bfc04143b392fe0ec452e83b3115e284a1d9c65d0012298a1d8ca130762298c32e856b14c10ec64bf85690012159453082371276296a0d9c8f703650a2614488be875f450c27c436181960fd21a7c51503e90a760118a128517099c4b7896684cf159c2b5896883cb295c52481e5144d096e0278e988147008c04ec25b013a028a12dc25b11c2027604e88c684b7096c46e8d3b1171096e12d865d11c5096e3158009118e2364133825b11bd099e47188af0ade238212dc56511c502762b585710139079684f894883bf3a1477f854683bb151c29f8527216906d614e8924833b008c84c418f9baa1502077c0b901761742027c02301de1984027892a81df008c07786590cc20a2c0ce87090cba0264004894c81df0a3c077839700fa302c12c8253012e08cc01840efa00e0e6c0c7881f072e0e4c25f807d0056005c1548f15060a3d14795822f0122100c12c906f0cb219845be81b509e239f4314812101de14f40ef821b041e3bf20dac659002e00ac78a8b7d0cc231b40d3418f90de063c72d886f098610a40ce8097057906761e388b7117e41620c7c08b004606fa0c3ce67060905a60118a06828b3ed4787410989261692083c95110e103360ed83f48197149441c81d303ca44ec1d080308193261c2b9892f14d5029606481ed014a196c54040a5814a295406582b11dca281c3f0800918fe0c2c29285970e9e163c62984cd036a00c472d8a188197029452a841d14d607b450386bd1cde1cf473a865b15021de42668fe31431029605284af0cb607b45408a070012261c50c8c7f046e165c0ee81f12001032682e8990814b15cc5d88a6a81471964470409d91ba1aec46f4087809a0d42041c41519050146017801b03d1010e0118a2e807701446c08dc30076215c22583cf028a3a144d4403b9b8601446c08d33089600ec22184491b92054c76e80511b0232841a780cc8077112c0218cf5013a37146e180511b02028c34b86dd0cfa2f5425780831b9612c46b280a502f6328401d8086814b01446c08175002e3a4408440839b8634cc02180a30d2e19f405280c90106041c6b2408380a2360467a807902f63d246508dbd0076032c04141078a2e1df2052cdc3013a371419283d51a66010c0528aed06c103260288d810cee06a47ba850b0192371a07bc2fb15f9028e04e8dc51b8634cc02180a5064a0f541b08cf501e6145c33b80a301ee44546e58d651b7e01e474b8aec814b33d4079809d1b8a0c941ea85170cee1b4436a86dd1d3e0e3c89080a301ee445415c8dcb1aca36fc03c8e97208642ba021cd33013a37146e180a51b8e041c6e083b3194242c40288d8100863a3c27541079b8601446c0837518023d4c08440a5875a02746e28dc300a2360433b83b1075e32846e0804b210a136c6b280a501a630047a980c986d63722052c18f19ea03cc6e180511b0202746e280a50d2e1a64352864f02d2096c2588dcb1e720fac6e6826304ce36f41258dba814b063c1f78cf51b8601446c0851717e611240838dc880a3014469980a5019a32846e38dc315c60dac0648edc80a302940288dc709f6035c0c68517030e1a64357819c830f33d407980510a2e028c6e140c9829a3722052c91d030e34cc67a805109ba3f5434c86af0a2e03240528b1f09ea19dc3488ca107821d242028407051e0f9428c40c980a2061c69984dd19ea03cc04e8dc507ae06340cc80750a2e3bbc3f780c9019e36f46508c0107821d2437c828f171113762268dc2830f061c225cc0106ea370a0c3cdc31d0a0534084c3711b9101460288dc906e2370a028cdc300a20db46e340519b8625b46e583e30a0e19dc20383ad013a)) (q (ReplayFast.packedGroup 6 0xfa429587510f5a082415540df811a026406f8cdd073e2104232426d82f6024c11a824b0b1600c473d81010bfe187430c863120f9093e32b850d0cba026417782c505be0b1403a806f02de40245fb83a9179e0a8c611824f0dca3ef41dc8a37067a224a127c6c50e16093c136874285df01d4039887b10fe22247f7871f0eae39fc14e87f302de1874150891885c30b1416fc80b05a7202410b8810858b01d44118829104217a440b816f0ff90aae1558aec856b23ec76e84a708dd0aae10e810c854710fc806841f07510a666528cdb0aa23342149c06f00e62e4c658837d195509b67dd885a849f01c403a8faf1cd220b210bc07500de01cc7fd83b68387008c3f241c1846e3bd449f41618bf2108420e841f0242177c43b8030812b0f0c1e5809502c106e603d807d017202ec36b415f802a01ae0118ba6802b005475c905d1d65007e04c80f52239005620d843f20ba3ae40128d2d00f2057c00a801f00d606e40e08351066a211416b82588383417475c841b013223e416b81b480d700940048ec71d7241740af87b5037201ac04c8a0d05ae41545cc90b283733b1c82e815f1fb101ae012815f062a3b1c75c82f5083610fc1a88335008e32ec3548ee0803f3b1c0048eb905ea417420d843d1a5a006c290801f030a274c82a82dd1d220c642b78eb91a5a4174763841b087e0bd4004801f030a41544e9801b065600bc03c816f09de44dc21285ed16fe3cdc57688ba803f05ec76e8ce711de3adc04e40159d8e3ae401282f5083610fc82e815f0cc6007c0dc801500360c9c43582a30c2201ac77f80db0fc5005620d843f06a20cd400a884511c906e60af8ec720ba198c00f8eb9004a0bd420d843d0132283416b87e320aa3c0c669831915be123a0afc0250cb6057c0e081c3042e3ae40dc824f1a5a0b5c00a8099049613ac17881f8849f085c75c865b1d6506e610b8eb90cb63acc20d843f0372085c75c865b02be40fc01281c103861884011801509d62584827810105561dcc11a82528373085c75c865b02be40fc01281c10386195c310841b09ca362c347809903722e6c01881830202121c68d421783820bba0e1c023075d07060af82370cae196c31080250836070427283110d3e19640dc88450ece1f3c75c82d30c9a070c40741c182be07040ecc6590cae31ec3b186728383057c63d8657004a17ac7fa81c10cb207644dd867283b3188420d81b902be17ec15488391ee610fa0e1c66f1fe20aa409141c1892a093c178415f8cae002401289091d72057c48486591d72196c310802508360bd40e089d303ea070c44e89b107d610fc21e8f7d1ea6227a0e1c099078e447419f83aa8383242432c865b0382283420241c19212196475c865b004a106c506889d0c4226c401182f51b260fac0cd8a62836b3c7c12c4177804629b2090c02f01bf14cc06f411f80f607e206fc23503f10246018884f2215009601280df023e0a64026862908360b8421f402581be076414c90cd0c52037c20d81b9209206d40e0820302420b7c281826d004a047c763804d20ba10fc02982c5012205c40bb866320da29e410b825482ef19644cc83170782070a048c121004a18a44538177199634743319059078e024477689f284db048401287a50532106c5cd83b52022121a0e0c1b505323ea485590a50bc641743e741b588360a64824811f152d04766c785391af9037e67e9097036a0a6402686290836037c1298259009607042e382030589037e84b826d036a047c53c804b01be0a6482e8ec70c52106c86690490b8e0d4409083c101320a4c08e8f290ab5047608e83ec852718a42a98467220e181a136c41b212e06d414c82b520ba3b1c026862904ae09b4866904910c6135410286631aa229c4149871d024216147ae85c289ab18a41368863177a33dc2a98fff058a198c2e18d5120da23540ba43359fca10fa162c6290242223407b82de836b06d4290841b0532047c763804d0c52433429a81c1066a094a0dac11f05320134314841b219a135421f411f83b6425c08f81210b6633f208fc299219a047c0ed90970a523b1c0268f2f092210641588b0f069616cc035888d09b603dc1628b0712762d140b6816b080a227445a81b509e623ba0dac90f1a562fc46d681310369136e3148299219a14a408f81db1e5e2c3c84b85b3111a0d2c03582b1083212442938ec7009a1d4416f825915ae136c169890108e608fc7d380b70b962ffa1f5d06d036a387a14ccff509260a8414c81ed14350e6610d858285471774202416180fa0e62026c16103b201320fcc58f189a164a026c1610046013415080150dc23b1c50d4015802a024c2ca8ee511aa11e45a84161a0ba013415282a30bf6058484b8cfd19ca164c3d2823103f2235441e88811d6507e602682a3054a058467e8ec70f4a17ec672858d20ba1b840d3823f03f201ac34541f996c6312a035cedd1e3201aa0b0c04d0bf60a8c15282a102c20bbc20d843f03063394126859282c3013415182a500f200c415085fb1db6408c7888d8303da14bc45d404d8c52106c86685330a6241741f5804d1da623ac4798845006204840b08be2809b0fac7fa849303f2417486685310a4a14cc011841b087e013427584e5090e05dc44680310e0e3bc2243c41b087e417404c903f141a1c847818b4513fe0f1a1f5cff50926) (ReplayFast.packedGroup 6 0x1cd411a821706161fca06fc05b010e01c4037816d046e12cc12088b517ee0ea41968e311846037c6488c8f06c6325206fc65701bd05b604f805b010e2a7c0b9816d02f2195c25983a91846037a0b6c2f902da068632b81f082e701bc03982eb194d05b61d381fb19a6187430b8650813f195c0b6805b010e027c0b98a9f05f206841d381fb19a6187432841a1810e27b20b9c2fb046e05f44e983a6813f021c02d816d02e601bc0bc88b517ee0ea41d382a3065a0fa44e9809f1c62308c0be81a105fa246430c87ad1cd60a640118a4c834301bc0398cb5196618ec654417980da334c80083e91f3105ce038806f00e612cc2868237191905b6043865713da021c0378075180e01cc65782fb199208dc02d865d00de01d40398caf10d213bc66c8cd70c7608d445840df80b6197417782c502f2037a02dc087200a008c02d8657010e05cc0b68a1c82e701b403a806f00e60e6c15d83c7195e16d4506416d80b6195c043865d00da01d4037878f101205b40b98cd882db197402d865710120ec404381a10a1a13041cb865700da19743c781a102da01bc405859b19b6134c3ff861b1816412a0d0c07100de01cc6038c8d073609d464b8a1d101205ce2cd880a80b7195c32e8087053a016c0c0880b0ffa301c038806f05a60fdc1cf840b1929016e32e829d05c2068402d84bf00da01bc03a8073010e32bc118883d109627043358543135e33545ce836f1999016e0d084230c3605b40b9865d010e01b47cf83a104ae2d441268479046242f402d835504da126c149425783423e7c1d0816d053506860d080bf016e02d40b6825709860e8414dc06d18162352136c2d704a9095e043807500de130466b87ff04ae19ac7bf425780ea01bc645844d19990686043865d00ea01bc03981a10bf212f42608caf19ae16341188ccd108226fc66a8257212a06ac6458c9d089a3c9212bc06f00ea0bcc66041a1810e19740d0824d04ae163c2c68231073e19aa12bc06f00e614ac3d6826d04ae095463b8cb50416154464f426d8a561eb403a806f0b1633642a58ccc849b01d4037807310820934657858707e109361cf827508ca09520d0c087152505ce043841d1372195c549841d1d8e26e40b984c311ae05b421f82d711aa06d47b94173817e2a4a081c0230f79021e32b865d010d027e038807500de21b4414883b1f5e1c0c37483b906660cf43f481731131021e0438099013e040c11a81a1053a01d403782ab0dca0ad211ac07100ea2224436882901be3ef476386e5177620ea0d0c087013e040c0468093013201c403a8073046a2154126887b04723fbc26c81a10e4d09367f8829b076108d603682171fe208dc2fd82a90e9a0c0a10bc07504da205c2f48820820701c403a887f116221944058fdf09a21c0c382871f0eb21de43fd82a121ce0c147f88309049a283c63591270f59027e0438099013e085c081882311620fcc11a830906161fec873880a846b085c046809300e201d40398d771ace35d413b83170c2a0f9c3cf4103812602640818099046a0fdc3fe423580e201d40398d771ace092c13a8d690bae35ea10bd01f1d25040e03689630c2a0e944ee84cd012210a47188fd30fd201d4039810310421fac307830b1729040e7de82170dca2f343fc409f810e024c04c807500e621fc444809f053a258c30a89dd10f612ec2cd8fef1c621c7c3f98757188d027e03684c9085610a4048829c810f195c32e8087020605bc14e816d013e05bc04c82e0813f0234049809f0b1a164c11a875b0c11040e32e8657013201d40378103053a0aac372880b056b0edc3fe42ab90021b1403880751fbe2042081c0870cba195c049809902d607e408184cd09da3b1c11c82c5049e09b4454886518a220d2136c07100ea01bc1db82170dca33bc430424f80e201d403788b110da20ec1db8fc720c508e6038881b10f621fc44484b710a907e604f88388207021c32e865700e201d4039810310f621fc44488551fde166c393823903431c1441f8faf1d8e010a081c09900e201d403782c50206186c76381a1116221b441d83b71f8e3eba0d0c1a110c2085c43241a182d6024c036807100ea01cc7ef84d10e0637a4374871f049a0bf417d82331f7a283c7a18f5f0e721512081c0df034205e417287de81bf01c403a806f116221b442883b71f8e3c6a043c65d0cae026428680df049a021c17782c5020622d41d383a9018200b41968edb1c62308c7f387e902f305e40d0c07500de0edc10b86e50d8a1d0a0bcc07110ca1fec32a884882070b140b782de810f037c32b850d012624540fc865701be272c0e3865d02f6024c04c826d0cae143408180871005040e0bc861b0206119a043c1790242093432e806d00e6021c3d686190a56213488887130b7616f401b81a11ec60ad20d0c65d0cae18d4874820f02b20ad2043c1c7049e06841938086849f093c3fe426d81320484046809300da05ac0a28f0d0d6e1eb478e80371f8a23cc3f4826d049e1f0a136c0710fea20c44e2885a849f01d4037851d0dd60cf42b1883483f3272c32e808d00da21fc439829d028a158c3d640df8cae1974036824f01be0234049809912c605ac11b835d028a048404f892881bf093c06f802d1629037e036824f139629e432b850d0cba407c049809904da094c78b80df0c1205e41d181f90182)))) (q (q (q (ReplayFast.packedGroup 6 0x311c1e7808711990a4e02d865d00460a145278a5500b624d42b58a50850b0a14011857114a9043e04f830b147a2934087847508950a1632e805a82130ba481f810900c908f604c8289063625aa055c763000d016e01180ab20c2016a055c05b125e02aa11dc2a113e60bfc11d80c281d3165c2ce80e882eb23cc11b85df061a00b469b40958a6600ac11e8095102605d213ac02314dd08be117859f0b322de212bcb6b164e2db2117c92d16e50086010868c803f134400f41e989a207a2043c1b90ec6021a0f4c4151191079e046809311e60a844f98ff119be05ac6fe41cf82060ec20dbce49004602f4089c3f507ae3e02066cbe5087d01ae0ca844d022500a6004862b005201ac0148023127200a401180cd12550326315806a805300240148fcb019102561538d58805308bc00481cf0cb6196412b826d004606dc54481e902fe00a4016840f06823d1c04a4029845e095c0e781b703da196c32c826d00462a240f480090a4a1f3c31580291e86213c602864b0bfe129485b81e71fc23aca117c25704da09d40e780c903c2297a0e7c1cf0192078415841cf84ae05ac03c81ed001200a46fe82850f16073c047822e850b09d4004807904ae05ac0b78029019242d47c0873905fa1232064c57304ae09b4064427584ae15cc136802305622602117c16b00f213ec11e82fd045e00c2136c1d90011095e280892f0ae6091e0118a148193008c4c040298cb6095c30b80290c3e008c51986590ad213e2014c2570c3e008c06485d310b2095c300861f048e0324316873f0dde188401484130ad20902064c25700461964064402988660ccc014425784ae185c011865914fd095e30b861f0ad622ea127ccdf1f31091e31086170c6508e61f28f40846b2f841a9422f8e72137a0e9c4451abd050e23f824101ef050c6a740e198aa355c09a8daa817b001c42e8246800f02f432c8007071a1aec443893b051e076c117825901c222ac17640e187c640e448040bd8bf61f62025c0bb09e1001e00380bd1c920a8418d89330a4e221c14781db04b2012c5f182bc817b001c32c8e49110e0a3c3ec81db0bf217cc293825304b208bc025846706320172003c7d901c2001c32c8e490cc21974239828f03b602f4027826d04ae093c0d480090dfa2b82070c5fb000e3b4c2938e4911663d0a003c659000e07c432e885d03da2532003c5fb1da6148c2fc81bf0cb2392433089b50cba130c79585e5000e27cc07080e704b2095429e80f703a61dfa003c00916fe001a0e9c1d3094a12ac2008239046909b623486a10c65096e0278205037e3ab41c890a91f71095e148911a849f3c1c25240efa26203ba126c525046e42fc7b242418046290a11cc41f1e9908d66368772846325d447b8938800b0014344400d800a003210bc0050c7907ee0028ede83e700141e941c3800a1cc20d9c0050fe105e6002866682db0014342413b800a1a0a09bc0050d0d02be00280ae8227001478241119a520f644df83e5035e16a2081c3f9139103a688888ba81bf07c427840cb8aaa156a055c02312f902a632f83b0814f195c04f40a18b5a3d0a04fc02314b1022e22a864480eb03a479640738276143a038c14f1a5901be312874a80db187472f405b8046295a010d0d12135007e04185c50e1e3f5a003c6fd0eca22ea002c01f03da007c2ba800500461eea002c10300da1d4c02d806f0616311c3bc8597000a01c463a8020800b01b439f801f1cde1b24361805b0aee028400380050156029c05485a10e561b1c34c86b50d8207cc15f8447022604dc142832080e3007c2b280de80df007c037856d0f5901be081805b00de22c40118c7b130d01be02d8103115e19643db406d80461ef403787c700da016c010801f00e21af43ea852504b63c442ef407180421bfc0bc406d80e61ef4038802100b6007c03685b10d7a1f52039c7bd00b600843b181b280e307b400f406f80e2008436d805b00da01cc03a808b01961f0c03787d4811701d436d808b02da200a045c07103b6008203ac08b004101ce37f842f00e501c621780210386027c03a80710dfe3ebc01086db022205b603787c2813f05b404f41c38562007a0d9c01f0ae61f520bcc05b00e201d400a89630f9212e43e64173872a1f042c6408b80b601b4045810282db016c00f806d011615cc401411180b6007c15886e110b6258c40140df80461f52037c07500de403a04fc6ff00e701c403a8072810f08dc0d9851880e71f1c7d787cc80b7002400f402180461e8200fc01f00461e0a00fc1c30cbe008c3d0810300b6021c04f86570cba037c7dc80870306027c32b8087014200140378073003e0bec8598cb30ca205cc6538b4509c618d464c8c87103232c200fc02102d6021c02d809f0cae197406f8111016a41ac7648f73003d04460b5808700b6027c037816d223a3db43ee80471b160b5c179811082db195c32e80df07763baa06fc8f700da01d40378073078e32bc6038daf046608bc07b8b05199233647438cd70c7622c42b88898813f021c03a806f013e037c0b682eb198105b6043806f00ea037c0398caf046608dc60380f71992016c0b684cd0cba195c27784ed04720f8c76382c519aa093c1fb830b0ff505b606f807500de021c66b8073195e08cc11b8c0701ee195c664809f0cba05b430d849b030a109c660416d80b6) (ReplayFast.packedGroup 6 0x7a44bd829702ca055a010c037011a376402d86590cc2033414d83b10eea001c004851f0526439c11e816500420a9a046c0370cc21dd400380090a3e19641498389040a06fc19784cd0a1a2fec18090e705de17dc14e85570c1e0a7a00ac2b1046e005427c8037051a24fc800902b07d2161479589b70119005614682b1012e176400a4097812e076414940978ea608dc15880e9188e058414e4015812e016c37f80a505262504155801505363ebc0b28d48814b1d8c0048c7b0ac60bba04bc963013d024607381de811b113c456407f811a152c03f408d83a60b0c2238e58810f3a040a1407f8a9a1ca2027c9eb09522a1441b8804809b008c15a40378cb2013c01b86610046033201bc04f006e057c0268e49022500de330808d0cb23c241778087063600dc66988e505223cac10580a5115a16441cf82bb0ec900de330808d009e196401b808705420c1418d81e70bd601fc02480bf01223f440b883a1057902460278659011a00dc043831b03ce17ac02484eb02e9021e046804f0cb200dc0f887ab104a01fc4b181c10ede0e8a03fcda90bd500de32c807f03da0704815803705123f9c1464037812a025c1df803680ff0a44823404f811a19e432c8023009e0234330830900fe09341498f0905de00240e3851d05a60ec429d828d0e2e258c73a8c6b00b501fe0e38023009e023404383090eea001c004828d01220bbc03f816502de037402d407f8eea01fc02d82931d1a0e2c153407f8a3e061c1c481811d1a01fc14c82df0dd50246011828d011a03440b7809081a3013c01181c70eea001c004805b01a2059406ec29b054e105426b40d1811a0246048830481570aa43aa40918542264a027c023009e02343308087051a3e4485982f90bc60482046c023051a02ac02d802301220bec043808d030102ae11582370122008c14682fb010e001c0048775030201fc05582a681230bec0438f91013d023611b800705ee08cc17d827700f6198481e8659074a023404980bd155a02443c2834d0f3e0f9c37940ab8a3e0e2c84d833906ad021e14780870156198432c8ed48157198404f80ab04aa0bec7598087810e0b9c06840ab81a219841878087013e008c85280ab011a079c04c81ab017a05440aa850881a3021c04f86610cb20c640f8827f04ee42cc12982dd0ab102ae043866101a206dc05581a9034e03741718cd3000d02ae50f80aa81a3198406880eb10ba06a2043c08700460bb2068cee30bc9021e043809f80460a32043c0d1010e09fc2f2408781a2198404f80870356037432c8cd304aa0bdc01180ab017a04840f24087a14a067c32c81f1010e198406890a51d6e1964055819f03e20a84090809f017a079615f834d1c1a078e1c28c2c813f42940688661135e3adc0cf865903e20a8404f8121a056096c4fb409f8cc219644d78eb70156054c068809f057e0d3470683811c1d027e05e809f0b45034633080eb035606a485281e51d6e19640688bc302a6078c82c86cd1de61dac22f82e10c6602f409085a283c709dc85981e281a3034413d822681a3198407581a903ca196475b80ab214a2f7482c86cd1de6030c18c83cd0572034405e82370b21034615f834d1bd6382c7098e11162e30b4131826501a234f468180f300d5079633080eb0352196440385bf21660b72066c28d017b02f400a8707019a0264176804f09da06fc7fb88b7036a0322066c2ed054e005412382f10eea02f4004851f019a0aac3ba805b0576105c1c58f85052e0792066c41d02de0332123c2ed017a1dd4004851f0622005415082470576079602d877503ca0a4c15387030e0a18341c5871f0eb2190481d85808623005415542fd8e5a016a0bbc30b0c090026004817681d3002407442f1801210b20f2c00903c908fe004823e85df002445d42ed8012286a170c009112d0b7e00488f085a7002489142c58012227215fc00912610aee00486fc856f00243da42b580122622158c0090fcd0aae0048a48854f002451342a3801225c214ec00914110a6e0048a3885330024578429380122a0a146c0091299095e17d8806845f08bc12b4285883a016a0eac2a10bfd05860ea828c823f107420f85f9023e0582136d00d00b5091e20e89b281930cfc0644037984a00da0f6c31b076602941ca85ab07fa0fb20cec4c300b5043e2e4805a820f00ac7d54105a1f6016a064c34709cd02a60828f5e801307b400440a7862a050c4f582b70fae133c3b240a5863623cc11b83b31d2e2cd204fd01302410026052800903b6027c0119072814b0ac4004409f801224bc004862b005319640ce40098ae6002401180c90cb2285413690e28013008c4c08023128a008c5008029014a008c0048575048e258c04f86ab115e2de204fc30b013d029600a8477204a2c9204fc0150e9e144c33080a48053008c3158029001228c45d38981142a120c4b1809f00b61cfc04186ef146a288a04fcecb0f6101be03784050459021e0f38cd280b7008c04380a7021e016c30c8642810f29440438107013d021e0438a3d00b6197452a852d0151041e32b805a814f043c0438a3d00b60a4c4fe84a309420ec45168107014d043e02d80a9010e0a4c4fe809d00b613d432b810e810f016c053805b0dc6016c04e865f00b60ec4245819b050a293c32e8a5507f20a4c4fe86390a0a1c344be8e751422)) (q (ReplayFast.packedGroup 6 0x13640704007800e0132085c693021505b676688a282bf0cdc23e81ee82b70dbc47a8d04810b19241b78e1b1ada12c470a401d85d600740688c2f05d601661c28e16803b197432f82eb025a0074617840506fe382c1e08cbf075a021200ec65f0cba10141d682eb0cae12b4740801d00da0d9c1ba8c2d186e0f041dd8b97186201640ab8241018a11345ea8bc50d7205243408bad0f1a2f9a0abc54b0a9e30e401d827d137d031612084d920e1016620283bb186230dc32b861d00b214ac8508cf680b3152419283db00b210141d6855d0aae07ac10383e50aaa2c147a8840d183a15dc5f380c5071e063436f86dd02da1b4c1308a8b0b9a30aa068c37506da30ca066c1e301130d8c1bc8c2e802b06e4044823705fe0aa4800893f07d20c0c00a90cb08ca03441574089846e0bfc1548303127e022486580cd109d055615680fd0245049e052805a804b3b1c093802502bd04e66ff83691c01049e0118126804b3ae40124109976a0e1c68f40259d8e009417a8ec720ba106408482c5080a2a64763905d0272038c0568d131f0d04e676e8ec70146417420c8109058a101468380251b2604bc6a08d2d02fa04e2084c41b087e3b1c20c905d004a3fd424a800910ba04e4011810882730bd40d3823f1b25049e76382b482130a9c1f983b0804b3b1c012804c820f059462d80a4820311c462d40f19bfa00c4728832902e5014e0298e1e800f008c00340cb814a060a045c08b00b5027e04f8d031a0a0dd41b68bad1d0a341a04fc3671a0902366a0812f1b25014e71184b11add00de49a8037003a014c2918619068a0d0c1a580090362069c3a581fd006217fc42780fd0cae449c18a8229041e339c27e869b1c0500de35d801d006e014e21c8884806f148c30c85ff068a0d0c00e9127218e04040eb40098012197c01b865d16cd00de004865f006e027c06589b900a60b9408440538012027c01b80cb137200a430c81510cbe007407880c1016e0f8c1f290df0ac230a4094855f00a6041c0b583ad07820ff40d58af9141a0a5404640f18012027c01b80290cbe0074093855f020e0f0432e8f470309023676389b9025203c432f80ab0626195c850842f0f7e02344ce85710bae268c6d041278012027c01b80cb0052186432f801d0aba06f432e89b90272049c2ff4139867e1012093c031173604041a78107078205f2065c0290012186400e8b08813f027c1f180090cbe195c76384f0813f002432f809f0cba058a04fc127013e00240d88028813f002432f809f0195049e0048561024e0024014861902a2043c4d5813882a33a142508642827304e40a883751b4a12c46b1415197a612c45f741278012197c04f840502c600dc09390cb00560b042508e85019618d46c8837517cd04e65fa83751b55049e004865f013e34c444a819d0cae3a02065c95f0ae2230a04fc65d0011023622b8cb71b0a214c67d40378012197c1a3801b8cba1012004c029006e02340048017068e011c82e809f0196080c00d40cb803a032c3a0409f8b6e127c2d785f502b608e42ab4009801200a42918343003a027c3138af319c217fa04fc0090052023400e809f01da039c09390a30035049e0e882228037023417a801a813f00dc004834500521aec291808d003a06bc204865b07ca156c3b88e471fda07f428890a302e23a1404f82ff01460adc17a8138813f265c0464009801215c401b8154811b00dc5b380090ae2055201bc09f006e22cc0264037803a008c01480370402049c19390f7011a0ad2093c6230ca500de01485dd0ab5006e00d8150805305d40ab812700462d9c01b8029024d060623a84d3061613720bac65d02ae2d9c0c082b902ea06dc32b8187037e3b1c7408b8708fe067a0dfc18102ea055c5b3851b0c1e22541f784690872124c2508e81033e067420b84d91716114c48941b782ea055c5b381810616195c28d419f8482159c59741878f5607c4206418182ea055c32e818116ce2aac2b381810046280a0c0c157003a234c265865d080a0d1424441758ba6055c20283450ae215ac0118a6682df0a1421e41619bea3ccc72141578cbe0bbc2b5866102ab008c27c412785de159c004401b8cbe124428a849f01463a14673816f05de055400b801b024e189c0b041558cbe0074248849f0a2a3a140518ce702de0bbc0aa8171001215c421c815707fe0d44083832b024e414c166831c82af3a140518ce7212a055c083812482e32bec094416f8922127c28a8e850cbe028c67390950ad619840bf82a282c3124424f85151d0a197c0518ce7212a10e40aa8161002e04920b0c515003a00c407e85ff0a4600241a885710cc2055e1e0817d0545055601581cd024d054674289d51d0a0e1c1b88c2e828b12bc2774121895e3b6a02dc4c500b5044e263805a81d3132402d40dd8726016a068c39b00b503361d0805a817b05c402d40a582de016a04bc42300b501ae1ed806a8043197420340159ed60512003c02109f20bb4003801505d90086010803709f21aec04b403785da00dc1588007036e11247e540978ad60bba046c6590cc202f201bc8f7051900862b88008800f0a3432c8293006e19841d880cd053602346ec805b000e0c0c17f81650542271414e4007806e02346ec805b0cb21984066829b0b5a0ec43ba80070012147c149822b20d6008414e860f0616) (ReplayFast.packedGroup 6 0x3214034847f156222f20e5c1930ce21dfc0e580290591072e338877f005206b20e1c8db03a20b22047c08f030905c60b881c318aa0dac63141c3870643b20d8c4cf09b2079a075c0eb1f3506b60e881de83430384202419381f2220a00eca8506762012003c01d000d05460a8800680db01b400340218042001a020c041000d062e2d2800682f306c400341678996001a0a7c45b000d051e3f68006828b3164003413f8c5e001a09ece95000d04c625180068233126c0034113892e001a085c631000d042630e800681f31864003408d8c6e001a040c635000d00f625080068003001c00182f3011a33fc0408215043633e4679825f035a3b74000803d104e345a01ec03d0d661ad433486bf039615c477d40b3980a08c2046c003043a020600380030c6a0422038c2f3000d0046003800305d20036003802300a6000c0068011007e01c40408443011a1c3c377830b021618d4001809d1ab6347c07c8119016604c434e8ddb18be19b42f0821b1b7102ce001809d0262085462f40a1814a3aca046c0070102186c0298023001a004401f807113ea141427f8199099a134404b810508c2126c0594081800e008c37a8053002200fc038830b13f6134c399841309fe165c38787110dde1b9c219845106be0cec5018c59140101c60038003090201c2008c007001a023401180530006343c6a5807109ea04b4098812f187e26bc6cd400d811a008c02984f5000600440a38bc3013a1d1c4fa8d0f187e04fc71e800d1c690046050808d0046014c008811313ea020409687468227000c6878d9b1c7e044c71e813d013a052c61f8003022604ee71e83731c69044e0a78f548023000c26684d1020a27d400884f68143001c00182f3016502360038003011a18e4163831505e60552046c00700a6008c04681130142000c174800702ca0c2427a8639062a07c44fc80a50c1e13440a28ec50afa43fc3a98a2b08d21bfc30d8461082212d2050c00700060bcc04e819b000e12040b286390006141438786ff0d1a02940504113800e000c08582e901650236046810b800e0bcc001408d811a042c059c0070046014c49e809d09023f6c49b80b30e1a252432e8e751cfe252a085c00705d2000a046c05309ea023475940a185d20c52046c0070612014c27a8639000604b417581f1011a13440a28d211aba35e4079877d02ce1814235810b0d4d0236003863905d60c5427a8c271cba17f402d800701be186c04b846281030204003408b932a27e401f8b8c8103000c038c2f30139018e38c80a080a7008c07083b0807f0c2c4fc4011800e0ba417980711eaa022a006c36706ea38b47a98c3e8007001c0898003003a001c70b808d1bde0204029803b04be000c30e82b9001a044c10284a3093605346a0839905b6341c32b80f300d60a847678e228007001c029803b022608140468063153205340a98d411a0e364c32b80030a9219740fb8e03001f001c30c855b0ebe43a2001c007040a044c54c814d1a82054c6c981890cae02346f7808100a600ec251849b0022387c70b83d50a9e003c01f8002811b003410c8a9880c7001c1e68def00c6068470140638102014c01d825f00ae0814089808d02f204ec09b8675001635040a681491866341c0318d9282f308140898193031635040a48d9281030814089879501aa054c6c9400380a600ec12f8205022602340e180af000631940fd814d1865014e006820f1866083c02c403f889a037c711400d800e197400681eb044a07040298e1f1b6a00340d68057040a044c0a681531a82341c6c9803f01e6020470b8325042e05e4701869704e220cc3924081801a07ac1104053800e195c00681eb00a600460038113040a126c70b84a101a208e42a78367029a054c0338cc3048238346a08d071b2640641ad8359075a0042029c0070c3208842ad855d04e614ac64d400d80762a6400682131bde08ac00381130c32080c893820502a6364c03384a11ece1dc439b8222801b001c54c82131bde081408981531b2603540a68d410312341c02a865704520ae40ff87250d2e1a6433e8081198608e470f8e1707aa193c006825d04c238946f08e031fd2095c0294239800e044c10284a1203608ae70683671c2d08a60038113040a128470b83671c1a236c5a18223863e380a103c22f067620ba102ce2106e2385a089c023011a0272029c053022507be242848b0085023654c81ef040a02346834205800e081401181ef1b26081c24b820b83360ec2103c007040e04b473b8204840f001c0969095040a07bc6c9849d03923b74094848902fa197449a88c30ad62302102c1ef1b26388409e8d0683df001c32f812d135d07b61fc89d683d300bc427823305fd079e0118a6483cb0ba400341e38cba001a093c4cd09a2049a0b6c60b0c1a0902074c16d0b72029418085fd01d1077e46d8f7081eb3a1407380f483b3134404b41d787f2254a0e9c0070c36133423341cd89b213444ae41c78056268413741c18cae001a0dfc38506ee0db46224009801201660688058801330bc00480d0837b02941804181948e2a040c08a06806f001c01b86b0836f008c53941af800e18643a5417382e6242c48b417389b205ca0c1c241154a134c557417593d62a14254846d1d6905ce26889028037006c00341719caa39941b98c6081c3197c003404d86be))) (q (q (ReplayFast.packedGroup 6 0xc20287cf016705147a8815880df007c291912703a2063c07c80e103c6008c0378f690f9e02ca072c6bb1315014e00f8053048203940ed80231305039600f8025035a001408c85471ede09bc04fc209016a02b2029c01f03c60384011856b0192261c1d888f701c9007e0028023003e014c08c81e3013e09042b58a46813f038407581e3013e007c0028053023205b401183b1000a11a4269810306c20d7c75a845106761bec555875910e1040e002846902062db455483f902ed040e002846900460cec0538ea8813f078c075809f01c2010c00f800500a6046401184691456145c1b08a3680a7008c04e80e100460ec402980eb0206078c00f800508d2008c062816903ae280a029c10301d60014234860f0616014c0cd80c50fb5040e070809f0147129c002409f813e001401e80a2813f001401e80eb0c72007c070809f012a040c0018025000a00f431c83bd02b6078c0a081071ea60ddc76141078fee1aa431d8c388207001401e810181c2150a04fc005007a339c0818e850202027c1b38d8e813f0094002803d19ce040c075863901c23a1413685b91dba027c6a281850399027e002803d025e027a081c00306da040669f8d91025e3412075c1c101d503b60f3840503da000a075c0eb004629bc2b181e3150103ae00f8023038229da065c0ed0529023e011808e8193008c4a5401f8046032400f808f8ae2251200fc1e301c2014c06483f9000603e407287cf0046023c070805301920fe4011801f0ae2285200fc00503c603940018b11038211a401180a5020e032c0bc81191456007c52540cb83c6036a064c0e103c6014c07281c1000a11a4011894b02d228644c38a810fc2183c18581c501920fbc0c38b8b21fe06f42fe81268193008c4c3894b013228640028469079627dc19980c90712032c51b40e58046101408180028197305c06540db83ea2832047c9750ed2437c3c48f47011d03160ec81d28183001401e840509fa000a018c03103cd02364a7830b126d014670583751859013e09c8c2a8063142c2ce8b60800b059c00240279c3a081c705400583c6070400280e5000603840c34005831600c400285d106e22432002c0e50006078c0d080e5000603b4140813d000a078c0e080eb0426023407081470bea17cc5b18867017603041f09077008a16340808067004e0f04125843b0eba013c06d80f706e203140b040278382078c07080e5000602342fa8045028e0f8405d85f7027a00141e485070256009c18081e902ca432c3d4805082033a143c340eb804600c45dc86950f720272074cecd1fd103961c0836d1c31038e19b83f30085036670580ad185d02de70d8e1d0c763802053c3b107f229ca009c985002501b60368171036227aa04ac7ab035500c60f180e10062274c7a38031010f19c407180ad0f3901fe107821315ed00c60468031027d0116740840d07c20672018c1c101c2059c04685f7006201142fa818b027a078c7e4830105fe0f640b290451cd608cc12480e3135e019c0d4843d01d205ac02880a480eb06c475d405181c2059c0c58005027a07040a1805107de2bb41208101080501463ce8f6d0699011618a87ab03e23d143288e5d120a06a2018c08d0be6059c07081c10062011418a87ab03e23d146b081a8808b021c04685f702ce062c002813d03c6140417f83011cd64114022822120ee01d2022c0450bcd00c6043808d0be617d40b380e1000a04f40f181c1004623b422e8d2907b20884113888b00a2268403380310fa610f403f83e90819021e070813d20aa059c0f18e89135e10c2002c0b702ce02342fb8095014e0c0404382ff027a15ec5bf85f30a7e1f640f181c104f204444768d2913ca3fa4391812d079a000c0c5904501ca0e046c38e571bae35546fb8d19032e09a406c800481cb0db400140b7814e02342fb80951da617cc0c7853f0fb215ec07081e3016e03940b18f9b0351039600986131e8502de0c58167011a17dc04a80a7060241142bd813d16fe17cc3ec81e301ca02dc83b815d0e4503960c58167011a17dc04a80a7060241142bd813d16fe17cc3ec80e103c6070427880e507f63ddc20640e580060db40c580e103820e0472c8d871cae375c2a68182814f025404685f70316059c0e080a7208a3972053c08d0be6062c09e80e103c607040b381870ce214fc3d580ad00061f647c581f11eb2037c2fb80950af62dfc2fa80a700b60db41c08e590bb6395c6eb854d1121029e0e0904120b617b40098f9702b9021e09e818b0af6059c04685f7012a2dfc2f9853f01c2078c0e08301014e41140018111010d036e71b8e331c76378c2bc88a4814f0e041b68e36812b02342f987c4804f0c54013407f83861e72036c06d21060e0c1b58c3c80db04ec61f402f93ea287200cc0190396039c017879d035a203200cc01902dd009e0a187d713d601fc3b240198af6077c05b802f0396039c2208f5b01b60f1c1b280eb01c2009435180e5005610f42fa8185038206d404a80190376090c8758027024a059c0534027838201b40a580a6803307042208f5b0396036c00c802f016e039c1e38365004e00ac6fe80b50325077e00c8027005602dc01781cb01ce11047ad80db078e0d946fe80eb01c2009435180b5038210f40c2809503be064e0c9837a83bf07045d081cb01d600ac0dd89f10256) (ReplayFast.packedGroup 6 0x2a009c0090016004c003800902120014005814d0426008681386ad05aa075478b401d82fe24e2009c1e3000a002c00f8013187237cc0a681531a8e34346cc80f301aa00246a38e290572387443e806b0506067a009c01f000a002c0048013186e087c60e801d02920b3c5f3831f185500760f18005001600f40968bc5003a30b41038577001230b40ca805507be0ae43b08c2f080a0c8c22683ad022e1a5c34c86dd102a0e3c5cb911f186100760ca805504c60f7c00482b9069a30bc22681170d32205409b8b9707821e52009c01f001204240f18005001600f4096814d00ce054c010801300620114150835d1ece0b641178207018e009c12b8c03023a00746b58e11089a035483a404580ee002c034800500ce0534004810903c600dc02280470006101488f878108f6211c7ca8af31335011e1f7803700120424403805f05b20fb41ce8af2808b002401d902705aa015c2c68257203e29e40c8800303e637ac1b18dec806f002408488a105b62a7416a4031804200b6129801380ee002c034800502a6019c0a68fad1df200b4005800502a6019c01189750f96004a016c009021200b40dd876d0a220a843e580f1047500b60048109204e1ab416a81d51d5d0086005801f005a096403d8069000a054c033814d001204240f1803d0042061401880370eda091408d85a6806f00240848005007a0a847b382d905b60f141868f3d072a1442018c0090212078c2bf8ef300620a8404d40318012042442390d8805b002c0028153030a00b2010c34d080a008400180e3134d00b601182511255008600482b91a7a340c65e8fa51b1d007e0048109000a002c01e8023000e4224110814d00ce054c0ff854105b23e4c0a78e4d01520c5c12b87cb069100766f585391b65005e01189468017078c00f8003001614dc0048023002e019400e807900fa0724042401f801614dc0048023080a1f3c032400b800a002c0f18021094e007c1fc800317621012015cd911b2e1134692401f800a129c010802b0016078c0168031170203b40cd835f068a364400f91251e0d00c601581e300620d7c0db403180560084269802d000a066c70d83bd1b2100b600284a7004200ac00581e31242249c060835f09a60d1470d85b904d9008600284a7001600840f1800902120f640188e1d06ea0db41b38c3900060544709402b801600ac0118a3e8057008c525824103c60014234816d014600ac0cd802d00420f6459b859f0dee366455f81a7077a0bf2010c009021200140108fcb1f020a843cb402d800a0fe42ce8003069e15fc4df8d98805709040f1856b120d002e00587770012008c032400b8012008c005889b00c9002e00580090046005c00e8065016202e405d81c91086433c0d5804c803b001425380090046043c03c8064802f0024011804b00c9002e0048023111e0192004c1e30012001400b81190226002c6968eb3011e0322005c009000a005c22a81190226002c015857f024603f401b80cb0e2a10c200bc017000a0114098800b005615fc00e8227006e032a00ec009000a0114098802b025600f479d84050afe00740058023038e3bac145402b8016184200ec017000a0114098803d0016002407c81af0382156c2ae852b214204ac0018f3b037d005e00b827b03820c6200bc009025600240028045008e03e40e0803d001600ac00b802d01fa03fc02e85ff0a463cec028801d009d011e0028009008a04c4005812b005608242bf8610808b04a4004400b801200140058009000a0534696811317863b740be80c9011e024400183f90046250a021c155062900de0ed91270931007e3b081f507b9002e0a681288013010c01b8443003e078c07080050012148c0d7853f0402083c005840516ce1f3c05984a68017007c0048043045a06ba004c01f0086078401b81e301c20014004812d008a08641078e91008e15fc001806f007601641e8800a808f00240228069000a007c02181e11d22083c10c812d03b600dc070803b008e000c02c83d100de002e03a835f21e634fc301800b036501d607081e30046029a037c043008a083c07081e30382008c0f88f5915da029a02cc03708860704070805901be0db470d4059800a007c02181e1008a3a4410c836d0ba1011e0f181c100463bcc4df8fed0ed10116308801f0086076c0f180e100b1002600f804303b6078c07080450012011c02cc57f00dd011e06880030112016406c4009808a00dc221800501c2129c00f804303b6078c05a84310196000c00480cc808b00dc221800501c2129c021801f0382078c77f8edd01ce34a43d580bf1e26000c076836d016d010e00f91270af6151c1378043013e3dba021c01f0a8217cc2a391270af609bc02385f9006e110c0f181c11f960f6484480e1000a11a401e80691f121f3c054816500860fbc2bf81871d02011410481b118b6248c3b28aa4808703840e081e30046000c0218a6507f22a02021c005003e449c2bd826f0a82151c02380e10be6078c844803d1f121f3c05481651ebe0ccc2fc803708860704234860d01d623dc03f804304423a9c3768e750d8a01d405e8f9901ba067426681750c8103ae00f80e11f961702021c04312b20d844ad406f819610c2029c023130d00de00f805303c6038401b801f00a6449c07c81e301c20014011806f0e96129c100820f131a)) (q (ReplayFast.packedGroup 6 0x2341fc85050e1e002c008800d03ea05fa005c6ef005e006c1d8898b0142057c0418018800f0384105400181c2000c00582b9025a07041d881ef000206640038095028207d40098a81030229cc4ab80c50e8e2862009c3f9002e3902000c3b10336000c0f783b1025a070400980011dba05f400a8a81146e004450c40158006002c00981ef0762070400a4013929615ac2b88947128a1aec4954001800607bc1d8800b03820004009801587f215c4282870d1cea00542b58a77002e311a00ac1c107620fe4282870d1cea00540728274802b000c07c83b107f20ae4307800d1d8a18fc8148405020a165c4a48a0d0349004e15c812d1502060430787db099a134404b810500b60c5469681a2801707040708005025a281c505893712e6000c1d883f9003e0032000c0e100460704002800b002a253c000830b02d100060e08023002625241d8800b002a066c09681a7129e166c67883f92142000200ac0230762001400d8481005e04b410580a1131e0054540401b800600fc51d4015825a0014011802f0142082c1d883f9002900664e78a28802b000c1d8850501161c3c6048a3a801704b400281c10016025401183b1004a061c00a8a0d00020fe44a540158046005200bc5d70baa0072005c003001607bc6884015839e0062009c0030382008c00280251396005418a802f003603840098017069a008200bc12d002e3fca010c40516f5004e01181c1000a005418a802f01c2009c00d8025025a362c04c801300420612013c3b1025a069c014401b81c2006c0028023038200540178315025a0ec40138029833633a2013c1c1005e0c54010c007028203dc0038a16802b00940e081b9000a0054143871b0bf6093a00ac0e1004a0d7400b8cd3009208dc0e081b9000a008400a80ab181607e4193901f0219005666982370372001400a87ab03e20abc2f88f58804304b48008043012a0082012c053004a008c2b88980804b008c0e08053000a038400183b103de0fe47ed870f0e1a1bbc73a897312f2262c73f8965086d007e06d840480331014000400381c2078c00780031dba03d4005879d0016078c0078003015a00640e4858880070094002800b001e2cfc00f800302660704070800b004a009c0b8817302dd009e01281c101c2002c2dc816e8043002c09940038042002c070800303c610143e788830f510086005867100521dfa00fc0e103c6002c00781f5010d00760cd86cb1fb5000e08580028037084400140178436000a009c20d0005001e003800b8102000a003c00300e203e407081a7207e274c82a800703c6070400585af087a010404980991736047c0fe90ba8017001c080800b0d760d343ce400b8d7603840d38099223a27dc19382d70469001e00181e503820384005800f012a00944e984f102de069c3e88441087a001c2908041068e018c76e874900d900460b2891f0149003e03880028017000c07081e3001601c40fa400b800601c400580e1135d002e011800b0006038403881c1001e07bc008847d119d004600888fe801f317c1ba8e528017038400583f912fd002e0f189868013281c1858a80800f110421e8ed902f60102002c1e50007070407080090016001c00580030012080c3cc86d9000a0b5477e8316800b00240018203000a002c112879903c6004c78b82d105960c6c6ee852b0cca03ec6059077001d004e004810918210016004800510f21154356400b800600140058307029a002410188d1086a3bf4474400b8006002c00980231289004e2b881e30191002e893820f035d000e0028023001604640f1801700263b7477f912501ce000c0c280c907f20ec2009c1e30026001400581190035005e0f18013000a002c08c8017003730bc3088367003a10140ab8c2d17ce43e44604017800a002c08c8edd0392002400d85031ede07743f1801703c6099a00dc213000a002c08c8edd004609643f1892a8027018400980352272078c01c84051eae0f04019401386ea002c22180090572001400984591a7e006c00e8d91019e1ebc09a873a8037002469f84430572000c0698d0502b60452009c061001600245f1801303c6006c70e801f0f461d8200fc1e307b21494002800b023205046c880ef1222044468289bd0005006e00981e3001600245f18061000a0464011899f207e244400d86108027002c009801f06fe382a00fc01d1b2200941a683c11a0a01cc65f401d800a0464781401380c21842005c0090016004c03080068027002400580070026002c00280090212078c00e83e7017e3a2c001803d0046053403380211d9e0a8416d8213041e007c7b383c3039d0086002800b0026053403380090212078c074801d07ce02fc745804b007a21d416c843517be0e641508af304264224198834d08f60f1c01b802c803b02fc0258ecd0185004e004800b0026001c0058005029a009c004810903c60f6401e80231f9600840ff89bf0b9e000c1f4801d05420acc0e7401d800a002c004810903c60534013802103fe173c1f4815300463b8c42382d9033a0a94090801c8043002408480210441009e004810903c60f641cc820f1eb23c7481386ad0f4e16fa009c0090212078c002800b0572004c013814d0732083c0a98069204e1ab401d81d50b7e10345768003048221f401580c704d6035c057818d03123512013c009000e) (ReplayFast.packedGroup 1 0x78c0078023013a008c0e08001000a0024001800701c20ec40e08001000a006c240802f025a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28856 : (runProg 6 (evenMask 217) (s28856,get4 s28856 0) p28856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h52 h64 h74 h79 h84 h96 h99 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s28856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4391 u29 29),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),(R Z5321 u26 26),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2071,(R Z6808 u28 28),Z2071,Z2071⟩,⟨Z3018,(R (R Z7734 u28 28) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4664,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1182,(R Z5416 u26 26),Z1182,Z1182⟩,⟨Z2255,(R Z6897 u74 74),Z2255,Z2255⟩,Z3380⟩,⟨⟨(R u65 Z430 65),Z4868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5770,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7128 u28 28) u74 74),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5202 u22 22) u26 26),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5867,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4058 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5366 u26 26),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2119 121),Z6831,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3056 121),(R Z7759 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4702,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2284,(R Z6961 u28 28),Z2284,Z2284⟩,Z3437⟩,⟨⟨Z535,Z4895,Z535,Z535⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5793,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u57 Z2518 57),(R Z7164 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨Z797,(R (R Z5234 u22 22) u29 29),Z797,Z797⟩,⟨Z1914,Z6727,Z1914,Z1914⟩,⟨Z2848,Z7460,Z2848,Z2848⟩,(R (R Z4191 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z5384 u26 26),Z1072,Z1072⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6852,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7790,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4746 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5557 u29 29),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R Z6995 u28 28),Z2339,Z2339⟩,Z3551⟩,⟨⟨Z564,(R (R Z4944 u14 14) u26 26),Z564,Z564⟩,⟨Z1744,Z5818,Z1744,Z1744⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7252 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3860⟩,⟨⟨(R u65 Z854 65),(R Z5277 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,Z6751,Z1963,Z1963⟩,⟨Z2866,(R Z7589 u28 28),Z2866,Z2866⟩,(R Z4270 u26 26)⟩⟩,⟨⟨⟨Z141,Z4635,Z141,Z141⟩,⟨(R u7 Z1137 7),(R Z5400 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2238,Z6875,Z2238,Z2238⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7837,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4796 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1422 84),Z5718,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2432,(R (R Z7046 u74 74) u99 99),Z2432,Z2432⟩,Z3666⟩,⟨⟨Z597,(R Z5037 u14 14),Z597,Z597⟩,⟨Z1791,Z5847,Z1791,Z1791⟩,⟨(R Z2665 u99 99),Z7289,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3963⟩,⟨⟨(R u84 Z906 84),(R Z5300 u22 22),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2007 71),Z6774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2914,(R Z7647 u28 28),Z2914,Z2914⟩,(R Z4304 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4407 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z5325 u26 26),Z969,Z969⟩,⟨(R Z2079 u100 100),Z6813,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3022 57),(R Z7740 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z285,Z4671,Z285,Z285⟩,⟨Z1212,(R Z5424 u29 29),Z1212,Z1212⟩,⟨(R u36 Z2259 36),(R Z6910 u99 99),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3386⟩,⟨⟨(R Z462 u14 14),Z4874,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨(R u128 Z2486 128),(R (R Z7133 u28 28) u74 74),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3756⟩,⟨⟨(R u7 Z710 7),(R (R Z5206 u22 22) u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z5872,Z1871,Z1871⟩,⟨Z2761,Z7439,Z2761,Z2761⟩,(R (R Z4067 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4551,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5372 u26 26),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2126 121),Z6835,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),(R Z7767 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4711,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),Z5494,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2292 u100 100),Z6973,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3446⟩,⟨⟨(R Z544 u79 79),Z4903,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1694 65),Z5798,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z7195 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3820⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5262 u22 22),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1922,(R Z6733 u74 74),Z1922,Z1922⟩,⟨Z2853,(R Z7470 u99 99),Z2853,Z2853⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4611,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5388 u26 26),Z1103,Z1103⟩,⟨Z2198,Z6858,Z2198,Z2198⟩,⟨(R u128 Z3245 128),(R Z7798 u99 99),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4774 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,(R Z5567 u29 29),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z7003,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3615⟩,⟨⟨Z579,(R (R Z4948 u14 14) u26 26),Z579,Z579⟩,⟨Z1757,Z5826,Z1757,Z1757⟩,⟨Z2613,(R Z7258 u99 99),Z2613,Z2613⟩,Z3866⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5284 u22 22),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6757 u99 99),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2873,(R Z7593 u28 28),Z2873,Z2873⟩,(R Z4279 u26 26)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4642,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1146 7),(R Z5404 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z6885 u74 74),Z2242,Z2242⟩,Z3321⟩,⟨⟨(R u71 Z368 71),(R Z4817 u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1429 84),Z5741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2444,(R Z7073 u74 74),Z2444,Z2444⟩,Z3675⟩,⟨⟨(R Z625 u29 29),(R Z5044 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u36 Z1822 36),Z5852,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2671 52),Z7348,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3990⟩,⟨⟨Z915,(R Z5305 u22 22),Z915,Z915⟩,⟨(R u71 Z2019 71),Z6784,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7675,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4311 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4419 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),(R (R Z5332 u26 26) u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2083,(R Z6819 u28 28),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7745 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z289,Z4680,Z289,Z289⟩,⟨Z1224,(R Z5430 u29 29),Z1224,Z1224⟩,⟨Z2269,(R Z6925 u99 99),Z2269,Z2269⟩,Z3413⟩,⟨⟨Z514,Z4882,Z514,Z514⟩,⟨Z1594,Z5782,Z1594,Z1594⟩,⟨(R u128 Z2490 128),(R Z7141 u74 74),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3760⟩,⟨⟨(R u7 Z720 7),(R Z5216 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1898,Z6718,Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7446 u28 28) u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4092 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4567,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z5376 u26 26),Z1053,Z1053⟩,⟨Z2151,(R Z6842 u28 28),Z2151,Z2151⟩,⟨(R u128 Z3104 128),Z7773,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4727,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5508,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2310,Z6978,Z2310,Z2310⟩,Z3489⟩,⟨⟨Z548,(R (R Z4934 u14 14) u22 22),Z548,Z548⟩,⟨(R Z1706 u99 99),Z5805,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2550 121),(R Z7205 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3825⟩,⟨⟨(R u1 Z823 1),(R Z5267 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R (R Z6741 u74 74) u99 99),Z1928,Z1928⟩,⟨Z2857,Z7483,Z2857,Z2857⟩,(R Z4244 u22 22)⟩⟩,⟨⟨⟨Z88,Z4619,Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5392 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,(R Z6864 u99 99),Z2210,Z2210⟩,⟨Z3256,(R Z7819 u99 99),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z340 7),(R Z4778 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R Z5575 u29 29),Z1386,Z1386⟩,⟨Z2404,(R Z7019 u99 99),Z2404,Z2404⟩,Z3644⟩,⟨⟨Z589,(R (R Z4952 u14 14) u29 29),Z589,Z589⟩,⟨(R Z1761 u100 100),Z5836,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,(R Z7265 u99 99),Z2632,Z2632⟩,Z3881⟩,⟨⟨(R u84 Z894 84),(R Z5288 u22 22),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1986 7),Z6761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2877,Z7602,Z2877,Z2877⟩,(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4650,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5408 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2247 36),(R Z6889 u74 74),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3337⟩,⟨⟨Z387,(R Z4825 u29 29),Z387,Z387⟩,⟨Z1436,Z5752,Z1436,Z1436⟩,⟨(R Z2452 u79 79),(R Z7081 u74 74),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3710⟩,⟨⟨Z644,(R Z5054 u14 14),Z644,Z644⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5856,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),(R Z7358 u28 28),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4018⟩,⟨⟨(R Z938 u20 20),(R Z5311 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z2035 36),Z6788,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7693 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4526,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R (R Z5337 u26 26) u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2097 57),Z6825,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),(R (R Z7750 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z293,Z4691,Z293,Z293⟩,⟨(R u121 Z1265 121),Z5475,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2275,Z6934,Z2275,Z2275⟩,Z3425⟩,⟨⟨Z519,Z4890,Z519,Z519⟩,⟨(R (R Z1604 u79 79) u96 96),Z5787,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u128 Z2500 128),(R (R Z7154 u74 74) u99 99),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3776⟩,⟨⟨Z758,(R (R Z5230 u22 22) u29 29),Z758,Z758⟩,⟨Z1903,Z6723,Z1903,Z1903⟩,⟨Z2826,(R Z7452 u28 28),Z2826,Z2826⟩,(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1060,(R Z5380 u26 26),Z1060,Z1060⟩,⟨Z2164,(R Z6847 u28 28),Z2164,Z2164⟩,⟨Z3211,(R Z7779 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4735 u14 14) u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5544 u29 29),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6985 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3505⟩,⟨⟨Z555,(R (R (R Z4938 u14 14) u26 26) u29 29),Z555,Z555⟩,⟨(R u36 Z1724 36),Z5814,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2576 52),Z7239,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3840⟩,⟨⟨(R u65 Z847 65),(R Z5273 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6745 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2862,Z7557,Z2862,Z2862⟩,(R Z4252 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4626,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5396 u26 26),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2222,Z6869,Z2222,Z2222⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7829 u99 99),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4785 u26 26) u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5582 u29 29),Z1390,Z1390⟩,⟨Z2413,Z7026,Z2413,Z2413⟩,Z3651⟩,⟨⟨(R Z593 u74 74),(R Z5016 u14 14),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u36 Z1767 36),Z5843,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2661 u116 116),(R Z7277 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3885⟩,⟨⟨(R u84 Z902 84),(R Z5292 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1993 7),(R Z6769 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z7615 u99 99),Z2888,Z2888⟩,(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4656,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5412 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2251 36),(R Z6893 u74 74),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3353⟩,⟨⟨(R u1 Z402 1),Z4859,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1485,Z5757,Z1485,Z1485⟩,⟨Z2461,(R Z7102 u74 74),Z2461,Z2461⟩,Z3719⟩,⟨⟨(R Z651 u79 79),(R (R Z5198 u22 22) u26 26),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u36 Z1831 36),Z5861,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z7389,Z2735,Z2735⟩,Z4030⟩,⟨⟨Z943,(R Z5317 u26 26),Z943,Z943⟩,⟨(R u36 Z2047 36),Z6800,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2961 121),Z7723,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4399 u29 29),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R Z5322 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2072,Z6810,Z2072,Z2072⟩,⟨(R u57 Z3019 57),(R Z7736 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4666,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u32 Z1191 32),(R Z5417 u26 26),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u36 Z2256 36),(R Z6898 u74 74),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3382⟩,⟨⟨(R u65 Z431 65),Z4869,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5772,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7129 u28 28) u74 74),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5203 u22 22) u26 26),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u36 Z1836 36),Z5868,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2745 u61 61),(R Z7416 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4059 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4543,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5367 u26 26),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2121 121),(R Z6832 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3057 121),(R Z7760 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4704,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z5488,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2287,(R Z6964 u99 99),Z2287,Z2287⟩,Z3441⟩,⟨⟨(R Z540 u79 79),Z4898,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z7178 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3805⟩,⟨⟨Z799,(R Z5258 u22 22),Z799,Z799⟩,⟨Z1919,Z6728,Z1919,Z1919⟩,⟨Z2849,(R Z7461 u99 99),Z2849,Z2849⟩,(R (R Z4200 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4600,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1073,(R Z5385 u26 26),Z1073,Z1073⟩,⟨Z2189,Z6853,Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),Z7791,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4748 u14 14),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1366 u28 28),(R Z5558 u29 29),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3574⟩,⟨⟨(R Z571 u28 28),(R (R Z4945 u14 14) u26 26),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1746,Z5820,Z1746,Z1746⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7253 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5279 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6752,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2868,(R (R Z7590 u28 28) u99 99),Z2868,Z2868⟩,(R Z4271 u26 26)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4636,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5401 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2239 u99 99),Z6878,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7841,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4797 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1423,Z5725,Z1423,Z1423⟩,⟨Z2433,(R Z7048 u74 74),Z2433,Z2433⟩,Z3670⟩,⟨⟨(R Z598 u74 74),(R Z5039 u14 14),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u36 Z1819 36),Z5848,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2667 52),(R Z7300 u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z3974 u14 14)⟩,⟨⟨Z908,(R Z5301 u22 22),Z908,Z908⟩,⟨(R u71 Z2012 71),Z6780,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 Z2924 128),(R Z7653 u99 99),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4306 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4411 u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R Z5326 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2080,Z6814,Z2080,Z2080⟩,⟨(R u57 Z3029 57),(R (R Z7741 u28 28) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z286,Z4672,Z286,Z286⟩,⟨(R u84 Z1215 84),(R Z5425 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2260 36),Z6911,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3388⟩,⟨⟨(R (R Z463 u14 14) u26 26),Z4875,(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨(R u32 Z1560 32),Z5779,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2487,(R (R Z7134 u28 28) u74 74),Z2487,Z2487⟩,Z3757⟩,⟨⟨(R u7 Z713 7),(R (R Z5207 u22 22) u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,(R Z6713 u74 74),Z1879,Z1879⟩,⟨Z2764,Z7443,Z2764,Z2764⟩,(R (R Z4068 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4554,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5373 u26 26),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z6839 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7769 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z310 7),Z4712,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1282,Z5496,Z1282,Z1282⟩,⟨(R Z2293 u100 100),Z6974,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3449⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4921 u14 14) u22 22) u26 26),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1695 65),Z5799,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z7197,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3821⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5263 u22 22),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1923,(R Z6735 u74 74),Z1923,Z1923⟩,⟨Z2854,(R Z7471 u99 99),Z2854,Z2854⟩,(R Z4230 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5389 u26 26),Z1105,Z1105⟩,⟨Z2204,Z6859,Z2204,Z2204⟩,⟨(R u128 Z3246 128),(R Z7799 u99 99),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4775 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,(R Z5570 u29 29),Z1379,Z1379⟩,⟨(R Z2347 u125 125),(R Z7009 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3618⟩,⟨⟨Z580,(R (R Z4949 u14 14) u26 26),Z580,Z580⟩,⟨Z1758,Z5827,Z1758,Z1758⟩,⟨(R u52 Z2619 52),Z7260,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3868⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5285 u22 22),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6758,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2874,(R Z7594 u28 28),Z2874,Z2874⟩,(R Z4282 u26 26)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4644,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1148 7),(R Z5405 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,(R Z6886 u74 74),Z2243,Z2243⟩,Z3325⟩,⟨⟨(R u71 Z369 71),(R Z4818 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1430,Z5742,Z1430,Z1430⟩,⟨(R Z2449 u79 79),(R (R Z7075 u74 74) u99 99),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3677⟩,⟨⟨Z631,(R Z5045 u14 14),Z631,Z631⟩,⟨(R u36 Z1823 36),Z5853,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z7354 u28 28),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z4006⟩,⟨⟨Z917,(R Z5308 u22 22),Z917,Z917⟩,⟨(R u71 Z2023 71),Z6785,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R Z7689 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4420 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),(R (R Z5333 u26 26) u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2086 57),(R Z6822 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7747 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z290,Z4683,Z290,Z290⟩,⟨(R u84 Z1227 84),Z5456,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2271,Z6926,Z2271,Z2271⟩,Z3415⟩,⟨⟨Z515,Z4886,Z515,Z515⟩,⟨(R (R Z1600 u79 79) u96 96),Z5783,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u128 Z2497 128),(R (R Z7145 u74 74) u99 99),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3762⟩,⟨⟨(R u7 Z722 7),(R Z5218 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1899,Z6719,Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7448 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4094 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R Z5377 u26 26),Z1054,Z1054⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6843 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3107,(R Z7776 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z319 71),Z4728,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5535 u29 29),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6979,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z550,(R (R Z4935 u14 14) u22 22),Z550,Z550⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R Z7217 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨(R u65 Z840 65),(R Z5269 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z6742 u74 74),Z1931,Z1931⟩,⟨Z2858,(R Z7512 u28 28),Z2858,Z2858⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4622,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5393 u26 26),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2212,(R Z6865 u99 99),Z2212,Z2212⟩,⟨Z3257,(R Z7823 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z341 7),(R Z4781 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,(R Z5576 u29 29),Z1387,Z1387⟩,⟨Z2407,(R Z7021 u99 99),Z2407,Z2407⟩,Z3645⟩,⟨⟨Z590,(R (R Z4972 u14 14) u29 29),Z590,Z590⟩,⟨(R Z1762 u100 100),Z5837,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,(R Z7273 u99 99),Z2652,Z2652⟩,Z3882⟩,⟨⟨Z897,(R Z5289 u22 22),Z897,Z897⟩,⟨(R u7 Z1987 7),Z6764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z7604,Z2878,Z2878⟩,(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4651,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5409 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R Z6890 u74 74),Z2248,Z2248⟩,Z3341⟩,⟨⟨(R u1 Z389 1),Z4852,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1440 84),Z5753,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2453 u79 79),(R Z7090 u74 74),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3712⟩,⟨⟨(R Z646 u79 79),(R (R Z5193 u22 22) u26 26),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u36 Z1827 36),Z5857,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),(R Z7359 u28 28),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z4022⟩,⟨⟨(R Z940 u20 20),(R Z5312 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z2041 36),Z6789,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2955 121),(R Z7696 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R (R Z5338 u26 26) u29 29),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2112 121),Z6826,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R (R Z7751 u28 28) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z294,Z4692,Z294,Z294⟩,⟨(R u121 Z1268 121),Z5479,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2278,(R Z6939 u99 99),Z2278,Z2278⟩,Z3427⟩,⟨⟨Z522,Z4891,Z522,Z522⟩,⟨(R Z1605 u79 79),Z5788,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2507,(R (R Z7155 u74 74) u99 99),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u32 Z777 32),(R (R Z5231 u22 22) u29 29),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1905,(R Z6724 u99 99),Z1905,Z1905⟩,⟨Z2827,Z7456,Z2827,Z2827⟩,(R Z4104 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4587,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R Z5381 u26 26),Z1064,Z1064⟩,⟨(R (R Z2183 u110 110) u122 122),Z6848,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3231,(R Z7781 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4737 u14 14) u29 29),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R Z5549 u29 29),Z1355,Z1355⟩,⟨Z2332,(R Z6992 u28 28),Z2332,Z2332⟩,Z3506⟩,⟨⟨Z557,(R (R Z4941 u14 14) u26 26),Z557,Z557⟩,⟨(R u36 Z1726 36),Z5815,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7248 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u65 Z849 65),(R Z5274 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R Z6747 u74 74),Z1951,Z1951⟩,⟨Z2863,(R Z7568 u28 28),Z2863,Z2863⟩,(R Z4255 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4627,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5397 u26 26),Z1129,Z1129⟩,⟨Z2228,Z6870,Z2228,Z2228⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7831 u99 99),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4790 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z5584 u29 29),Z1391,Z1391⟩,⟨Z2423,Z7035,Z2423,Z2423⟩,Z3661⟩,⟨⟨(R Z594 u74 74),(R Z5018 u14 14),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u36 Z1770 36),Z5844,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2662 u99 99) u116 116),Z7283,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3895⟩,⟨⟨(R u84 Z903 84),(R Z5294 u22 22),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1995 7),Z6771,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 Z2897 52),Z7623,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4298 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4659,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5413 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,(R (R Z6894 u74 74) u99 99),Z2252,Z2252⟩,Z3372⟩,⟨⟨(R u65 Z424 65),Z4861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z5759,Z1487,Z1487⟩,⟨Z2463,(R Z7119 u74 74),Z2463,Z2463⟩,Z3722⟩,⟨⟨Z680,(R (R Z5199 u22 22) u26 26),Z680,Z680⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5862,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7391,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4038⟩,⟨⟨(R u84 Z945 84),(R Z5318 u26 26),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z2048 36),Z6801,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2962 121),Z7727,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4400 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z5323 u26 26),Z958,Z958⟩,⟨(R Z2077 u100 100),(R Z6811 u99 99),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3020 57),(R Z7737 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z270 u22 22),Z4668,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5421 u29 29),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u36 Z2257 36),(R Z6900 u74 74),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3384⟩,⟨⟨(R Z436 u74 74),Z4870,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5776,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z7130 u28 28) u74 74) u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z5204 u22 22) u26 26),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5869,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2757,Z7435,Z2757,Z2757⟩,(R (R Z4060 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4544,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5370 u26 26),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2123 121),Z6833,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),(R Z7762 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4706,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),Z5489,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2289 u100 100),Z6968,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3443⟩,⟨⟨(R Z541 u79 79),Z4899,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1672 1),Z5796,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z7192 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3806⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5260 u22 22),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1920,(R Z6731 u74 74),Z1920,Z1920⟩,⟨Z2850,(R Z7468 u99 99),Z2850,Z2850⟩,(R Z4214 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4602,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,(R Z5386 u26 26),Z1074,Z1074⟩,⟨Z2194,(R Z6856 u99 99),Z2194,Z2194⟩,⟨(R u128 Z3243 128),Z7793,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z334,(R Z4749 u14 14),Z334,Z334⟩,⟨Z1372,(R Z5564 u29 29),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6997 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z577,(R (R Z4946 u14 14) u26 26),Z577,Z577⟩,⟨Z1755,Z5821,Z1755,Z1755⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7254 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3863⟩,⟨⟨Z859,(R Z5281 u22 22),Z859,Z859⟩,⟨(R Z1973 u118 118),(R Z6754 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2869,(R Z7591 u28 28),Z2869,Z2869⟩,(R Z4272 u26 26)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4639,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1141 7),(R Z5402 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2240 u99 99),Z6880,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3317,Z7843,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z366 71),(R Z4799 u29 29),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1424,Z5736,Z1424,Z1424⟩,⟨Z2438,(R Z7049 u74 74),Z2438,Z2438⟩,Z3671⟩,⟨⟨Z599,(R Z5040 u14 14),Z599,Z599⟩,⟨(R u36 Z1820 36),Z5850,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2668 52),(R Z7322 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z3986 u26 26)⟩,⟨⟨Z909,(R Z5302 u22 22),Z909,Z909⟩,⟨(R u71 Z2013 71),Z6782,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7663,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R Z4307 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4412 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z998 84),(R (R Z5330 u26 26) u29 29),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2081 u100 100),Z6815,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3030 57),(R Z7743 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z287,Z4674,Z287,Z287⟩,⟨(R u84 Z1220 84),(R Z5426 u29 29),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2261,Z6920,Z2261,Z2261⟩,Z3390⟩,⟨⟨Z493,Z4876,Z493,Z493⟩,⟨Z1590,Z5780,Z1590,Z1590⟩,⟨(R u128 Z2488 128),(R (R Z7136 u28 28) u74 74),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3758⟩,⟨⟨(R u7 Z714 7),(R (R Z5208 u22 22) u29 29),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,Z6714,Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7444 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1050,(R Z5374 u26 26),Z1050,Z1050⟩,⟨Z2131,(R Z6840 u28 28),Z2131,Z2131⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7771,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4716,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1316,Z5498,Z1316,Z1316⟩,⟨(R Z2294 u100 100),(R Z6975 u99 99),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3470⟩,⟨⟨Z546,(R (R (R Z4923 u14 14) u22 22) u29 29),Z546,Z546⟩,⟨(R u65 Z1703 65),Z5800,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z7198,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R u1 Z814 1),(R Z5265 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R (R Z6738 u28 28) u74 74),Z1924,Z1924⟩,⟨Z2855,Z7474,Z2855,Z2855⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5390 u26 26),Z1108,Z1108⟩,⟨Z2207,Z6860,Z2207,Z2207⟩,⟨(R u128 Z3247 128),(R Z7802 u99 99),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4776 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,(R Z5571 u29 29),Z1381,Z1381⟩,⟨Z2401,(R Z7016 u99 99),Z2401,Z2401⟩,Z3619⟩,⟨⟨Z581,(R (R Z4950 u14 14) u26 26),Z581,Z581⟩,⟨(R Z1759 u100 100),Z5831,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u52 Z2620 52),Z7261,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3875⟩,⟨⟨(R u84 Z891 84),(R Z5286 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1977,Z6759,Z1977,Z1977⟩,⟨Z2875,(R Z7596 u28 28),Z2875,Z2875⟩,(R Z4283 u26 26)⟩⟩,⟨⟨⟨Z194,Z4647,Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5406 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2244 36),(R Z6887 u74 74),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3326⟩,⟨⟨(R u71 Z370 71),(R Z4819 u29 29),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1434 84),Z5750,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2450 u79 79),(R Z7077 u74 74),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3707⟩,⟨⟨Z632,(R Z5046 u14 14),Z632,Z632⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5854,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2674 36) 52),(R (R Z7355 u28 28) u99 99),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z4010⟩,⟨⟨Z928,(R Z5309 u22 22),Z928,Z928⟩,⟨(R Z2024 u99 99),(R Z6786 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2945 57),(R (R Z7690 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4518,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1004 84),(R (R Z5334 u26 26) u29 29),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2089 57),Z6823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R (R Z7748 u28 28) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z291,Z4684,Z291,Z291⟩,⟨(R Z1232 u96 96),Z5466,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2272,Z6927,Z2272,Z2272⟩,Z3422⟩,⟨⟨Z517,Z4887,Z517,Z517⟩,⟨(R (R Z1602 u79 79) u96 96),Z5785,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2498,(R (R Z7152 u74 74) u99 99),Z2498,Z2498⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R Z5220 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1900,Z6720,Z1900,Z1900⟩,⟨(R Z2771 u125 125),(R Z7449 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4096 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R Z5378 u26 26),Z1056,Z1056⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6844 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u128 Z3116 128),(R Z7777 u99 99),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4732,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5540 u29 29),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6981,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩,⟨⟨Z551,(R (R Z4936 u14 14) u22 22),Z551,Z551⟩,⟨(R u36 Z1713 36),Z5810,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2556,(R Z7220 u99 99),Z2556,Z2556⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R Z5270 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6743 u74 74),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2859,(R Z7526 u28 28),Z2859,Z2859⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4623,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5394 u26 26),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2219,(R Z6866 u99 99),Z2219,Z2219⟩,⟨(R Z3263 u125 125),(R Z7824 u99 99),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4782 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,(R Z5579 u29 29),Z1388,Z1388⟩,⟨Z2409,Z7022,Z2409,Z2409⟩,Z3647⟩,⟨⟨Z591,(R (R Z4977 u14 14) u29 29),Z591,Z591⟩,⟨Z1763,Z5840,Z1763,Z1763⟩,⟨Z2657,(R Z7274 u99 99),Z2657,Z2657⟩,Z3883⟩,⟨⟨Z899,(R Z5290 u22 22),Z899,Z899⟩,⟨(R u7 Z1990 7),Z6766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 Z2884 52),(R Z7605 u99 99),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R Z4291 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4652,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5410 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2249,(R (R Z6891 u28 28) u74 74),Z2249,Z2249⟩,Z3351⟩,⟨⟨(R u1 Z392 1),Z4856,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1443 u96 96),Z5754,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2454,(R (R Z7097 u28 28) u74 74),Z2454,Z2454⟩,Z3713⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5194 u22 22) u26 26) u29 29),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5859,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7365,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z4026⟩,⟨⟨(R Z941 u20 20),(R (R Z5313 u26 26) u29 29),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z2042 36),Z6790,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2956 121),Z7701,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4532,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1013 84),(R (R Z5339 u26 26) u29 29),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2115 121),(R Z6829 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R (R Z7753 u28 28) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z295,Z4696,Z295,Z295⟩,⟨(R u121 Z1270 121),Z5480,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,Z6940,Z2280,Z2280⟩,Z3428⟩,⟨⟨Z523,Z4892,Z523,Z523⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5790,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u57 Z2509 57),(R (R Z7157 u74 74) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R Z780 u14 14),(R (R Z5232 u22 22) u29 29),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1909,Z6725,Z1909,Z1909⟩,⟨Z2830,Z7457,Z2830,Z2830⟩,(R Z4108 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R Z5382 u26 26),Z1067,Z1067⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z6849 u99 99),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7787,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4742 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5550 u29 29),Z1358,Z1358⟩,⟨Z2334,(R Z6993 u28 28),Z2334,Z2334⟩,Z3545⟩,⟨⟨Z559,(R (R Z4942 u14 14) u26 26),Z559,Z559⟩,⟨Z1729,Z5816,Z1729,Z1729⟩,⟨Z2596,(R Z7249 u28 28),Z2596,Z2596⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5275 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z6748,Z1954,Z1954⟩,⟨Z2864,(R Z7578 u28 28),Z2864,Z2864⟩,(R (R Z4259 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4628,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5398 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2236 u99 99),Z6871,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7833,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4793 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5586 u29 29),Z1392,Z1392⟩,⟨Z2426,(R Z7038 u74 74),Z2426,Z2426⟩,Z3663⟩,⟨⟨(R Z595 u74 74),(R Z5022 u14 14),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u36 Z1771 36),Z5845,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2663 u99 99) u116 116),Z7284,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3939⟩,⟨⟨(R u84 Z904 84),(R Z5296 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1996 7),(R Z6772 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z2912 128),Z7627,(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4300 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4662,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5414 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),(R Z6895 u74 74),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3373⟩,⟨⟨(R u65 Z427 65),Z4866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z5760,Z1490,Z1490⟩,⟨Z2472,(R (R Z7121 u74 74) u99 99),Z2472,Z2472⟩,Z3733⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5200 u22 22) u26 26),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u36 Z1833 36),Z5864,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7401 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4042⟩,⟨⟨(R u84 Z947 84),(R Z5319 u26 26),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2059,Z6802,Z2059,Z2059⟩,⟨(R u121 Z2963 121),Z7729,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4379 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4403 u29 29),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R Z5324 u26 26),Z961,Z961⟩,⟨(R Z2078 u100 100),Z6812,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3021 57),(R Z7738 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4670,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u84 Z1209 84),(R Z5422 u29 29),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2258,Z6905,Z2258,Z2258⟩,Z3385⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4873,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1499 u125 125),Z5777,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2485,(R (R Z7132 u28 28) u74 74),Z2485,Z2485⟩,Z3754⟩,⟨⟨(R u7 Z707 7),(R (R Z5205 u22 22) u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5871,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2758,(R Z7437 u99 99),Z2758,Z2758⟩,(R (R Z4065 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5371 u26 26),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2125 121),Z6834,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),(R Z7763 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4708,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),Z5492,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u100 100),(R Z6972 u28 28),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3445⟩,⟨⟨Z543,Z4902,Z543,Z543⟩,⟨(R u65 Z1692 65),Z5797,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7193,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3808⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5261 u22 22),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1921,(R Z6732 u74 74),Z1921,Z1921⟩,⟨Z2852,(R Z7469 u99 99),Z2852,Z2852⟩,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4607,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R Z5387 u26 26),Z1075,Z1075⟩,⟨Z2196,Z6857,Z2196,Z2196⟩,⟨(R u128 Z3244 128),(R Z7797 u99 99),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4768 u22 22) u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5566 u29 29),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6998 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z578,(R (R Z4947 u14 14) u26 26),Z578,Z578⟩,⟨Z1756,Z5825,Z1756,Z1756⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7256 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3864⟩,⟨⟨Z864,(R Z5282 u22 22),Z864,Z864⟩,⟨(R (R Z1974 u110 110) u118 118),Z6756,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2872,(R Z7592 u28 28),Z2872,Z2872⟩,(R Z4275 u26 26)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4640,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1145 7),(R Z5403 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2241 u99 99),(R Z6884 u74 74),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3319,Z7845,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),Z4807,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1428 84),Z5737,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2439,(R (R Z7072 u28 28) u74 74),Z2439,Z2439⟩,Z3672⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5042 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5851,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7338,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,(R Z3988 u26 26)⟩,⟨⟨Z910,(R Z5304 u22 22),Z910,Z910⟩,⟨(R u71 Z2018 71),(R Z6783 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7669 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4308 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4416 u29 29),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R (R Z5331 u26 26) u29 29),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2082 u100 100),Z6817,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3031 57),(R Z7744 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z288,Z4676,Z288,Z288⟩,⟨(R u84 Z1221 84),(R Z5429 u29 29),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2262 36),Z6924,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3412⟩,⟨⟨Z503,Z4881,Z503,Z503⟩,⟨Z1592,Z5781,Z1592,Z1592⟩,⟨Z2489,(R Z7140 u74 74),Z2489,Z2489⟩,Z3759⟩,⟨⟨(R u7 Z716 7),(R Z5213 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,Z6716,Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7445 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4086 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4562,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R Z5375 u26 26),Z1051,Z1051⟩,⟨Z2136,(R (R Z6841 u28 28) u99 99),Z2136,Z2136⟩,⟨(R u128 Z3103 128),Z7772,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4724,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5502,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,Z3471⟩,⟨⟨Z547,(R (R Z4931 u14 14) u22 22),Z547,Z547⟩,⟨(R u65 Z1704 65),Z5804,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7199,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u1 Z817 1),(R Z5266 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z6740 u74 74),Z1925,Z1925⟩,⟨Z2856,Z7482,Z2856,Z2856⟩,(R Z4240 u22 22)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4618,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1114,(R Z5391 u26 26),Z1114,Z1114⟩,⟨Z2209,(R Z6863 u99 99),Z2209,Z2209⟩,⟨Z3255,Z7808,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z339 7),(R Z4777 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z5574 u29 29),Z1384,Z1384⟩,⟨Z2402,(R Z7018 u99 99),Z2402,Z2402⟩,Z3620⟩,⟨⟨Z582,(R (R Z4951 u14 14) u26 26),Z582,Z582⟩,⟨(R Z1760 u100 100),Z5835,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2623 52),Z7262,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3880⟩,⟨⟨(R u84 Z892 84),(R Z5287 u22 22),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1984 7),Z6760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2876,(R Z7598 u99 99),Z2876,Z2876⟩,(R Z4284 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4648,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5407 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,(R Z6888 u74 74),Z2246,Z2246⟩,Z3333⟩,⟨⟨Z386,(R Z4824 u29 29),Z386,Z386⟩,⟨(R u84 Z1435 84),Z5751,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2451 u79 79),(R Z7078 u74 74),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3708⟩,⟨⟨Z635,(R Z5048 u14 14),Z635,Z635⟩,⟨(R u36 Z1825 36),Z5855,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2677 52),(R Z7357 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4014⟩,⟨⟨Z932,(R Z5310 u22 22),Z932,Z932⟩,⟨Z2030,Z6787,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z7692 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4523,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R (R Z5335 u26 26) u29 29),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2095 57),Z6824,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),(R (R Z7749 u28 28) u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z292,Z4688,Z292,Z292⟩,⟨Z1235,Z5467,Z1235,Z1235⟩,⟨Z2274,Z6931,Z2274,Z2274⟩,Z3424⟩,⟨⟨Z518,Z4888,Z518,Z518⟩,⟨(R (R Z1603 u79 79) u96 96),Z5786,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u128 Z2499 128),(R (R Z7153 u74 74) u99 99),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3775⟩,⟨⟨(R u7 Z725 7),(R (R Z5229 u22 22) u29 29),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1902,(R Z6721 u28 28),Z1902,Z1902⟩,⟨Z2825,(R Z7450 u28 28),Z2825,Z2825⟩,(R Z4100 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,(R Z5379 u26 26),Z1058,Z1058⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6845 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7778 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4734 u14 14) u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5541 u29 29),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6983,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z553,(R (R Z4937 u14 14) u26 26),Z553,Z553⟩,⟨(R u36 Z1723 36),Z5811,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2560,Z7224,Z2560,Z2560⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R Z5271 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6744 u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2860,(R Z7527 u28 28),Z2860,Z2860⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4624,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5395 u26 26),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2221,(R Z6868 u99 99),Z2221,Z2221⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7827 u99 99),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4783 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R Z5580 u29 29),Z1389,Z1389⟩,⟨Z2411,Z7024,Z2411,Z2411⟩,Z3649⟩,⟨⟨Z592,(R (R Z4978 u14 14) u29 29),Z592,Z592⟩,⟨(R Z1764 u100 100),Z5842,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7275 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3884⟩,⟨⟨(R u84 Z901 84),(R Z5291 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1992 7),Z6767,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2885 52),(R Z7614 u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4292 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4654,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5411 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2250 36),(R Z6892 u74 74),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3352⟩,⟨⟨(R u1 Z398 1),Z4857,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,Z5755,Z1484,Z1484⟩,⟨Z2459,(R (R Z7100 u74 74) u99 99),Z2459,Z2459⟩,Z3716⟩,⟨⟨(R Z649 u79 79),(R (R Z5197 u22 22) u26 26),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5860,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2719,Z7383,Z2719,Z2719⟩,Z4028⟩,⟨⟨(R Z942 u20 20),(R Z5316 u26 26),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2044,Z6792,Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z7714 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z5363 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2117 121),Z6830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z7754 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z296,Z4700,Z296,Z296⟩,⟨(R u121 Z1271 121),Z5481,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2281,Z6959,Z2281,Z2281⟩,Z3430⟩,⟨⟨Z529,Z4893,Z529,Z529⟩,⟨(R u32 Z1614 32),Z5791,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2512 57),(R Z7163 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩,⟨⟨Z795,(R (R Z5233 u22 22) u29 29),Z795,Z795⟩,⟨Z1911,Z6726,Z1911,Z1911⟩,⟨Z2836,Z7458,Z2836,Z2836⟩,(R Z4112 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R Z5383 u26 26),Z1070,Z1070⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6851,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7788,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4745 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1362 u28 28),(R Z5556 u29 29),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R (R Z6994 u28 28) u99 99),Z2336,Z2336⟩,Z3547⟩,⟨⟨Z561,(R (R Z4943 u14 14) u26 26),Z561,Z561⟩,⟨Z1743,Z5817,Z1743,Z1743⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7250 u28 28) u99 99),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5276 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z6749,Z1957,Z1957⟩,⟨Z2865,(R Z7588 u28 28),Z2865,Z2865⟩,(R (R Z4260 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5399 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2237 u99 99),Z6874,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7834,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4794 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨Z2428,(R (R Z7043 u28 28) u74 74),Z2428,Z2428⟩,Z3665⟩,⟨⟨(R Z596 u74 74),(R Z5036 u14 14),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u36 Z1773 36),Z5846,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7287,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3947⟩,⟨⟨(R u84 Z905 84),(R Z5298 u22 22),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1997 7),Z6773,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z2913 128),Z7631,(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4303 u26 26)⟩⟩,⟨⟨⟨Z247,Z4663,Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5415 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R Z6896 u74 74),Z2254,Z2254⟩,Z3375⟩,⟨⟨(R u65 Z428 65),Z4867,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5768,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7123 u74 74),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5201 u22 22) u26 26),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5866,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7404 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4046⟩,⟨⟨(R u84 Z948 84),(R Z5320 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2070,Z6806,Z2070,Z2070⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7733 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4387 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28856 ok28856)
