import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s42124 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7969714090555602108424) (lf 155653)) (node (lf 1368227) (lf 1053968763756265483) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 8634112148975479734316) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369789637) (lf 9372062994310682837068) (lf 15369789637) (lf 15369789637))) (node (node (lf 221195) (lf 3375481) (lf 7453205258689818394636) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1116978477548503068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1035926877187555380) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 1117021358502264922) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940553) (lf 94564040146951) (lf 7674728322658879438870) (lf 14026940553)) (node (lf 132503030833321) (lf 8633886966795087544360) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 1080969471201968192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 1103492969312894996) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 125353654517832) (lf 972870984980430890) (lf 85232590957989897410068490)) (node (lf 2089147) (lf 9150620980841263448104) (lf 2089147) (lf 2089147)) (node (lf 794653) (lf 1117009263874179144) (lf 794653) (lf 794653)) (node (lf 3252619) (lf 1130534360165761072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 3293521) (lf 7453277314084833198088) (lf 1204359)) (node (lf 11611218053) (lf 6346436651858344083484) (lf 11611218053) (lf 11611218053)) (node (lf 1663051) (lf 864790089333997620) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 8412724220483030745172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 8781587004781436207116) (lf 112711552966797)) (node (lf 164929965760554) (lf 9150539909450900865052) (lf 164929965760554) (lf 164929965760554)) (node (lf 62127843418185) (lf 8634112153373526245428) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 9372026978707803340900) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 918833289358835764) (lf 7453250302382673575962) (lf 7748434236364146507923)) (node (lf 1482931) (lf 8412580081105698816040) (lf 1482931) (lf 1482931)) (node (lf 135804116066455) (lf 9371900858127027437632) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859795) (lf 1130494776270176282) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 116557561413716) (lf 891820485338775620) (lf 88521223397525)) (node (lf 15235326147) (lf 837764094731173932) (lf 15235326147) (lf 15235326147)) (node (lf 105785658223678075989245982) (lf 1026943867054456904) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211535) (lf 138002668781648) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 7969903241739952013320) (lf 10000343173)) (node (lf 10846892702916925472774) (lf 9150359765465805717532) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1053955576127045770) (lf 1026919677798449204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500754985) (lf 9372026969911710318676) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187979) (lf 1080949681804935196) (lf 7969741118750436147220) (lf 1187979)) (node (lf 7449485359) (lf 9150593952646429409308) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1053944574500208698) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203907735727) (lf 1130494775062216712) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519248516) (lf 864793392365174842) (lf 909815092638990368) (lf 954862087519248516)) (node (lf 1368215) (lf 1144006672785145896) (lf 1368215) (lf 1368215)) (node (lf 8120901719) (lf 8486511185782886891584) (lf 8120901719) (lf 8120901719)) (node (lf 16712130791) (lf 1130514567882424352) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829787) (lf 1080981567642140758) (lf 1071965570348154950) (lf 10805829787)) (node (lf 125908377247941) (lf 1035922479140896812) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 1117024657037197384) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 630578721601978376) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3441003) (lf 7231790286609372577804) (lf 1630343)) (node (lf 7046766631) (lf 864776895194464284) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 954862083089530932) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076604459) (lf 1026943867054456922) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 1008898684568207400) (lf 8781623037976501747732) (lf 1140957193)) (node (lf 62125695672361) (lf 7895981175048344272936) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 8855473085556978401338) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 1130488178260787212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 729111) (lf 1008911878707740736) (lf 8781587019075087368230) (lf 729111)) (node (lf 172627285393450) (lf 1008898681950912552) (lf 172627285393450) (lf 172627285393450)) (node (lf 123159866687700) (lf 963882476215304264) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056427) (lf 1130500274902138922) (lf 2056427) (lf 2056427))) (node (node (lf 6510092321) (lf 139647037456474) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151171) (lf 9371909854331165917228) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772459235) (lf 1053954470105006156) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 7305586267904576503816) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 6494001586253917896712) (lf 155659)) (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 8855491092258906521644) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 8486466160781729382484) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 3473785) (lf 7453250294686092181516) (lf 1269899)) (node (lf 129204361732267) (lf 8412634117704157593628) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 1144013269855060020) (lf 16040730831) (lf 16040730831)) (node (lf 16175177957) (lf 1144050653250650202) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 7674755344256643710998) (lf 1204243)) (node (lf 106114751733905) (lf 837761894499958824) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311441748119) (lf 918839883140268096) (lf 119311441748119) (lf 119311441748119)) (node (lf 1666396739890462770) (lf 1130488178931875862) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6862900449933387776138) (lf 128652189450312) (lf 7969885249331675054128) (lf 6862900449933387776138)) (node (lf 1581121) (lf 9371999924124690235432) (lf 1581121) (lf 1581121)) (node (lf 12839366270349736509468) (lf 1026938369496236104) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3482023) (lf 1130514570432561222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3359063) (lf 7305793433487435923464) (lf 1335435)) (node (lf 15369314437) (lf 7527028272577902870556) (lf 15369314437) (lf 15369314437)) (node (lf 99740291179273090748661770) (lf 864790090541957172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071983720075411622) (lf 9371954912317672259668) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980976582794) (lf 85771235688476) (lf 7674521155976508391444) (lf 7527046286980976582794)) (node (lf 11879686315) (lf 9150548916650155622428) (lf 11879686315) (lf 11879686315)) (node (lf 101553310987325458780586000) (lf 8855491096656953032756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 110620845065368920025317422) (lf 9371999958209550696550) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704687637) (lf 98965106933812) (lf 891797395594592282) (lf 5704687637)) (node (lf 1532083) (lf 9150449844055423057960) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 8634040102376557953088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 1130512368456482842) (lf 2040053) (lf 2040053))) (node (node (lf 720662262378037388) (lf 1035944469373550603) (lf 936856481612562500) (lf 720662262378037388)) (node (lf 14161633475) (lf 864785691287486508) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862863) (lf 1035953265466703944) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 138003205652568) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155205) (lf 3457381) (lf 7969930263337716285448) (lf 1155205)) (node (lf 10847144907794593103878) (lf 7822230220953321111580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 1116991671688036404) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227497) (lf 1117010363385856086) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695889) (lf 774711497837576199) (lf 7453277320681902964756) (lf 1695889)) (node (lf 11879702699) (lf 8634112140179386712092) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 8633995063081749282874) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203773485263) (lf 1130512367248523272) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429642899) (lf 1053944574500093959) (lf 1071944679627227168) (lf 14429642899)) (node (lf 135251876954262) (lf 8486421100596199784488) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526426865737) (lf 8855464081656258527296) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783959) (lf 137999447556128) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671579287) (lf 123154362794074) (lf 972891875701358672) (lf 10671579287)) (node (lf 954875284410613892) (lf 918828888023990316) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025113761) (lf 8265096220299510841420) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326247) (lf 6493920521460625080328) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 7969660049559096819724) (lf 40134926016521)) (node (lf 57727649128457) (lf 864776896402423836) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 8634031088580233429044) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1630361895557480490) (lf 1117015860944044122) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 1053934678895296519) (lf 7305631311597431685142) (lf 2214731785)) (node (lf 62126769446929) (lf 8486276985408123666472) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 9371999934020294885434) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792661942320) (lf 1130500272888872972) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 729109) (lf 1053947875249963072) (lf 7453277332776530870314) (lf 729109)) (node (lf 12550824091) (lf 1080956277062582312) (lf 12550824091) (lf 12550824091)) (node (lf 136354476007636) (lf 1035940071326974024) (lf 136354476007636) (lf 136354476007636)) (node (lf 16779215084) (lf 1130517867088445482) (lf 16779215084) (lf 16779215084))) (node (node (lf 123708011454623) (lf 1035951066443415563) (lf 123708011454623) (lf 123708011454623)) (node (lf 963883583311200390) (lf 1053936877918961708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007363) (lf 8412724216084984234060) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 8191029983444245594120) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 8781397851398063046664) (lf 548883)) (node (lf 15235113123) (lf 1080992562758418538) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 9372026947921477763116) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798918) (lf 9371909876321398472788) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217805837) (lf 3359103) (lf 7674728317161321299980) (lf 42334217805837)) (node (lf 129205167022243) (lf 9150503880653881835548) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 8855446060660679245876) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 9150639026026098540640) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 8191327228716233981974) (lf 10403094675)) (node (lf 7084346957107568115856) (lf 8855274917277769089064) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 135804250415303) (lf 7896161332227578953792) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 1130512368188047382) (lf 2007219) (lf 2007219))) (node (node (lf 837756402512576650) (lf 139647305891912) (lf 7969930285327948841008) (lf 837756402512576650)) (node (lf 12953452704) (lf 7084360466799689891884) (lf 12953452704) (lf 12953452704)) (node (lf 69825498701911) (lf 1144031961552699464) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 138001997692998) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3490135) (lf 882780300735184904) (lf 1597603)) (node (lf 15369412741) (lf 8486258964412544385052) (lf 15369412741) (lf 15369412741)) (node (lf 129206509478091) (lf 8633941016587685855284) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243941) (lf 8634112170965712289876) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385041) (lf 1008892087766876188) (lf 7305604288900155785236) (lf 385041)) (node (lf 11879686285) (lf 1053928081825939484) (lf 11879686285) (lf 11879686285)) (node (lf 123709085573325) (lf 9372062981116543303732) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090855) (lf 9150666053121420951658) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626117) (lf 1026919680415924276) (lf 7453277327278972731424) (lf 99516339626117)) (node (lf 12550824083) (lf 963862685005971496) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1008911876090445888) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1130522264061280282) (lf 2023543) (lf 2023543))) (node (node (lf 87971467526284) (lf 1117009265149542484) (lf 909835983359918150) (lf 87971467526284)) (node (lf 55530236715075) (lf 8412580083304722071596) (lf 55530236715075) (lf 55530236715075)) (node (lf 1008928926440472734) (lf 1144039658134208584) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 138004682096744) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3408231) (lf 972852293282758664) (lf 1613957)) (node (lf 15503515811) (lf 8412526031313100505116) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 918833286070501428) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 9150611998930776129622) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302663) (lf 810740300963545128) (lf 882786897804951572) (lf 1302663)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 963872580879171642) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017710) (lf 1130522262853320712) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675913) (lf 1116994971229945914) (lf 7453277330577507614758) (lf 1543675913)) (node (lf 434217) (lf 954855486019764264) (lf 434217) (lf 434217)) (node (lf 6510288969) (lf 9150620994035402981440) (lf 6510288969) (lf 6510288969)) (node (lf 2023639) (lf 1130512369261789222) (lf 2023639) (lf 2023639))) (node (node (lf 14966579351) (lf 126453166162010) (lf 8781650096957661364312) (lf 14966579351)) (node (lf 1026937276964839556) (lf 8486457131592242069548) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709957996704) (lf 9150539935839179931724) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309867) (lf 7674512142180183867400) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 7231799293808627335180) (lf 756683911430455428)) (node (lf 97318121824393) (lf 9371810766343270563868) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 963869282344288308) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 1080989262411497562) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 1080956278606266408) (lf 8191075027137100775446) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 9371720700947792756776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9002984002601856041108) (lf 918839882200711232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 1130525561656688652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 729097) (lf 1144019867529101376) (lf 7453376411968333201450) (lf 729097)) (node (lf 12953542831) (lf 8634085125178692206632) (lf 12953542831) (lf 12953542831)) (node (lf 52232909840411) (lf 1144026463994478664) (lf 52232909840411) (lf 52232909840411)) (node (lf 210015244697694) (lf 1130534359763107882) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 123708011454609) (lf 1117015862219309152) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466157489704943750) (lf 8412724198492798189612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8634112179769926238370) (lf 9150593979034708475980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359035) (lf 7231817306008113594376) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 7969759126551875895304) (lf 1204357)) (node (lf 12148121763) (lf 1117024658043895920) (lf 12148121763) (lf 12148121763)) (node (lf 57730333745161) (lf 8264979113515059462196) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526567) (lf 1053958868151517268) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 3473791) (lf 7674755338759085572108) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 8412670146501176623132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 8634103146174271488052) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 9150621013826612281444) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 864790093561856052) (lf 7453205266386399789082) (lf 12013723795)) (node (lf 8855301943827497287824) (lf 7527136365566029725736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 122609976631447) (lf 8486457142587358347328) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 1130525562327777302) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 1035940071326973963) (lf 8781623053369664536624) (lf 15944730714125)) (node (lf 5033746499) (lf 810742496966901804) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451359) (lf 128649974726728) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244301) (lf 1130525565817438282) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 8191246156226359771144) (lf 4630585349)) (node (lf 1026919682362589316) (lf 7527046286976412385308) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 927853687049044106) (lf 918833285130944564) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642343) (lf 8855491114249139077204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385055) (lf 1035913683047514123) (lf 6272613642368306118676) (lf 385055)) (node (lf 1062946280693907596) (lf 8412724189696705167388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556881) (lf 9371810782835944980538) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735783) (lf 1130484879457419272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810733704834072708) (lf 1080962875944468532) (lf 891800694129475616) (lf 810733704834072708)) (node (lf 134152566751380) (lf 1035920280117641256) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 1080969471202115648) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 1130494776672829472) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612447) (lf 1008923973604081750) (lf 8191327255104513048646) (lf 6375612447)) (node (lf 55531042086981) (lf 918828887084433452) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915261587614) (lf 1144040757645852744) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211553) (lf 7231754255613330292744) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3309929) (lf 5903624713299868942348) (lf 581639)) (node (lf 3288670247) (lf 9150395794262824747036) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 8855355988668131672116) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 9150639020528540401750) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1695903) (lf 92368305455144) (lf 8191264177221939052564) (lf 1695903)) (node (lf 16040452263) (lf 6862963506918730334248) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1144016568389943354) (lf 14430134467) (lf 14430134467)) (node (lf 9372022478413690945710) (lf 1130534357481406472) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 270359) (lf 954868683179196480) (lf 7969903258232626429990) (lf 270359)) (node (lf 8120705065) (lf 8855392010868080934952) (lf 8120705065) (lf 8120705065)) (node (lf 136903762043093) (lf 9150666030031676768320) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712122612) (lf 1130522264866586662) (lf 16712122612) (lf 16712122612))) (node (node (lf 2214830097) (lf 131950724382810) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 963864884297777196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 9150548943038434689100) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 5682272789415183171592) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92368641532038) (lf 3482023) (lf 6272586616372495335436) (lf 92368641532038)) (node (lf 32438747504683) (lf 85767947354140) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 9150548929844295155764) (lf 6375989323) (lf 6375989323)) (node (lf 9224444023324234498218) (lf 1080990361923141722) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 11879456909) (lf 1116985075893731368) (lf 7453277321781414592534) (lf 11879456909)) (node (lf 106114751783081) (lf 810740297943646248) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232775721031) (lf 1008911876090298432) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919390896) (lf 1130488178797658132) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50031738724379) (lf 117657073008712) (lf 7969903260431649685546) (lf 50031738724379)) (node (lf 1581215) (lf 8855464068462118993960) (lf 1581215) (lf 1581215)) (node (lf 745549) (lf 1026937269984591944) (lf 745549) (lf 745549)) (node (lf 17114718431) (lf 1130517867491098672) (lf 17114718431) (lf 17114718431))) (node (node (lf 1008911880453079184) (lf 1080989263955099748) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 8634103141776224976940) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603338648727339076) (lf 8634112166567665778764) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408193) (lf 7231844327605877866504) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 8191075019440519381000) (lf 286725)) (node (lf 1400995) (lf 1080990363466727526) (lf 1400995) (lf 1400995)) (node (lf 48933166964745) (lf 8855473077860397006892) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 963886874530332756) (lf 15906676933) (lf 15906676933))) (node (node (lf 352267) (lf 3408249) (lf 7969714092754625363980) (lf 352267)) (node (lf 90068884478223274941366282) (lf 7896125283639350624284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1053941275965472820) (lf 14027448523) (lf 14027448523)) (node (lf 15906726117) (lf 1144042956669141082) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879587985) (lf 94567060422700) (lf 882787997316579350) (lf 11879587985)) (node (lf 106114751766673) (lf 8855247895680004816936) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 1116998268757803072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 1130514567077117972) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 126452897726536) (lf 1071950177185366058) (lf 87421711769747)) (node (lf 2089135) (lf 9371981909726180720680) (lf 2089135) (lf 2089135)) (node (lf 696397) (lf 1144030862041055304) (lf 696397) (lf 696397)) (node (lf 3285391) (lf 1130517868833275972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 3342673) (lf 7674638242969750470664) (lf 1335431)) (node (lf 15369347241) (lf 6641584557038233780252) (lf 15369347241) (lf 15369347241)) (node (lf 58829979623499) (lf 7527136372163099492404) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 8486511196778003169364) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 810733704162213916) (lf 1071933684510949388) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 9371900838335818137628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192781) (lf 8855473082258443518004) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324327) (lf 9372063007504822370404) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 954862086109429812) (lf 8781415875692177211418) (lf 1220629)) (node (lf 12550840499) (lf 8486367057400671240232) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 963875879414054976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 1130496975293464602) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 1008922873824018516) (lf 7674755369545411149892) (lf 88521223397517)) (node (lf 13624729795) (lf 8486340038001930223660) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 1080987063388209224) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244303) (lf 1130534362313244752) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122437) (lf 3375461) (lf 8191264170624869285896) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 7084360458003596869660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1035926877187407924) (lf 1679437) (lf 1679437)) (node (lf 57731273269289) (lf 9372062998708729348180) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187975) (lf 1116978478555529244) (lf 747678908983590932) (lf 1187975)) (node (lf 3154468903) (lf 9371954881531346681884) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 1080966172667084858) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773485287) (lf 1130496974085505032) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 102263910105146) (lf 8781559994178788212768) (lf 1237015)) (node (lf 2023591) (lf 7822338313941447966760) (lf 2023591) (lf 2023591)) (node (lf 53332287332425) (lf 8634085138372831739968) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 1130517866417356832) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829783) (lf 1117010364392734806) (lf 7969930299621600002122) (lf 10805829783)) (node (lf 117111747289221) (lf 1053936877918814252) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 1144046255204073544) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 5534689829625983565832) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3457387) (lf 7305577262904345001996) (lf 1122313)) (node (lf 57727112241161) (lf 7527136358968959959068) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027697860) (lf 8265096207105371308084) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1630363545429098570) (lf 1035951066443415642) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 1026913083346157608) (lf 5903651740395191353366) (lf 2214731789)) (node (lf 62126769446957) (lf 774711500924616744) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 9150620990736868098106) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 62129454063665) (lf 1130491476795719692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214764553) (lf 1026926277485690944) (lf 8191327237512327004198) (lf 2214764553)) (node (lf 172627285327898) (lf 1026913080728829992) (lf 172627285327898) (lf 172627285327898)) (node (lf 1117015867454570708) (lf 112156226453576) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056379) (lf 1130511270018580522) (lf 2056379) (lf 2056379))) (node (node (lf 87046201075363972919820304) (lf 139647305891930) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486173379) (lf 1008900880974168108) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369789635) (lf 1080976068271882316) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 7453160220494521352200) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 7453232278088559411208) (lf 286731)) (node (lf 12013854883) (lf 1117019160754192486) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 9150638997438796218412) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 8634040113371674230868) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 3187075) (lf 8781415867995595816972) (lf 1400971)) (node (lf 129205167038635) (lf 8486421093999130017820) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 8412724202890844700724) (lf 13893198023) (lf 13893198023)) (node (lf 16175177933) (lf 9150612004428334268512) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 1053936880133685292) (lf 7969903249436533407766) (lf 1812111379)) (node (lf 132504104607913) (lf 837761895707918376) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881991) (lf 8265060184905422045248) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 1130491477466808342) (lf 2023669) (lf 2023669))) (node (node (lf 711654513434574986) (lf 131950724382792) (lf 7969903263730184568880) (lf 711654513434574986)) (node (lf 4362477601) (lf 9150666016837537234984) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 1053959967663112264) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1130517868967493702) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3408215) (lf 7453367386077380771848) (lf 1597579)) (node (lf 12148121733) (lf 7822176177757792567324) (lf 12148121733) (lf 12148121733)) (node (lf 99740291233317385855918090) (lf 8265006135112823734324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108012517094375590) (lf 8855464092651374805076) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980775231620) (lf 918820095219302428) (lf 7969669061156398088212) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 1008892084881145884) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 9150639001836842729524) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110621361578709332567638062) (lf 9150666050922397696102) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516339626131) (lf 98965375369268) (lf 7969903251635556663322) (lf 99516339626131)) (node (lf 1466531) (lf 9371810772940340330536) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 8855401031261475225664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 1103492969715548186) (lf 2007269) (lf 2007269))) (node (node (lf 87971467575444) (lf 1080980467862077524) (lf 972885278631592004) (lf 87971467575444)) (node (lf 15235375299) (lf 7822284272944942678060) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862815) (lf 1053967664244621384) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 1130534362850115672) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 936823496263729160) (lf 13221601413)) (node (lf 11342766243) (lf 7896017197248293535772) (lf 11342766243) (lf 11342766243)) (node (lf 5167996997) (lf 1144013269854912564) (lf 5167996997) (lf 5167996997)) (node (lf 66527500738633) (lf 1144031961552732246) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 774711503944515624) (lf 7969786154746709934100) (lf 1302667)) (node (lf 11879702695) (lf 8855473069064303984668) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 9371864826031473524794) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 1103492968507588616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 1053944574500093963) (lf 7453250308979743342630) (lf 14429708439)) (node (lf 4362510377) (lf 8633995053186144632872) (lf 4362510377) (lf 4362510377)) (node (lf 5973385289) (lf 9150611986836148224064) (lf 5973385289) (lf 5973385289)) (node (lf 2089207) (lf 1130534359092019232) (lf 2089207) (lf 2089207))) (node (node (lf 1302683) (lf 123154631229530) (lf 8781623070961850581072) (lf 1302683)) (node (lf 1026932878448541828) (lf 7896161321232462676012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709622460577) (lf 8412670172889455689804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162411) (lf 7231790284410349322248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899282953) (lf 3285391) (lf 8191020978444014092300) (lf 4899282953)) (node (lf 7046766601) (lf 8265006121918684200988) (lf 7046766601) (lf 7046766601)) (node (lf 1062963875027648652) (lf 8855392017465150701620) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131407546245347) (lf 1144037459110920282) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 3288473609) (lf 1053934680841994280) (lf 7453205264187376533526) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 8633850937998068514856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 9150666026733141884986) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792259289136) (lf 1130512367516958732) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 270345) (lf 1080969473014235200) (lf 7969786166841337839658) (lf 270345)) (node (lf 12550758555) (lf 1116985074618417192) (lf 12550758555) (lf 12550758555)) (node (lf 6376087627) (lf 1053954470104891464) (lf 6376087627) (lf 6376087627)) (node (lf 2089087) (lf 1130522265135022122) (lf 2089087) (lf 2089087))) (node (node (lf 106113677893777) (lf 1080987064931844192) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 1080958476085837868) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007331) (lf 8486511192379956658252) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 675614717875765256) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 6494019600652427411464) (lf 548899)) (node (lf 11611218083) (lf 1117021359509012586) (lf 11611218083) (lf 11611218083)) (node (lf 57730333810761) (lf 9372062976718496792620) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798886) (lf 1008922871206723668) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 882782499758440460) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 9371864809538799108124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 9150593965840568942644) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 9150666047623862812768) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 1144008871808172039) (lf 972859989864153110) (lf 12013707411)) (node (lf 8855301943827497320616) (lf 9150422822457658785832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311441649815) (lf 954868680159297600) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 1130514567211335702) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 954875280517398604) (lf 936845486496284720) (lf 1286173)) (node (lf 1597507) (lf 810742495758942252) (lf 1597507) (lf 1597507)) (node (lf 69825498701855) (lf 123151745499208) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326217) (lf 1130534361642156102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7453376393276635529224) (lf 7158066364012550996100)) (node (lf 810742502202294404) (lf 8855193845887406506012) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 129206375243971) (lf 8855301945472603127860) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755045) (lf 8855473099850629562452) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 1026906486007955484) (lf 7453178241490100633620) (lf 647185)) (node (lf 15906250925) (lf 1080949679992815644) (lf 15906250925) (lf 15906250925)) (node (lf 132505178595533) (lf 864793387868880954) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 9372063010803357253738) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670533) (lf 1035926877187244043) (lf 7674728328156437577760) (lf 117108525670533)) (node (lf 1482805) (lf 92365017120808) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 1026926274868363328) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523817079) (lf 1130525562596212762) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 1144030862645379156) (lf 8781560015069509140550) (lf 1302559)) (node (lf 46734412161093) (lf 8486367059599694495788) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621446814) (lf 1053968763756265544) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277083) (lf 5460866824533992112136) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3424615) (lf 1071931485487693832) (lf 73735)) (node (lf 15503581351) (lf 8486313007608072929308) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 8265060178308352278580) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 8855473100950141190230) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1433735) (lf 810740301231980584) (lf 891794097059708948) (lf 1433735)) (node (lf 1433771) (lf 9371999917527620468764) (lf 1433771) (lf 1433771)) (node (lf 14430150867) (lf 1008908577555562554) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 1130525561388253192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 188437) (lf 1116994971498381370) (lf 792724800862027814) (lf 188437)) (node (lf 8120606761) (lf 8265096200508301541416) (lf 8120606761) (lf 8120606761)) (node (lf 8120967257) (lf 8855491103254022799424) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 1103492970520854566) (lf 2039929) (lf 2039929))) (node (node (lf 1826975) (lf 128649974726663) (lf 1071975465952804952) (lf 1826975)) (node (lf 1630279) (lf 8634031084182186917932) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 9371900864724097204300) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375405) (lf 7969660047360073564168) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79174032212100) (lf 3408241) (lf 7453160222693544607756) (lf 79174032212100)) (node (lf 11879653513) (lf 918820090991411228) (lf 11879653513) (lf 11879653513)) (node (lf 6376005711) (lf 8265105214304626065460) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 1117018059967332442) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 1080956277062172683) (lf 720658410730946582) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 7084360464600666636328) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098995421161226388) (lf 954868679756546112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057660081) (lf 137998105378828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 112159514787912) (lf 7969885246033140170794) (lf 1269787)) (node (lf 12953542815) (lf 8855446054063609479208) (lf 12953542815) (lf 12953542815)) (node (lf 12765570287405265141786) (lf 963886874261880904) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 210015244632158) (lf 1130512369932877872) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 864779649745649808) (lf 1144037459715145824) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 8486511174787770613804) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 9371954907919625748556) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7305604282303086018568) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 8191120055436793167880) (lf 1335429)) (node (lf 15369347235) (lf 1117024658312331376) (lf 15369347235) (lf 15369347235)) (node (lf 99135754527527676485877828) (lf 8633913994989921583156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 127008828350631) (lf 1080980466318393428) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 3506559) (lf 7969903243938975268876) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 8486457122796149047324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523156041) (lf 8855464075059188760628) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574827) (lf 8855491123045232099428) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 864790093830291508) (lf 7969714100451206758426) (lf 14161207443)) (node (lf 8855301943827363070096) (lf 7822284270745919422504) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 118211661586583) (lf 8634031095177303195712) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 137998776467478) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 1117004866834595916) (lf 1071953475720249392) (lf 1946378253)) (node (lf 13356277955) (lf 8264952087519248678956) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 131948912263240) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293453) (lf 138002266128458) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 891787499989942280) (lf 1409392645)) (node (lf 1026919682631024772) (lf 7895981168451274506268) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 8634004080183119200394) (lf 954862082686779444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454243913) (lf 9150639019429028773972) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647199) (lf 1035913685531148316) (lf 7453205263087864905748) (lf 647199)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 918836583665827898) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058063) (lf 1130485978969063432) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954848892909928580) (lf 1116991672695062580) (lf 7674755349754201849888) (lf 954848892909928580)) (node (lf 1466535) (lf 1053934678895558696) (lf 1466535) (lf 1466535)) (node (lf 6510288983) (lf 1116998268757950528) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 1130496975696117792) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080595991) (lf 1035945568885194763) (lf 972886378143219782) (lf 2080595991)) (node (lf 117111747289283) (lf 954857684640268332) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 1080992560946430024) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7453115184498247565320) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3342697) (lf 6124985642184786214924) (lf 1122439)) (node (lf 26940786663433) (lf 9371756723147742019612) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 9150503893848021368884) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487591464) (lf 9150666042126304673878) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1695919) (lf 918826692289069096) (lf 936830093333495828) (lf 1695919)) (node (lf 1958063) (lf 7084324435803647606824) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1103463281961631756) (lf 1974385) (lf 1974385))) (node (node (lf 5972959255) (lf 963875882433953856) (lf 909818391173873702) (lf 5972959255)) (node (lf 991297) (lf 9150539916047970631720) (lf 991297) (lf 991297)) (node (lf 136904298930391) (lf 9372026958916594040896) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 1130525563401519142) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4362346525) (lf 136347495645191) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 8265105209906579554348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181475939) (lf 1008918473160212556) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 5903633718300100444168) (lf 3522861) (lf 3522861)))) (node (node (node (lf 92368641532036) (lf 3359091) (lf 7453178237092054122508) (lf 92368641532036)) (node (lf 58827831877675) (lf 1008892084880998428) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 9371909858729212428340) (lf 7449731147) (lf 7449731147)) (node (lf 9224444023324234301610) (lf 1117019159478976602) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14026940557) (lf 1144006673389568040) (lf 7969786155846221561878) (lf 14026940557)) (node (lf 132503030849705) (lf 8264952085320225423400) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775720983) (lf 1026926274868215872) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124760752) (lf 1130491477332590612) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 50031738740763) (lf 9060433992) (lf 8191264189316566958122) (lf 50031738740763)) (node (lf 2089153) (lf 9150611973642008690728) (lf 2089153) (lf 2089153)) (node (lf 745501) (lf 1035944469373550664) (lf 745501) (lf 745501)) (node (lf 1148555360443678942) (lf 1130522265537675312) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1008911880453062800) (lf 1080989264223535204) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852103) (lf 8855464070661142249516) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848542276) (lf 9150621000632472748108) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440961) (lf 7305631303900850290696) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 720650714149552136) (lf 548869)) (node (lf 1466531) (lf 1080990361923141643) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 9150620983040286703660) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008066820260036) (lf 8265105231896812109908) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 614411) (lf 3424633) (lf 720652913172807692) (lf 614411)) (node (lf 90068884532267570048622602) (lf 918820091930968092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 1080962874132348980) (lf 14027448519) (lf 14027448519)) (node (lf 15906726093) (lf 1117024657037197402) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027071633) (lf 94567328858156) (lf 7674737329858134196246) (lf 14027071633)) (node (lf 132504104607917) (lf 9150395800859894513704) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110882003) (lf 1144019866924679232) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 134700107366420) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 126450682888203) (lf 7969876242132420296752) (lf 102815008792731)) (node (lf 2089119) (lf 8855491090059883266088) (lf 2089119) (lf 2089119)) (node (lf 696349) (lf 117653784674376) (lf 696349) (lf 696349)) (node (lf 3318163) (lf 1130525565414785092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3473749) (lf 7969786148149640167432) (lf 1597575)) (node (lf 12148088965) (lf 7084306414808068325404) (lf 12148088965) (lf 12148088965)) (node (lf 58829979639883) (lf 7822284277342989189172) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846534) (lf 8855446078252865290324) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7526974222789667537028) (lf 837755301926486044) (lf 5903633724897170210836) (lf 7526974222789667537028)) (node (lf 164929764409356) (lf 963856088204754972) (lf 164929764409356) (lf 164929764409356)) (node (lf 62128917192777) (lf 9150620987438333214772) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 8855491124144743727206) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3557007381) (lf 954862086377865268) (lf 7453277323980437848090) (lf 3557007381)) (node (lf 12148170915) (lf 8633941009990616088616) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 8265105220901695832128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 1130500273828397082) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 1008922874092453972) (lf 909834883848290372) (lf 86322065875085)) (node (lf 14161600707) (lf 9150422824656682041388) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862871) (lf 1117015860944044104) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 1130525566756962392) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 909801898499457032) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 810733699665920028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388921925) (lf 1053941275965325364) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 1053959967663145046) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 7453250299084138692628) (lf 1302673)) (node (lf 7449468971) (lf 9150611967044938924060) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 1116994970222919738) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 131407411994831) (lf 1130500272620437512) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777031044682629126) (lf 102263910252602) (lf 8191327234213792120864) (lf 10256777031044682629126)) (node (lf 2023575) (lf 8265060171711282511912) (lf 2023575) (lf 2023575)) (node (lf 66526963769429) (lf 9150593972437638709312) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040055) (lf 1130522264463933472) (lf 2040055) (lf 2040055))) (node (node (lf 1319071) (lf 1117010364661170262) (lf 972888577166475338) (lf 1319071)) (node (lf 125908377182341) (lf 1080958476085690412) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179345) (lf 1144050653250650184) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 5682263782215928414216) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2751602697) (lf 3539307) (lf 7453151215494289850380) (lf 2751602697)) (node (lf 3288670217) (lf 7822284264148849655836) (lf 3288670217) (lf 3288670217)) (node (lf 936861435992506508) (lf 8412670159695316156468) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630363545429098538) (lf 1053965465221333082) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 1035920282332479528) (lf 7453178242589612261398) (lf 3288473613)) (node (lf 62125695672337) (lf 8264916056523206393896) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 9371981919621785370682) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662138960) (lf 1130494775330652172) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 270357) (lf 1035933476472012864) (lf 972868785957175334) (lf 270357)) (node (lf 1414162721943142426) (lf 1035920280117788712) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354006221012) (lf 1008918473160097864) (lf 136354006221012) (lf 136354006221012)) (node (lf 2056429) (lf 1130512369530224682) (lf 2056429) (lf 2056429))) (node (node (lf 106113677910173) (lf 1026943869403299936) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023044291) (lf 1026915279752085548) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 1117004865827717196) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 7674521149379438624776) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 8191102041038283653128) (lf 548875)) (node (lf 15235080355) (lf 1144040757645852683) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 9371999926323713490988) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 8855401042256591503444) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 3219847) (lf 7453277316283856453644) (lf 1663115)) (node (lf 102816082649251) (lf 8633995046589074866204) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 8486511179185817124916) (lf 14966972619) (lf 14966972619)) (node (lf 16175177901) (lf 8855473106447699329120) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1080958477897957420) (lf 8191264178321450680342) (lf 1812127763)) (node (lf 132503030800529) (lf 8486340035802906968104) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804653084887) (lf 8633995066380284166208) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056437) (lf 1130496975025029142) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759242) (lf 136348502523976) (lf 8191264192615101841456) (lf 837756402579759242)) (node (lf 175926222913568) (lf 9372026945722454507560) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034775) (lf 1080981565829988424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 1130522267014070342) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3424599) (lf 7674728314962298044424) (lf 1335443)) (node (lf 15369412781) (lf 756690505345335324) (lf 15369412781) (lf 15369412781)) (node (lf 99740291233317385788735498) (lf 8412580087702768582708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720617126) (lf 9150611997831264501844) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 139275) (lf 954848892238331932) (lf 675621314945531924) (lf 139275)) (node (lf 11611234445) (lf 1026906483659063324) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461298487312) (lf 9371999930721760002100) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110621361578709332299202606) (lf 9372026979807314968678) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670547) (lf 1008905281637974068) (lf 7453232291282698944544) (lf 117108525670547)) (node (lf 1466515) (lf 918826688061177896) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 9150548936441364922432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007253) (lf 1130514567479771162) (lf 2007253) (lf 2007253))) (node (node (lf 87971467575436) (lf 1080980468130512980) (lf 999906876395864132) (lf 87971467575436)) (node (lf 8338874188302428700867) (lf 7896071249239915102252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579599) (lf 1080989262411497544) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277079) (lf 138003608305758) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3539301) (lf 8781587002582412951560) (lf 1220741)) (node (lf 11745435815) (lf 810733700873879580) (lf 11745435815) (lf 11745435815)) (node (lf 42336231399437) (lf 7822338320538517733428) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738601) (lf 9150593984532266614870) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433739) (lf 774711497837576203) (lf 792714905257377812) (lf 1433739)) (node (lf 1450159) (lf 9150620974244193681436) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 7896161328929044070458) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452495) (lf 1130514566271811592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 963857191810515078) (lf 1053944576715079738) (lf 765703203097755686) (lf 963857191810515078)) (node (lf 532533) (lf 8855355982071061905448) (lf 532533) (lf 532533)) (node (lf 8120901717) (lf 8634112159970596012096) (lf 8120901717) (lf 8120901717)) (node (lf 16577781975) (lf 1130496976098770982) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579355) (lf 125353654517850) (lf 1071971067906293840) (lf 14966579355)) (node (lf 1026937276495052932) (lf 954857685043019820) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709958062288) (lf 8486457149184428113996) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195179) (lf 7305577260705321746440) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 666609717644263436) (lf 79791760605864921497911300)) (node (lf 11879653543) (lf 8412580074508629049372) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 9150539922645040398388) (lf 1695823) (lf 1695823)) (node (lf 130307900334283) (lf 1035953265466703962) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5435957257) (lf 1053934678895296523) (lf 7674566193072293806102) (lf 5435957257)) (node (lf 91882494649641645491191848) (lf 8855211866882985787432) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098997070630109380) (lf 9372026955618059157562) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192107217) (lf 1130514566540247052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972959241) (lf 1116998269764829248) (lf 7969876238833885413418) (lf 5972959241)) (node (lf 1126002723126591642) (lf 1144006672785293352) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087579) (lf 1080976068271767624) (lf 6376087579) (lf 6376087579)) (node (lf 1720444884563640414) (lf 1130525563669954602) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 123705863938193) (lf 1080987065200279648) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035945575395639430) (lf 1116987273641672748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772442819) (lf 8634085144969901506636) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 6125012661583527231496) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 7305676339897124077576) (lf 1106053)) (node (lf 12148088995) (lf 1117021359777448042) (lf 12148088995) (lf 12148088995)) (node (lf 48933703852041) (lf 7084387492795500675124) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214755541699262988326) (lf 1026937269984641108) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 8781532961585907662860) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 954848888949997596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 9371954894725486215220) (lf 16040845519) (lf 16040845519)) (node (lf 8855504637150434525356) (lf 9372063005305799114848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 1144008872412823596) (lf 1071939182069088278) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 9371783751342576058408) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 8265096213702441074752) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 1130517865746268182) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 112159514902604) (lf 8191327243009885143088) (lf 18143888236565)) (node (lf 4765294659) (lf 7822230229749414133804) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 125351037190216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 1130517869235929162) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3391835) (lf 7674737322161552801800) (lf 1089541)) (node (lf 1026919682631073954) (lf 9150341751067296202780) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 129206509461699) (lf 9150449850652492824628) (lf 129206509461699) (lf 129206509461699)) (node (lf 57731273498697) (lf 9150621005030519259220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253963) (lf 1026906486276390940) (lf 7969687075554907602964) (lf 253963)) (node (lf 130304007577741) (lf 1116978477548650524) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353743) (lf 8486367067296275890234) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 9372063014101892137072) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136348821) (lf 1053941277911760948) (lf 882793494874718240) (lf 117110136348821)) (node (lf 169328347856916) (lf 1008898681950765096) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882133) (lf 1035933474257322048) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 137999044902938) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 117656804606038) (lf 7969930297422576746566) (lf 2214846491)) (node (lf 55530505183301) (lf 9150449846254446313516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144037465621381278) (lf 1080990361923141704) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326235) (lf 5534653800828964536328) (lf 3326235) (lf 3326235)))) (node (node (node (lf 188423) (lf 3457383) (lf 5534689831825006821388) (lf 188423)) (node (lf 8486285992611741450374) (lf 8633886960198017777692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 8412634130898297126964) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 9150621006130030886998) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1695879) (lf 864783496492089384) (lf 7674755343157132083220) (lf 1695879)) (node (lf 16040452267) (lf 9150666010240467468316) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1035930175722438714) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762365821102) (lf 134699302060040) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5972877333) (lf 105562176553024) (lf 7453376409769309945894) (lf 5972877333)) (node (lf 991285) (lf 8412670153098246389800) (lf 991285) (lf 991285)) (node (lf 8120901705) (lf 9150639008433912496192) (lf 8120901705) (lf 8120901705)) (node (lf 8121032793) (lf 1130514568285077542) (lf 8121032793) (lf 8121032793))) (node (node (lf 1318945) (lf 128652189450330) (lf 1071978764487688286) (lf 1318945)) (node (lf 56630687899719) (lf 9150539918246993887276) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709555343520) (lf 963882476483821644) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391789) (lf 8191020976244990836744) (lf 3391789) (lf 3391789)))) (node (node (node (lf 756683911430455428) (lf 3441009) (lf 7674521151578461880332) (lf 756683911430455428)) (node (lf 96768366002312) (lf 954848888547246108) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449747535) (lf 8634040095779488186420) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 1144039658134208602) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940489) (lf 1080956278874701864) (lf 7453232285785140805654) (lf 9731940489)) (node (lf 91882494649641645356941328) (lf 810740296735686696) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1098997070629994644) (lf 963875879145504832) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132507124990160) (lf 1130534357749841932) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 32437673631771) (lf 116557292929096) (lf 891806191687614506) (lf 32437673631771)) (node (lf 17114341563) (lf 9150593959243499175976) (lf 17114341563) (lf 17114341563)) (node (lf 794715) (lf 116554273030216) (lf 794715) (lf 794715)) (node (lf 140204310388959) (lf 1103492971191943216) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1008894837821505680) (lf 1035953267681312868) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 9150593961442522431532) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727339076) (lf 8486529206778466173004) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522875) (lf 7453178234893030866952) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 765686710423339016) (lf 1597573)) (node (lf 15369412771) (lf 1144050653854679160) (lf 15369412771) (lf 15369412771)) (node (lf 99135754527527676485877768) (lf 9150422829054728552500) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805726941383) (lf 1117009263874228308) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 3539327) (lf 8191264172823892541452) (lf 112711552868493)) (node (lf 1417261) (lf 8634031075386093895708) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 9150611980239078457396) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 9150639028225121796196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 98965106786356) (lf 7453232287984164061210) (lf 12013756563)) (node (lf 1466419) (lf 864783493472190504) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 8855392024062220468288) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 18143888187405) (lf 1117004867103031372) (lf 7674737355146901635140) (lf 18143888187405)) (node (lf 13624713411) (lf 9150395803058917769260) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 136347495645256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326221) (lf 1130534361910591562) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8781541966586139164680) (lf 4630618117)) (node (lf 1026919682631073924) (lf 774704903854850076) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1053955576194228362) (lf 98962086887476) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129454243881) (lf 9371999948313946046548) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647215) (lf 1053928084040663068) (lf 7969714097152671875092) (lf 647215)) (node (lf 3288719403) (lf 8634085118581622439964) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 954865381221662778) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058031) (lf 1130488177992351752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519248530) (lf 1116991672963498036) (lf 7969903254934091546656) (lf 954862087519248530)) (node (lf 1466519) (lf 1080956277062434856) (lf 1466519) (lf 1466519)) (node (lf 66526426882121) (lf 1144019866924826688) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798679) (lf 1130500274231050272) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596059) (lf 1053959969877868630) (lf 999907975907491910) (lf 6375596059)) (node (lf 125907840311491) (lf 94564040376364) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338129) (lf 1117021358502264904) (lf 6510338129) (lf 6510338129)) (node (lf 3326241) (lf 7674476113383164837896) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3359083) (lf 6272559594774731063308) (lf 1237127)) (node (lf 57727649128487) (lf 8633913981795782049820) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 9371864822732938641460) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205353373736) (lf 9372026971011221946454) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842271574581133446) (lf 954855489308098600) (lf 8191327227616722354196) (lf 7600842271574581133446)) (node (lf 1450033) (lf 774711499716657192) (lf 1450033) (lf 1450033)) (node (lf 963886882651390098) (lf 9150611983537613340730) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129856913489) (lf 1130484879725854732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188425) (lf 105562176700480) (lf 8781559997477323096102) (lf 188425)) (node (lf 991273) (lf 8265105207707556298792) (lf 991273) (lf 991273)) (node (lf 136904298930389) (lf 9372062987713613070400) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712106200) (lf 137999850209318) (lf 16712106200) (lf 16712106200))) (node (node (lf 6509830173) (lf 136348502523994) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848774) (lf 8486466138791496826924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181492323) (lf 1026932871938129996) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 6272568599774962565128) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3391859) (lf 7969687071156861091852) (lf 1138699)) (node (lf 58827831894059) (lf 1035913683047874588) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1008905279020679220) (lf 6375989319) (lf 6375989319)) (node (lf 9224435015574619766954) (lf 1144040757645852762) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10805715081) (lf 864785695783780396) (lf 7305793441184017317910) (lf 10805715081)) (node (lf 132504104607919) (lf 8412526037910170271784) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 1035933474257174592) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506990543024) (lf 1130496974890811412) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 85231410240267290920763402) (lf 9328869448) (lf 909820590197129258) (lf 85231410240267290920763402)) (node (lf 1532079) (lf 8634112146776456478760) (lf 1532079) (lf 1532079)) (node (lf 794709) (lf 1053958868151468104) (lf 794709) (lf 794709)) (node (lf 3187075) (lf 1130525564072607792) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 1117018060974129252) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 9150611975841031946284) (lf 57729796874311) (lf 57729796874311)) (node (lf 195720049893444) (lf 9150666036628746534988) (lf 195720049893444) (lf 195720049893444)) (node (lf 3522881) (lf 7453205256490795139080) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286727) (lf 3293511) (lf 6272640657369000624136) (lf 286727)) (node (lf 1859747) (lf 1117019160485757030) (lf 1859747) (lf 1859747)) (node (lf 48933703852101) (lf 9371981911925203976236) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 8412679184486756958292) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3449251) (lf 7453232280287582666764) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 8265060165114212745244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1116991671688183860) (lf 14966989007) (lf 14966989007)) (node (lf 15906726061) (lf 1144046255204073562) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027202705) (lf 1035922479140667403) (lf 7969885235038023893014) (lf 14027202705)) (node (lf 132503030833297) (lf 9371756729744811786280) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 7822338327135587500096) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 1130534358286712852) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 126453166161992) (lf 7453376415266868084784) (lf 102814874558611)) (node (lf 1144019870952046750) (lf 9150638995239772962856) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 630813) (lf 1008923970718318664) (lf 630813) (lf 630813)) (node (lf 3350935) (lf 1130534361507938372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3490133) (lf 792708308187611144) (lf 1204363)) (node (lf 15369412777) (lf 756690504137375772) (lf 15369412777) (lf 15369412777)) (node (lf 99739700883462732043010058) (lf 7896071253637961613364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 9150593983432754987092) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046280383705464964) (lf 864776899690758172) (lf 7453160227091591118868) (lf 7527046280383705464964)) (node (lf 164929965760524) (lf 8855401011470265925660) (lf 164929965760524) (lf 164929965760524)) (node (lf 101553901350691461298487368) (lf 9371981916323250487348) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332567834670) (lf 9150639029324633423974) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5704491029) (lf 963869285364187188) (lf 7969786158045244817434) (lf 5704491029)) (node (lf 12148170899) (lf 8855301938875533361192) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8486466149786613104704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 1130511268944838682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223348365) (lf 1026937272601968724) (lf 7969930296323065118788) (lf 88521223348365)) (node (lf 15235342531) (lf 9371783753541599313964) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 1144037459110920264) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 134704670769240) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 8781559980984648679432) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 7527082315773431414812) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436448843) (lf 1080962874132201524) (lf 5436448843) (lf 5436448843)) (node (lf 62129454227529) (lf 1080981565830021206) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433745) (lf 1144000076588236828) (lf 765693307493105684) (lf 1433745)) (node (lf 7449468967) (lf 9371972895929856196636) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670224) (lf 8486421110491804434490) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 131407411994799) (lf 1130511267736879112) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546515) (lf 1035930175722176523) (lf 972865487422292000) (lf 10671546515)) (node (lf 16577257623) (lf 8412634124301227360296) (lf 16577257623) (lf 16577257623)) (node (lf 6510288981) (lf 8486529200181396406336) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 1130525562998865952) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966595743) (lf 1144031962157006934) (lf 8191327260602071187536) (lf 14966595743)) (node (lf 1026937276964839618) (lf 1116987273641525292) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025179297) (lf 954875277229064268) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 5903624711100845686792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899086345) (lf 3162479) (lf 7674512144379207122956) (lf 4899086345)) (node (lf 7046832169) (lf 7896071240443822080028) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697804) (lf 8486457135990288580660) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1630363545428901930) (lf 1080987063388209242) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 1035920280117379083) (lf 7231844335302459260950) (lf 5435957261)) (node (lf 62126769446953) (lf 8412490009113151242280) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530389) (lf 8855491099955487916090) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662138928) (lf 1130496974353940492) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 172041) (lf 1053947874981527616) (lf 1071947978162110502) (lf 172041)) (node (lf 12550824107) (lf 1053934678895706152) (lf 12550824107) (lf 12550824107)) (node (lf 136354476007638) (lf 1026932871938015304) (lf 136354476007638) (lf 136354476007638)) (node (lf 2007277) (lf 1130514568553513002) (lf 2007277) (lf 2007277))) (node (node (lf 123705863954589) (lf 1035951068658057312) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023109831) (lf 1035922479141044268) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 1144026463994593356) (lf 15772475619) (lf 15772475619)) (node (lf 3326257) (lf 7969669054559328321544) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 747672311913824264) (lf 286739)) (node (lf 12013887651) (lf 1080992560946429959) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 9150666019036560490540) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 9150548947436481200212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3416479) (lf 7674638245168773726220) (lf 1155085)) (node (lf 129204361715875) (lf 8855355975473992138780) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 8634085131775761973300) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 9150621011627589025888) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1116987274648551468) (lf 936831192845123606) (lf 10134659219)) (node (lf 132504104607889) (lf 8633913988392851816488) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 9150503900445091135552) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 1130500273559961622) (lf 2007267) (lf 2007267))) (node (node (lf 837755303000948874) (lf 136348770959432) (lf 909823888732012592) (lf 837755303000948874)) (node (lf 12953460897) (lf 9372062974519473537064) (lf 12953460897) (lf 12953460897)) (node (lf 69825498701915) (lf 1117010363385823304) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 1130525565549002822) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3473751) (lf 7969876220142187741192) (lf 1597587)) (node (lf 15369347205) (lf 8264898035527627112476) (lf 15369347205) (lf 15369347205)) (node (lf 113813212455107) (lf 8486367063997741006900) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 9371972926716181774420) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 85771235835932) (lf 6272586620770541846548) (lf 253969)) (node (lf 15906218155) (lf 1035913683048022044) (lf 15906218155) (lf 15906218155)) (node (lf 101553901350691461298454544) (lf 9150666023434607001652) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110621361574202983892762670) (lf 9372063008604333998182) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283283) (lf 1008905281906409524) (lf 7453250305681208459296) (lf 117110136283283)) (node (lf 12550824099) (lf 954855485617012776) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 9371909865326282195008) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 1130517866014703642) (lf 2007221) (lf 2007221))) (node (node (lf 86321998758028) (lf 1117009264881107028) (lf 1071964470836527172) (lf 86321998758028)) (node (lf 1613893) (lf 864785692495446060) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 1117018059967332424) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326231) (lf 1130534363252768862) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 8191327221019652587528) (lf 13221666949)) (node (lf 15503532199) (lf 8264952078723155656732) (lf 15503532199) (lf 15503532199)) (node (lf 5167996941) (lf 7896125296833490157620) (lf 5167996941) (lf 5167996941)) (node (lf 57731139051561) (lf 8855464093750886432854) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695883) (lf 774711504212951080) (lf 7453367392674450538516) (lf 1695883)) (node (lf 16040468655) (lf 8855491083462813499420) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 9150539925943575281722) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 1130517864806744072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214780949) (lf 1080966174479351866) (lf 8781415882289246978086) (lf 2214780949)) (node (lf 8120705077) (lf 9150503887250951602216) (lf 8120705077) (lf 8120705077)) (node (lf 66526963769417) (lf 8855473088855513284672) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023655) (lf 1130500274633703462) (lf 2023655) (lf 2023655))) (node (node (lf 1302679) (lf 126450683035659) (lf 999917871512141912) (lf 1302679)) (node (lf 8412670172895966150788) (lf 8412670155297269645356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958062240) (lf 8855392030659290234956) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 7453151213295266594824) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 8781316788803793485836) (lf 92918464454789)) (node (lf 11342766217) (lf 9150449837458353291292) (lf 11342766217) (lf 11342766217)) (node (lf 5436465227) (lf 9371900851529957670964) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 1053967664244621402) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 1053934681110429736) (lf 7969714098252183502870) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 9150359772062875484200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098997070630109332) (lf 9372062984415078187066) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107185) (lf 1130517865075179532) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 729121) (lf 1116998270033264704) (lf 882798992432857130) (lf 729121)) (node (lf 1581243) (lf 8412724196293774934056) (lf 1581243) (lf 1581243)) (node (lf 6107521051) (lf 1117004865827602504) (lf 6107521051) (lf 6107521051)) (node (lf 210015244697710) (lf 138000118644778) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 123708011454621) (lf 1117015861950873696) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035945575865442438) (lf 1144008871808548908) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772442787) (lf 8855446073854818779212) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 6272586614173472079880) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 7453250292487068925960) (lf 1138821)) (node (lf 15369314467) (lf 1144042957541720170) (lf 15369314467) (lf 15369314467)) (node (lf 57729796874249) (lf 837768492777685044) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526599) (lf 1035944469373599828) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 7453376395475658784780) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 8265096193911231774748) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8781650092566125297862) (lf 8486529193584326639668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 8855473108646722584676) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1144008872681259052) (lf 6272613645666841002010) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 864783492264230952) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631495) (lf 8412670166292385923136) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 1130522263792844822) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 1008918476045942860) (lf 972874283515314224) (lf 18143888236557)) (node (lf 5033730115) (lf 7896017206044386557996) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451407) (lf 126450683035720) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 1130522267282505802) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3473755) (lf 7969885227341442498568) (lf 872488965)) (node (lf 1026915284316078212) (lf 7084324429206577840156) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1053955576194228418) (lf 9371810779537410097204) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731273498665) (lf 9371981933915436531796) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253959) (lf 1035913685262712860) (lf 693635713455046676) (lf 253959)) (node (lf 15906218125) (lf 1144000075715526684) (lf 15906218125) (lf 15906218125)) (node (lf 132506252353741) (lf 9150449853951027707962) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 1130480481410842632) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 1053941278180196404) (lf 7453376406470775062560) (lf 117110136283269)) (node (lf 12148170901) (lf 1026913080728682536) (lf 12148170901) (lf 12148170901)) (node (lf 5973401685) (lf 1053947873035239488) (lf 5973401685) (lf 5973401685)) (node (lf 8121147479) (lf 1130534358689366042) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 1008923973335646294) (lf 936857581124190278) (lf 2214846487)) (node (lf 55531042054213) (lf 9371810775139363586092) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918370892693662) (lf 1117019159478976584) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178785) (lf 5682227753418909384712) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3228009) (lf 5682263784414951669772) (lf 319495)) (node (lf 1384489) (lf 8855247889082935050268) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 8633995059783214399540) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500509225) (lf 9371981935014948159574) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433759) (lf 92368037019688) (lf 7969903248337021779988) (lf 1433759)) (node (lf 1433767) (lf 9372062967922403770396) (lf 1433767) (lf 1433767)) (node (lf 14295916691) (lf 1116994970223067194) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762097385646) (lf 137997836943368) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214780937) (lf 918839886428602432) (lf 7674755353052736733222) (lf 2214780937)) (node (lf 532521) (lf 8634031081983163662376) (lf 532521) (lf 532521)) (node (lf 123709622509781) (lf 9371999937318829768768) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988264484952) (lf 1130517866820010022) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 53328528793629) (lf 131950455947354) (lf 53328528793629) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 9371900847131911159852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 8855401037858544992332) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 666607518621007880) (lf 3440941) (lf 3440941)))) (node (node (node (lf 92368171745412) (lf 3457393) (lf 675616916899020812) (lf 92368171745412)) (node (lf 1400875) (lf 963856087936204828) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8855401024664405458996) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234498250) (lf 1053968763756265562) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10805715085) (lf 1116985075625295912) (lf 7453250300183650320406) (lf 10805715085)) (node (lf 106114751783085) (lf 7822230227550390878248) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 105559156654144) (lf 1761367) (lf 1761367)) (node (lf 132507124990128) (lf 1130485979774369812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50029859676187) (lf 117656804573256) (lf 8781541985277836836906) (lf 50029859676187)) (node (lf 1581231) (lf 8486529186987256873000) (lf 1581231) (lf 1581231)) (node (lf 745557) (lf 1008922871206674504) (lf 745557) (lf 745557)) (node (lf 17114783983) (lf 1130514568956166192) (lf 17114783983) (lf 17114783983))) (node (node (lf 1008911880453079196) (lf 1035953265466703883) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259987013) (lf 8486529189186280128556) (lf 57729259987013) (lf 57729259987013)) (node (lf 195720049893474) (lf 9150611993433217990732) (lf 195720049893474) (lf 195720049893474)) (node (lf 3350935) (lf 8191047997842755108872) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 8781415865796572561416) (lf 1138823)) (node (lf 12148121769) (lf 1144050654123114616) (lf 12148121769) (lf 12148121769)) (node (lf 99135754527527676485861384) (lf 9371783757939645825076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135805726941351) (lf 1144030862041104468) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 756690508633669660) (lf 936825695286984716) (lf 112710479093893)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 9371972909123995729972) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 9150666049822886068324) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161240211) (lf 98965375221812) (lf 6494019610548032061466) (lf 14161240211)) (node (lf 3959857203) (lf 8265006128515753967656) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 9150539929242110165056) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056371) (lf 1130491477735243802) (lf 2056371) (lf 2056371))) (node (node (lf 2214830093) (lf 963886877818667092) (lf 7969885260326791331908) (lf 2214830093)) (node (lf 14161584323) (lf 9371756731943835041836) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424395685918) (lf 139646433181768) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162383) (lf 1130525566220091472) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 7674755336560062316552) (lf 9463472261)) (node (lf 1368103) (lf 8486276978811053899804) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 1008905279020531764) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66527500755017) (lf 9150666041026793046100) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 1080949681536499740) (lf 7453232284685629177876) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8855446047466539712540) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 102260621770810) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735759) (lf 1130491476527284232) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087049461892) (lf 1144013270727770164) (lf 8191264183819008819232) (lf 954862087049461892)) (node (lf 12013854871) (lf 1116985074618269736) (lf 12013854871) (lf 12013854871)) (node (lf 5973401673) (lf 8412724209487914467392) (lf 5973401673) (lf 5973401673)) (node (lf 17114800375) (lf 1130512368859136032) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375596055) (lf 1080981567373705302) (lf 8781650087062056714310) (lf 6375596055)) (node (lf 125908377182403) (lf 1026915279751938092) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 1144042956669141064) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 8190984947447971807240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3391851) (lf 6493920523659648335884) (lf 1368199)) (node (lf 2751782921) (lf 9150422815860589019164) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323533) (lf 7896161325630509187124) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 9372062999808240975958) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 92368305602600) (lf 972858890352525332) (lf 1187857)) (node (lf 35737416605737) (lf 7822194198753371848744) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 8634112156672061128762) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 1130485979237498892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972877321) (lf 105562445135936) (lf 936839988938145830) (lf 5972877321)) (node (lf 1531963) (lf 9150548923247225389096) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 954875276826345544) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2089211) (lf 1130534359494672422) (lf 2089211) (lf 2089211))) (node (node (lf 6509830161) (lf 136348770959450) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023779) (lf 1035940071327088716) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 7231799291609604079624) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106507) (lf 3252619) (lf 6272613637970259607564) (lf 106507)) (node (lf 58827831861283) (lf 1053928081825792028) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1026919677798596660) (lf 7449731143) (lf 7449731143)) (node (lf 9224444022773874507946) (lf 1080992560946430042) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 11879456905) (lf 94567328710700) (lf 7453367393773962166294) (lf 11879456905)) (node (lf 106114751766697) (lf 8486313014205142695976) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 1053947873035092032) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 1130500273425743892) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 123154631229512) (lf 936842187961401386) (lf 85232590831888008332066826)) (node (lf 1532063) (lf 8855473075661373751336) (lf 1532063) (lf 1532063)) (node (lf 794701) (lf 1080980466318344264) (lf 794701) (lf 794701)) (node (lf 3219847) (lf 138000521297968) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 9371972904725949218860) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676963) (lf 9372026965513663807564) (lf 15906676963) (lf 15906676963)) (node (lf 3547567) (lf 7674566185375712411656) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p42124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bba05bc8c9119a2b8c3af8af1016a0e241c781ef1f022b943dd858f1f4647e47d740b58ec61d7c05b80b903664a947a580b51e6e06ec78e823d02aa4a9c1c387dd06820e3c3be8f5f1f021efc12092a3253a07f47b888cf24a108f69528f4b016a3cdc0dd8f1d00ba2ee412b823d06823d7c12f8ed9009a49da11ec2570e3e1c3419c8235846a006c11e40b5a54a3d2c0d980b5015e2ee43b18089031a06440d08193034600640168f071dea00ec04987970efe1f7c9538257046d4a9e9528f4b036602e405787630ebe05541c38389071e0bac7c052a583661d8c0da81b71e6e3c7494fc08925354a763b181b30ebe095c0aa8387071202e405a80af0ec20b7417583910fba1f7c3be877f0f7e20043cb929f019e0a5c94e8f711f5e121c2468fa31f3a4a8c7af83411e3a06ec79b818d0342068c7838ef5089200ec04b52a3817202dc950c1ff04814a7e0d980bb017202dc3af929f1e6e06ec0de8f1d1f5e0d042dc91f91ebe13dc287851d1f4609047d58f9300260fec1eb529f83661d7c044929f253a16d47d74155836602e405b80b5015e1d8c3af80cd01b60b5c16682d3253a3d7c7c08f711f5e07fc2dc85b504821efc3e0877d0efe1f743e682eb05024a8479b8191022e044478e8f07036e3d2c0aa85c71f554a86389870d037605ec78e850f0eb60d6c5f6529f8ec606340c881ef022e3d2c0db8f1ca53b1d8c0df81bd1e3a3cdc94dc11703214a661759297817e1f8e3ee888b0f3d1eee3b080f305d61f743be879f017e11bc238928e8f071d8c3af80ef05d61f743f1877d0f061e7c3dd80bf25223ebc2da85bb03c6064c94a818d1e6d3e1e79b8f4b252a4a4404087630ec215c45f48ba104fa28f40bf81ad03561ec43d98047014e1dfc3c184430f42205421380bf072e03c47c3845d1f454a560c98195032e3c1c77a9293808e028a948c76108fa11e4947cf93247a3e7203bc05b00ed4a2e02d928a97732ee4389870d0eb14a3602f82d715cd21de44c86e70f131e2443b528b808601da944c0c701fe4a1e1c88386a507010c03a528181ea01ca923c7330ede2f0e8f0875697731d943b0871b0e1a18149419281248e2f1437a91f3177a2f0c7ce842317720f042bb8bbaa48f3ec438d87130c722f049238626a5033ec43b2863f0ca2195c94386f518064a04576528780a21d949438ed923f6481494086f718054a1e7d8871b0e2610147c991fd0c4e0d040ae8f1ca5071c6c38687650c0a01447d88bc7250e4a0c57791fb04d63b62941d28125054a1e5e38fb10eca3e8c37a8417181e3b643719285a40a3e02941cc051f621d9431d8c0f0dea1bdc8fe82731f26101476c52818e361c4c1278626a4ff007493ec031046549ee02291faa4f303d403a527781fa01c293ac76324e702240c84bff892216e25f8c1791e6d2efe38e871307d60fb4248852695cf080412a4891873647f41f584910b991e2e5f88bfd0ebe2ffc399876f11221e2c4408ae71f5615545df4bb18e3e1c4c1a44ae78ebe2ffc399871b0e2614bc3ab8bb10c4e093c5738657177d2fc65f88be517f615749394bfb8e261c343ad4bf98ab61d6a5fbc7630ec21d7c16d86d901b20e1a5d8c75f17fe2fdc39c876117f21a8c3b788910f1622043ab86410c722b9c5fd9271176149ce2bb8bcea4e31d943b0875f06ee0c2c37b86fd09121b62106c72d0ab21d6a105c20b041a1c9a937c72d0ed12ec61ad8bb0a4db026c235526b8e6a18fc3ab52698e661dc23f5c88f0fd549963979264a4cf1cf41ea8500a4cb0c8419c5263865600ca930d2290065497e024823697e32fc42ba8be4a4bb1ca43ad525b8e521d043ac4833912620ca92cc1ef0ba920a6449882885fb0c3c17e80dca4af00b401785f0a4ab026c0f681aca4a71c6c3878768a4a30b4c14952478c72491c1278bc0a49f0b4414a524d8d1e0f04231524b8eda1b94264c891112621c225fc4bf01921322924c72b09d9491e328865315b9491600c802f0791490e1b6808b04060b4c14a52418a3a145c090523f866e044c09c452b874614aa91ec08d09160e8c220523ba47641241fe9036a47748b48258401206948e609c802d047148de17792358f7e48ce44587dc86db1d8c1b652318ebe1da2917c0c901b207d2916c41307f640ea402c80510d61eb2915c0cf01aa00ca914c205040e1c9a913c06109160fa2912c08d0ec23b4c911c48d0881488602d810500e5487e07e81c303e5487637a86fd059e486e24a80dca433045426e52178e2a1c84293521581fa070c0fa521381fa484602d8072a41f1d7c8fc91fe83f7043c09d41f783f603140fb475d8e521d72906c7130ebe1d64609520b8e521cfc3ad52098b92121c26352078ebe1d843b18ce8a40b016c07f827300e9480e400888b1035480616786d68a57023424584388a4b14ac38b8524a3ff3b342b88ed2a3e702341ce91f2a3fb12142d9c06107360faa2d7c5b301b216ba8fdc05b020201d28fcc1c70b9247de24385b4a3eb016c0808072a3e7114c2418438a3e312141f451ef8462087401951ed85aa0a5a8f5c209052547a64418845911e21128f3c6930ed147963928717049e0d228f1c115023e06aa8f0c88123bf224c44851dd89aa135c01951db85c61baa692cd250a7214f467c4d2599ea153c69251d985c60a828ebc4a1094a37c220dc3d50835) (q (ReplayFast.packedGroup 6 0x1ec25f5c7650ec61d8415c8bb981160b4c5d047bb816a1d943b187610ebe030406280c7070e0c0c3dd82b91743080c14d47bb816a1d8c062875f018e0e1c18180f7072102d61768f71016a1eec4818f81053e3bd407b82ed1ee21eec4818f81016a0a7c77a808700921e0c05181a71e0e01240b380731db124564458800920707143b1875f059a24061c783868f773d2c48081cf0f7524061768f7112020d047af82c303fe015c7a592a50f06020c0b2816f02d63c1c7d58ed90082043c0a6850f1f5e4a44482890300e202fc12b8913a5561e9a482c7630ebe4a22452c7630ec2021c04481ad117a09ec45249039e961e0c07180e9256524067a587bb82b23c723d6c7630f1702240c647838e3e1c4c02e805f069110960e5927482ab1eb443587c4816f222c3c640b5816a095c5dc871f0e1a02dc19c804d046e08047af825904be4a1476c40b784ae08d205ac0b505da3dc404187630ec21d7c389870d02aa24045f48ba104fe09f421280b7070e2ebc06380db05ae0b347af8f8104821f0c3c087a307163d2c3c18bd903f20d6c5fc8bec8f071d7c481890109ee16e47d79291256a02fa212c905120202d41768f710ec21c7438980c503a6073c0e581c51f5e3c7479b810d1f0e3e7491e8424816f0e241768f710ec605545d0876117d209f44818905120202d4041875f016e031c06d82cd1f021eec3c18fa31e9647e47d79291256a4a6205bc155120a02dc94d8f3705da3dc43b18ba10ec22fa413e827f1206240405a808325760d047d78f5f252209043e087c30efe1e043d888110f4602fc06f92b701ba0e3c7a580e301d203c494a8ef51db23e8c0bf803f090600440538f9d0886109a05bc155016e2ee43c5871f0e260d241278be712260e441858beb0c623ec2489cf1d06ee0e241768f710ec605545d0876117d209f44818905120202d4041875f0e3a1c4c1c78f810f763e8c8fc81051f5e037424284259f2614b427f8bd882ab05541bb891282ab0bb47b88155084a1d8c3af87130e1a0e1c5db80c701b60b347c0920d07163d2c48a8be103f20d6c5fc8c12922b1d7c48b929b1e6e24543b084f70b723ebc2b88f9d088200bc0a6520d8ec60bb47b88155084a1d7c5d3c38705ae2ec243dc89310f510963b0875f0e3a1c4c0e981cf03963ebc78e8f370ae23e7491e84251f25244e1768f710ec61d7c0aa8ba70ec2303413e827f122e244c48a80b7016a2ee43c580830e3e1c4c9568309071e3d2c1bc80dd08da48347af834904824a6c3e18f370f021e8c05f80f11f464aec24192b91f5d48363af870d049e301c7d8863324194ab61c482ed1ee21d8c3af8ba70ec2303413e8913016a020c7c092ad03a607147d78f4b252203bc94c52ad87120bb47b887630ebe2e9c3b08c0d04fa244c04180b51f021eec7d18917122a1c74389839123f204147d780dd2522121494c8f93256e3c74212c52d09fe2f82176c7630ec208f6045823c82ab0bb41c492ad02aa02d43af8083084a3ebc95d80c7019a036c15d82d7059a3d7c7c08057255d4aee041838900ba02dc1a08f5f00ae07fc16182410f7e1f0c3be87810fba1e8c95d8f81256e0baa95dc0b506120e3c7a592bb01ba11b424380bf01e23e8a95dcf4b010e022477a81ad1e6e065c450442581060bb41c492ad00ba055405a9291084a0d047af805703fe0b0c12087c30f021e8c05f80df256e0e3c7a580e301e23bd47d180872536037479b8483257315c47ce52b781be01747c092b581ca03ac959cef51db24ac601f8072884b4a443b080cd01b60aec16b82cd25363d7c7c08f3700ae4a642b887bb01ca10947ce445588aa10f2176d2ad02aa02d45dc878b0ec61d843af83870682033406d82bb059a0b4c7af929b1f023dc402b81ff04823cdc04187bf0f821f0c3be877f0f021f743e687a30506176c1768faf252215c405f8f9d01e60394212c43d1f46115477a42ed9ebe015c3af871b0e26162c2dc851d1f2618bc176838b084a3d2c05f91f901e63e8a176c05717661eec17687390c1a492a957c7830f763d2c8fc8fa2a55b3c7405b871f0e264ab41a45223811a488a956c26f02ba3b62955c24125531e143e34a3b83de17420aac7610e3a1c4c06280cb01b2074c0e781cb038a3ebc79b8f4b0b2a163c2b892951f3a48f421e852d14762f6c0d684550ba102de3b0875f0e3a1c4c5788ae302aa02dc0e981cb1f5e3cdc2ca857115c23e7491e852c816f05543b1875f0e3e1c4c05b838711970b5c1a44425a52210943b9866310bf2254174c88f10bd02de46581551e3a1d84575876315b2233c1748f7104fa02dc94ec1591e952fc600c802d046d232e467876315b22b8c510818d17e105563b08aeb0ec62b6446782e91ee209f413f88c91196233457180b5039e4a6c79b817902aa28847a581ad0356011c94e8391039e0b3407c80dd014e0c541a0846d09663d7c7d1824101e24a9e3e380bf0f0a1e9a94ec8cf039e4a6c79b81551e961d8c3af8adb070e0b341c58f80a5371d8c94d4155839e233c1748f71068205547af42e98ec61d8411ec2d3052d0556571876315b205e451088c9119a233c3b08aeb0ebe2bc405a81ff04fa09043e187810f4602dc56d838701b60b347c081551f5e4a442c78571017e2b947ce82e901e610f457684b71f4505563af87130e1a16d42e3875b06b6) (ReplayFast.packedGroup 6 0xf72003c0b50ec61d7c16b8f1b17d601c451b800703660e1c1a0824f072200ec78792bb0f5a06840a98efe80770e441c481b3015e0b14041825700be1d7c76f829f122e0bac3ee87df0efa1dfc3e587971dfa47e408292cd01ba1eb40d084830326024c001803b050619847814efd8eca1be46018c118dc21b7c7d04c038ec21d7c6018c1118113b7e1c881b325b23b7a003c0b5146e01c412b8f1b17d60bb416b805f0ec61d7c77e81c5070e0d0412792c5000e3b7c137815d1d6d001e1c4875f053e001c23684750902245c06e810503e216d47cf49178ec21d7c48b890b0d462422608c6a318214b169628f0ea55f01049094efd97d60bb416b87630ebe0e441c3834103a6072c95781ad058a020c12b92d5053e039496b92e90902015405f879f0efa1f7417786df25c5001e041829f01ca001a6add23d1f1d28de0388f1b17d60bb41a08f0d02ba09bc76140719e362fac176805f146e356c1a08f0d02ba3b0c07e80709de7042408684251e4501c60a9807100823bf26adcf3b068205647864a379e362fac16b805f0ec61d7c96e8ef307220e1c1a080c5039606b496a829f1ab63c2c784838b146d4b5e7a38f3325ce28de0cb8a369ab7054c0ac8efb25ca356a96acee302b23b7a779d2dd016a3c6c5f582ed05ae017c3b287630ec21d7c0e2838706824b5476f8ef325ae1be477786e125063adc1328b11970a09ec58852d782ba3adc02191fa9de701541c482c501064b6496b8eef020a3bcc3b088cf15d6037433084831dd93bce1338ef2a5af03cc23a92d685e30bc405f52d983763b843d681a102a63b7296ac7650ec21d7c14f92d525e24b3e02f92cf250703f494152d5853e0e24041805f00aa4b540dd92f304ca4b6c08280fd25b211d476752db853e0e24041876125b6037400b808d121619840388ecca5b706ec02a846d25064b6c24292d8a5ab017c97592f304ca3af407e804325a94bce3b287610ebe4bc65758af10d361bdc57652ef81260bac3cb92ed911a1f7a96ed2af06824b72975c71f0e1a4baa96ed2dd1e1d4bae93a87ad03420064016833904654b960208070a5bb054c0ae8eff1d8a01ee02080fd00f54b0e04692bd89060372957cf3d06824b0a78dc2d7016a1d9494392bd039e07141c892af04de093c37b92c71e163c3c78d838b0dbe354a963c1591ab7057475f4d538ec21d7c6ad8d530d46353a957d2dd010e4abc100805f04aa4b9496352e99e163c64077838b0902001a973c38b1e8d4b961c887650ec21c6c38986f70c4a48f4972838b1e763d247a086df0cc22e12972c7610ebe2c94595869b164d4b8e78d81591e914b863d592df90fe1e8a96ec04900be095c9638075259e09940ac8ebea5a709941338ed6a58f3cf4961c1591e1d4af616b92870402012404392af00be02d43b1875f070e03741c4839106824ab495e829d25824b0c12b825525a64b749638f0ea5bb095c236805f0e361c4c312848500ea4b3c02a826525b14b6e02a846d0ec21c743898ec91d864b642418487241e3b342968ed30cc213fc72252d985824afc76792d7817e1b84178c7a705e21f963c287e4a5ab095c792826500ea3af2969c257257601d496781bb25a3099475e52cf84ca3aea961c46d0eca1d8c3b0875f258602bc05c92b925760bac3ee877d10ce4b348fc8491091a1be496781bb1e2a3c4c370866119ce05ec73f52cf9e5e3cb479486e10cc21aa43048f34a59b4b2479981bf1e114b260dd81bd1e314b0e9618f0f25924b1613792c4a59700141ec52c980be4b1e03a92c582ba3b12961d2c108da080402f871b0e26001c07980eb25863b0c7b4826f090a189412a52c381e61d84961923d090a12447ca92bf1e5e3e7c330826f0ae22d9a961c0eb0eca4b0c137824f1d7a3b2495f86f71dae120c90786df0c1239e2961c0eb00be1d8403a8ebd257e120c9078ecd0cc22d9a003c2c10ec20bac94c87dd000e015402c877d1e1a3c443e5923d0506198478952c18102020c79152bf81e603ac76752bd8402012404387650e3e1c7438d870d014e4a4c19c8121047648ac1de8604a5773c940dd8f0ea5733c8c0dd8f0ca527021c0d39292a56f204421452b589fe05123d9c86b0f654a1e3b1875f018a03dc9434b158ec61d7c13d8b150d462c32959c7610ebe2bac57886a315d14abe3b1876104120a6a952c38925114a7691a82eaa52b02fc906c7a31f0f1e043e192a09ebf148c0a64f1d857e244e02b87bb922602fa05ac0b5039e3c740e2929c816f02dc3df40b59f0e02d41588f81252a3b64029920d1e960ab47b882bd0f760a743b1875f255e0e1c16b8f5f04b64a843df877d25494abe7c3920d1e964ab479b80b505623e0494a8ed901d6014c1568f71057a020c04387bb053a0e241bb878304ca4a9406e877d08da1efc94c92a103763d7c1a08f1ca55b068c3d652a584ca03ac3ee82eb071207cc0d381671e0d4a567c3804900b61eec039520da41a034c16b8f5f252a4a9476c5295a41a0b5c7af8f87016a0ac47c0825b055a3dc40ff805701de0af414e9294a5570e2c17552a59f0e02d41568f7103fe015c1588f8101de0af402487bb053a01c412b929587164a26175923504814a1644587bea41b07547c380b505621d8c3af92869f57016c0384f87816a2fac4818f4b02ca05ac7838ed91deb01349024bf9911a))) (q (ReplayFast.packedGroup 6 0x3cc07580e51dde3adc8fc931300e6485400c85cb1ebd2f065f58efd0106001c97a87130e3618bc0e78edf016a00ec16082570ec61d7c5e080c701920e1c7b181f1053e16d47b54bc197d63bf400387130e3618bc0e78edf0076095c05a876517821be497b8bdd053e3bac7708eef0dc20ffc56593131d6d2f763b0875f1802301c34d8c029783020c97a81cf1dbe0b043af871d0e261c348fc8f6b053e2f9c6038bc11ec64c543ad8523180a2f742ca853d1f493dae0418ee51dc23bc498380ac9ec70b043b187610ebe2f9c5d18c01180e1a6c9794efd800e4bd4389871b0c5e073c76f80b500760b0412b875f1dfa4a047a68f231eca3b0c23f80eb25d23b9c01b931107fe100c1fc8f691ed63d8c8f98f67260604148fc931526163db42b889d0a6073b9c79192c10ec206b479d819726062b242118aaea62b073c2e5837703f14c0e0da8197017e02543cf888b0f294ba69748efd25023b0c7b2808726060ffc1fc8f691ec603ec22e804b014d4ba601d8efd000e4a0476180eb016a3d9423f8f4d25ea073c76f82c104ae2fac1118087260601241ff840307f23da47b58f6301f6117498583d1014a036c27584c10b9606aa940c7630ec2022c169829725d22faa77ec05d0ec61d8477e808b05a60a5c14d8beb00364a0277ec0070e261c6c31781cf1dbe02d401d87651e463bf40809313262a1bdc5655317810e00fc05153158dbe3dba672c7630ec21d7c672869b19bd2b2e3b18e7919c205e4565531380ba01cc01f8041035d3bf605a8f6508fe073c76f92c1000e4bd4389871b0c5e017401d82c104ae1d943b186f91ed203cc3708e7919c236d497983f3018e3bf47b15311806e4b2c03682430f1a004c3be880107b111562418454a61f11ec23f8f889e371e040bd93048f0b4c3c05687c725961e1476688071e354c3e3b187611e423d54330839919be39dc1ec817b261b20243c3c0bf0f0e1ea2965c7bf0f8e1df43c2878d100e4b2a981c00725d2021c97a87130e3618bc0e78edf016a00ec16082571e9a3d94761847f01d64c0c07d930b01b611547b3839907b22004403877d0f0a1e343e3806d0006090a985c1cf1dbe3c8c960805d01ba121c984c2471eda4c1e3e181bd0f024c163d180bea6071d9437c9301a57e0b043b192c11e463d947b48ec308fe1b8473c8ce102f64bfe05f879f0f461df43c0878d10064b2e965806ca5fb21fc40152f3839e3b7c3b1875f070e0e2417987dd0efa1e7c3df80bf048e4bca97dc7c7107a201a97bc08325ea1c4c38d862f05821d9437c92f125ee02b43df87c30efa1e043ee87a325f21b847c58f2f1f3e11fc0de80bea5f31d8c3b08ea519c209ec17752f781060b043b187611eae3c847ad84750dc206f47528ce1017e09ec3d387e505dd4bd602b80591ea14bc604182c10ec61d8497884750dc23a9473c8ce104f60bbc3ee877d0f3e1efc05f80ad25e705ec79052f18ebe3d5c7c580ad08fe1f1c3c2880707b20f741cc84f71f2a4b8e24685b8946f07f414d40ad83fe090a01dc007016a28dc01d80df258a017495880ac9e370e641ec40ad9e9e073c9748f6103fe3b7c79280df015a021c16382570ebe3b1407480ed1e7a3de48fc8f7d00923c6c3bf87c125b13c6e04392210f9a204478d84551eee19842b8828308560a7496ec443014d1156043876108a94b6e02d92b0a5af09ec67052c5800e2ec294dc39909fe0f7a01dca37010e02d491080071e9e0b1c02b8257007606cc0e58f2501024b6a01dca37010e001c7a780b525c64ba47b092f101a6036c01d92d725b900ee0ff9221058e015c12b87611dbe3c9401d82430c0e183c7b9923d258a3ddc05f86610f421dfc4088f7b1efa15c4216839307d53dee3af8f7a80773b7c7929221058e015c3af87c30f8e1e043c287a3100e02fc94d81bd1e7a3df48fc803b1ef14bc60038f4f016a28dc9748f6103fe021c9719221058e015c12b87630ec21c7c38d87130f064a1c1a4824101ba3b7c3e18f250f021e8c05f81bd1efa1244246862f1ee63ddc307866119be05ec73b52e9810e1d8c3b082d3055a0a5a971c7630ec202040418f251ec249d4169802d05354b7691082c700ae095c96dc0bf0f461e043e192d980ae1d8c3b08241254207f47b082d305354b5e043929b25764b569568f3ca53706d40db8f2525363c3a962c75f1dbe3c940de8f7d1ef714742dc4efd808a01ca51bc0071e9e2fac1768f6103fe3ba405a9221058e015c12b82410f861e043d18a3700fe06cc0e280bf01c63cf251bca371ef23d3c5f582ed1ec207fc163825700ae09043e187810f461f043bf88111dd201fc910871f0e263bf405f80e31e7a3dec1a452218ec211ec23f921f9eee48f47b94f7b9dbe3c9402e8beb05da3d84774807f0ebe47e40828f7d090202fc0708ec51e363dec1bb80dd002e48827bdcedf243e4abc0d74f1b8902120c2428f771ee619841cc857108593bf63af8bb11dbe3c940de81b51efa47e479e4a379e9e2fac1768f6103fe0b1c12b805704821f0c3c087a31dd201fc0738475017e06cc5d88edf1e4a06f40da8f7d146e3cf276fc089253528de02b807f08ea0b1c3e187810f46039c05f81b30f8e1e1440387c10efe204401d848d09223ddc7b98661089201c61cc8428807711d402b875f0b6a16e42e384f70a3a3dec7b983fb0c1e) (q (ReplayFast.packedGroup 6 0x2b949758f3295cb05e451081ef0aea2b9256dc2db00e60b74389875f0ec21c7406c81cf03a6071436c8391176218842968adb25ce2ebc5788ae30b2a2b8297bc10d1df92ebe133838b1e912b6e3af8bb715b62ebc5d6859525bb099c7d64073a5ba0b7401d82db0f061c7c389875f0ec60d240e78387072209d407e804300e54bd638d87130ebe1d84976c62b0db14ba624480dca5c30af415f8f4ca5bf12542da52dd85ba00ec16d875f0ec24b5c95ac24f24e21b42779c0551eda3d9477981bf25694b5e1278bf6a58b010403b4f0388fa11e478152bf81ea4c5a95bc11108490bc63af87610da21b6436d846d05e14ac67a081b71e251ec63d88f09036a3c2a0d9c1b31e7606d40db8f231dbe3c32940c88b0f9548563b08f67247a3d92907c05705824a527bdc08b05a61d8c3b0829b03fa3c727b5c1ff0c1e09227b1c87f0f851e3e43f878e9ebf1d84766923d1d913c6e3b0847b08fe3c0e7aa923d1ea13bf602a80bf25c205123f8c8930fe13bb608285cb03f13b961ce846a8f6306dc0dd8f1e83af1f3497682ee80774b14940803a82fb3d543078f88807705f400387b10076075c7aa4ead911a1e5a172d29705dd075e00380b50ec248f47a886091eb900ee05a800702fa1ec40eb803b04ae0b9405a860f0c163e42754c7611e423cb4307923d1e511ec60e78edf02fa001c05a87b11e42182c79a47b1816a075c330817d0ade1d943b0875f0f613a968ef884298233e2c13f8f9e97e7483c75f477f8f9a1dfc3e092a090f71c2443d88428f633a0c34e86f71cfd1e0614187cd0efe1f0412041d7839e3b7c960817d016a00ec1608257000e1d847a68f2300ae183c7b2923d04fe2fcc7b38f6d08f606f42b880bf0f421e8c3bf87810f6220443e181d704820a743b0860f1eca48f47b3847b0eca1d7c007801302fe10b421381930d321a8c0488e8713c63b9c37c80fb0efb012405141d780ae11ec16080bf0f421dfc408879f0efa1f7478e82ef00261a64216417d839e3b7c05a803b0582095c003876103ae48f413f817d25023d347b68f231ece1204603c08517e6015c0e7827f2611300e0de869f8d3e02fa5f9c05d01be03ac0728ec325623b9a34fc7a30f021f0c123417d839e075c13f8edf016a00ec1608257000e05f4172866117463c8434f8f5a9747020c02b81ff015a0a0c507c7c113a722343e6469f816a001c12b803b03ae0b9433087610e361c4c2b886271ced0b9604181cf04fe1d8491e8edf00ba3cb47aa8f99037a07fc2408f1d01be03ac0728ecd25623bb20bec08304fe1d8491e8edf0582095c14e829f02fa1b6c37082e305ca1a7c7968f551f3206f402b80ad09024a9a357d2df0f851a7e12b876108f6198450786af00ae1a7c4e946af84ae11ec3308a0f01061d847b580870d5e1e043e180ad1eae3c8407d84850ae201242638d3701462b2e0f783908d5f021c3b087a310d202fc35781bd0b2606e42cc8f2f1cca3c7c69b804901f607bc0514a0f81063bc47ad8f9f010e012402b80fb014e02b4221845d0f823e143bf8397256d05f613f8edf0582095c0be847b0cc21aa443487810f86283c7ad8a3f80ae02b2507c2570eca1bdc3b08a0f1cfe02b434fc5711e4105f614f829d010609fc3b0923d1dbe0b047768f2d1eaa3e6402b80ad009212040de87c10f861dfc3c087b10f4621a405f86a901e609ec0be8f9484ff12447bd417d810e1d8491e8edf1e5a0b0407d848501463dec0c98f99090206f405f817d01de042c7a092931e05075e0e78edf016a00ec00387650e361c4c3178efd03ae09fc34f86f7147d1a7e14e808325ea0b0412b87610ebe1b8467282e305ca09ec6a68ea91cee2b2c34f80fb08aa2e8c05f817b0b323ccc5e0d1f907212e8e043808325ea1e843d1877f0f0220443e180ad1ea23d541cc842900924b72565c08325ea3d5c7c58f2f015a11fc78d87c2947f1d8c3b092d71d4909fe0eb8efd0106001c97a87130e3618bc0e78edf016a00ec16082570eca09fc79081ff015a1efc3e0877d0efe1f743e682830cc23cb422a86f91e5e03cc37092f884ff1d9477e827f03ae020c00392f50e261c6c31780b50076095c5d186f9147e2f046088aca97bb1a6c73e4acb810e073c76f82c10ec61d843af8acb1d4a39e46708ead01324c4c05086a5257e10f406d92f29783020c3b18f95261e3d5407986e103fe3c7473c817b19c12e8e77e81d7000e4bd4389871b0c5e073c76f80b500760b0412b80fb08aa2e8c51f8bc115964c4c48b4bc18dbe3e6a51fc761147d2e8e3b286f6947f19842b78e76922f3d5476680ad01d648da13fc1d71dfa020c00387130e3618bc0e78edf0076095c05a87650ec61d843af8be7174630046038bdd04fe198435286f901f611547aa8f2d02f605e478e8a3f01de03ac989920f1e81075e77e8083000e4bd4389871b0c5e073c76f80b500760b0412b87650ec61d845f58bc1035a300c772829f01ca2f9c5d18c011ec62f7451f827f01b61be40bc89171e423c7c5f981d71e393b960418ee51dc23b8c05680ef036a4a9a48bc7630ec2245c5f38ba318022f7451f8661096e05e421e8f2c98071d843af846d08ea120423f930f1dd63e2c7c7808d087a0a7c2da84b717b92f060e7803b016a1d7c6018bc108ea120423f8f8b23f23e3a601cedf00ba1d7c38e871301be) (ReplayFast.packedGroup 6 0x1b62442c2031109302602e81d10a1e0532404c7f710110aae04387610ec60aac14b4c0180920ab45f0c20304652e9e3d080be97470b3c37a4b8981161fca5b8c0f9062122163b08763011623220afc15f11092d5e0268b0f840208ca571c0c5062123b616683868eb7020c140407180ea01c43ad81c1255a252a474c6bb0e361c4c3b288e88e1b49d408881b080e301d4044807104ae1c3438f876311da2b841198eff0eb52b86016842491db02243b18019009a01240c78191038206c2474c625090a1bd2464c2c905351fce3b0876311d9063644787f282c702243b1818d24ea04440d8808f15e2058a3adc8e900ea01c412b870d0e3e0e4495b81cb06721d6a0b1c8c91dee058c78548e980ea2bc438f87130ebe1d8c1a481cb05ae0e1a03ac07100ea3c9496888e91df201c412b92c480eb23a477c807104ae2b8402d804101fe01d2570cebd12062baa3cec8230fee1e7256cc7d1107a1e6a54ec0f905620c423bec08701f20ac43be4a3792063c923c3c787104523b610482d1053523ae4758c69024e2952475c12502522a72474c123113601c41a8807104ae1d8449a816702ca3af49418f1e91371c3438f833882bf057c785816d1d75057e0af815b1d7d221678b8f4502ae3b4241ac0c501a24b92418c6f10da91dfe0e289030e1a1c7c95b8425255a0ce4016801917d608ca3adc0890ec606440c6802d0032044411982b1036116662ba8c8e80e7223c41a40718ec6226c03881c10b321d7c0398143174d16662cc807180e61d8403888eb02ba054c418459991361d840388b6711de1d8c0e0818d03de15d45b84597910e2212039c77f0ec201c43ad8b010e3e1c3419c804d0246226c3b18b0f16ce1d7c5c488ed11d623a44778903038a205c95b810f24ee3c940a68ebd06ee0d040b880eb1e423cc415f80730a1e1f1c7998599107a165c4a4c7a7017d1dfe3b080710eb62c0438f870d0672048c44d87630ebe240c0e28817070e4adc1a080c705760b4c7928f2103e63c8c3bf81a7053e3b823adc89b0ec21d8c03888ef0eb63c240e08191003204444a4494b92062faa4a4cef702ce484c75d475b95e21d840388b670e1a1c4c1aa8b870eb625242bb8b5692931d840388b670ebe2e242ae855916e216bc5f0489b8ec21d8c03888ef11363c7c57892b7039610940c68f0b1df600640d8876111d649e40a88ebe913705643b0807111d605940b5881715e220c677c8ebd00822b8240bcf09256e3bda3e5c8311082226a3c0c7cb24660baa3bfc0571e464b040ff878080e7015c3b087632542090451b8f2280e301c457180731e4901c6038871f0e261d7c3b0876315b6205c3bf8af103960e1c1a482ff0616093c60486d115b230023bfc071102e2b6c38687130ec21dfc17f830b05da30247918949049e1d6479a8c010c72302a4a4c75f0ec23c841618ba30c0e25223bfcadb0e3e1c4c3af87630efd205e56d871f0e261d7c3b08763181a0bfc3bfc387039e09b41a440718e3e1c4c3af87610ec601c4903881715b61dfc57881cb070e0d24185824f19ce337c4a4c6d115b11dfe14e82ed102e1d8c3b0807112962524791826d1e420b0c0ff877f050d47fe3b284b70df1205e14e82ed15c63c8c792829f1dc2012401d8adb0e3e1c4c3af8763102e0e1c96b91fb839e0d2240bc81707212b8e57892b714422b8a038c71f0e261d7c3b0876315b601c457881cb23fd205e4668ef902ce484c75e42798e7616443b84071853a0bb4791827915b61d7c3b191fb039e0e1c1a08f2100ae4a843e3883d102e01c41c782731e3e05ac75e4071853a0bb49608f230f062b6c01d8f25053e3b840438049250e029c06e844308da123c2498f2d00e23ca28fdcadb0e3e1c4c3af87610ec647ec8ffc3870692093c13692710da200ea8fdc71f0e260d24127837904da2fdc01d4eff8672070408881909dbf23341c84bf3807e03d49084be18b1e3cca578c1c91dbd2bae0b58f1e95c73bfc0a98f0e95b70b6c166803a95b31a7405a4a2183963b7c38f87130ebe1d843b182dd00760b6c1c392b50691233607b92929193055c0a88efb255a3b72352c2ed05ba1c7c38d87130ebe1d943b0876300e62b6c05a800705822f845788ad915c62bac46688c925661a6c352862f15da48f437c8a2117e62b7c7c8c1cb1dbe0d225f9c17b05ca03ac0778bf295bf3c8c3308f2c94431e0c386871d120a01d400c8041007e011421284f3035e2b7c2c28a2097c30b7456d800700e62f82570c075120b031407e890495b701cc5708adb17c30964132928b1d812f6e8ff8ebc95cf09647ad4adb85da2b6c389871f0ebe0b6c3b18ae106923b7c96092e105ba0e1c1c8838900e61e0c3b08af115b22b8c46788c915ce1b6436a80dd0c0e1b6c06f81eb03e24bcc51085b50b2e05e47994ae788da123c24484950b324a640798f9f1f2a15c4797459982f616647994ae18ec60b6c3af8adb070e01cc3c1834115ce0b741c887130ebe1c743108baf0a5a2b8496792dd17b62f8427f82671f212f6e16e8baf25ba4b4c38e87130a5a1c343ac869723f612245ed8bed0b2a2f7a5edd2dd04ce3e447d0924709fe14bc2df85cd17b547ee07e875f0eca1d8436a80dd0dfa005c8fd4baf8ebe1d943b091f9092a2b9637e86d495c32b8c3b18ad90ebe2bc416e83910e261c742968ae10b2a)))) (q (q (ReplayFast.packedGroup 6 0xb1c7a7481d80a6018c7b08f4d04b6183c98047978f2e2e241a0815d1e191e5e1408495016a1234248848708da036c067808124f2014c38d87130c5e1e5c663881d1e2e0aac7a68903058e3ebc0d9930c903b1d94047844908ce2072663c75f0ec21d8c7b3817d052e33941c3830519c120763af87610ec6332466586a3198d1e5e140846d010205e440e87971e2e0aac481933182d63cea78bc8851dcd2076140848d110a3d9a3cbc0370732112404a87990f2e21fc4468803103a3c5a7d1c48709223e2a7a5c05f05960372777c75f1dde47e47714cdf87a61c6c389875f0ec21d8c97f862f1f4647e47a08f4b1e72198466f4fa39f2a3e8c33093209e7b1d7c79e91f91ef14cbe3af932d23f23cec1558ee2a65b3bbc1558f68a5ff1c6c389875f0ec24bfa990c3d30e361c4c3b0876326423d5a995c2d915c94ca620584a8a62b02343b08441073a009421e876505964c4498a80dca64f0b64781532398223c527cbc40307fe3e5c2e28f94a61f16ec25752ff859e4bb278bc0530ebe0ffc1eb8f1709514b3e0408053017e1e8c43f880324f21d7c1cc92cf1466036c2dc85b509ee0f5c20183ff1eb33d642e28f56a59f0e640458053017e1e8c43f880324f21d7c3b087630c1e4c241ef84f70b72036c243829b1ef207f497f52b38ebe12442dc85b501ba142c08381030ba93ebe93c80530ebe0e6430783df261213dc7b484870b712b9e16a8a3285031c6c38987610ec60a042b68faf261e48f47c79327259e4acc0da817b1e8e240c7be800700762b9c7ad862f0c1e2c32959cfaf26463d6c003890306824aca991c2c508fe020402981ff0f76183c9918f30a59f038407692ce99db1d7c3b287610ec6126437086f919da1a8c67353278ada4c965dc8f6ca647096c7be53218c5e337e3078cde85570b2415547bb8102014c4818f47036a1eea5dcc7610ec62ee298fc75f0ec24c7634c8dbea6374c444818f42a633240c98bc16b1e714c46046876126214c5607c846aa623120c08392a7a54e1102979c7610d361a74672817915913e1601b80969de303a407592f31e8121f6029825f25410a06040927900a61d8443e856d261e023491e848f087a4b942208f8f08863db41c9839d1f0a00e41fc93111f3e115477880e126260aec16782d91efa3d6c14f81ff04b60a04036878f0f9d4c4e046848f0ec21104012875f25d74bac36a531185b611c4076875f0ec21b5436c86db0c0e12ac901930aa61f15b42b78f98a46b096c179923525414c26237805307324c22985c05326130ffc1ec5307a5421efc9658f899116181c3ee8f890da13ba607580e11dd13e76075847d0c1a3e7296bd2d7017d4c0e40d84aaa5ff096c79852f98f060bf2979c9031eed4bae3b0808d25ce10f2519c7610ec6303243ec87d14664b060ae8f189f131b6c1794a3385b628cc24492790ebe1d8436a8f89011a10f422084bb254f009406e4f89946612243af87610db2181c36a86f10ae221f40bd80811eee3e6c0758bb117123c0c7b38f89057a11f47ce4a3385b61d943b08a33011a123c21e8441073a11ac01292790ebe1b5406e8f1d81f21bf2519c87d02ba4b0243ec17902f649e4029875f0ec21d8c02e8a3305b60e1c1a083891eb6097c78e84890daa1b6436d86f10c0e21f47be4f1d84be49e43af82db0ec60e1c02987650ec23e7c0768f1d254e3e6278ecf9f010211bc78e8f6d05864a5278ecf9f08de108404081730eca1d843b1808b052e3dec7be82ab12060bfc7788467035a11245144a33a4f2014c3af87610ec615c416d838706820e24519848925ba1b5436c923d1f361b6c37886071eaa098c7bb887d81d60afc43e4a338ec6017416d92790ebe0e1c2b8817b01021d943b08a331e3a4a9e046848f087a110406e86d5073a0c3c943846a9e3b3e5423992ea94673c742b8817902f628cc953847325ca3e5278ec3d31e3a4b76244871b0e261d7c3b082db0db20d043154f1d82f605e42b883d308fa4b7416d87650ec202040bd857108fa4bac046848f087a11041ce846b00ba49e478e52eb80a63e5407683411eaa0b0c3ddc1ff04be1eea96ec05d24f21d7c3b08a3309124b747b3808d087a0b6c36a92e789760372519c05d24f21d943b08a33011a123c21e8441073a0b6c2358f1d81ba03e49434a33810205cc93c875f0eca1d843b18f671f2a022c16987f3052e0e1c076829b1eaa07f412f8f1d1eee0aac182890305fe06b42338a330ba228bc2518a28a5cb1d8c045876105aa0a6c018848f08814b76244871b0e261d7c3b0808b0fe60b5497652d78f461e3c03652d18ebe1d8436a8f031ee61bc47c552cf9de211547cf47a98f5202fa960cf190ae23c4a95ad21508f63dc2959cf1902ae3d1a956cf4102ae3c4a947c761251d4a9e90a85711ed94a4e0b58f0aa52313fc7894adf80e22b7c79b52838cc210b293cc16b038a073c93bc15d1e153c0e3af87611e053e76134840500a64bfa77ec4ff1df93e4e9878f9308ee3e72938c79f017d1f8e3f180bea46702fc3cf888b0fba481e1c582f29e8b4b0479181ff1e611f8e3f182f29ab7356c7cc4f31a54e090a43ec247246a0bca384c88f10fa1c2278bc4f70b7616ba781c6210db13bfe3b08f029df717042574ef989024a4277bc8851e753b8641e87d0991f1d843b18f61181b022c5d04c0b859e) (q (ReplayFast.packedGroup 6 0x3ac07080ed1e7a3bbc1668903010e3d0c2438ce8812b0a0493c875f0ec6232404a82d7000e0e1c5d78390812b23240be809505021d7c93c87850b6a16e40318903068229742e2815e94bb3e2c28585d4919305f404a82810ebe49e43c285b50b1629745be8b8523f217144648b0c970b020493c87611eae3de47c5932304b648f40dd8f9508f6483c7bd8f6896fb0254140875f24f21e142da85b90e3e1c4c48187970b8a0d2428e8b0d9e7e05b47c64a5d85021d7c93c87850b6a16e405a8a5d086e2b9605a875f05b649e43b18bc1070d29763af876125fe0b3c481850b0daa1bc42ea417d812a1e140be8a5d000e1e14140875f24f216e42da809502fa297405a84751712126427b808112060d045c685d50a163d9478882c525ed297624c875f0eca1d8416c93270daa2df437e417d8932025414092790f0a05f405a879700762004464c27f1761200624c87650df21c6c389875f0ec23d447b9862f04b61b845c247978ebe16d42dc871f0e26240c2ea86a18a1e0d220bec2810f0a05f424c84378ebe1d943b082db15c905f624c875f24f216d42dc92ff0a16240c2ea40958f0a02540be800707a60a043af92790b6a16e438987650ec21c7416c86d50dfa171496e852882fb10dc04a83d30f0a0a0404080530e361c4c3af87630d4202d4317847f02fa331c401887f0f4602fc0da817b1e7a00ec3cb91f91e72183c12d8b0c8f2f1c4c1e9871b0c5e1d947ab86f90c1e332a350c3d30ebe1e1438d87130ec20b6c9764437812a0a043af92790f0a16d42dd85b909ee014c1ff8437000e0b64464443787fe11c404a82810ebe49e43c285b50b7616e427b808100a61a8405a8cc70f2e05ec05f8cc9086d1e5e38983d30e3618bc6708ce48d430ffc02982db119102561e982810ebe49e43c285b50b72020402987130e3a025498a86a112061e5c05a8f93142e0b145c680bf14ba20047ca4a5d8cc229725c6c17306821ec252ec3990596017c27b927900a61e843d1888d10fe2044401842907ae0f7c22183f90c0e09b412a801b005200c47a581070baa3e0c2ab83c8942f2e243af85b50b721c4c38e8f69100317141a085288f2f0b2c3af87610daa1bc43cb46a1812a0b2c93c82810ebe1e142da9315171216ec2dc84f70102014c23883ff119202d43508f6712060b147a08341036a4bdc78946a180a61e14140875f24f216e427b85b50b76025416583ff119202d423880810ec21d8c1cc83d71002200c445887f10361e8c25784a90892108c35080bf02f63302350cb890ebe1d8416286a11dce285c07c8f4a919311c43af87610daa1b6436d86071e2d02561e987850502020493c805325fe02d423f88c91eb205f4401887f0f4602fc0da809512063d040bbc2cd263502561e9878525fe02d423f808124f223247ac8053050205f4401887f0f4602fc0bb817b036a2004445879502e61d7c3b087630842337c997808f006e0254211932114ba47e40d6417d88fe0f4c3af92790b7213dc2da8053171a0e4c1cc8faf02fa3e5c1ee4faf8ec23e8e04684409eb30aec16282c71e9a3d5c045810719d31e0c06e4b8d88fe1d7c93c85b909ee16d402983d707be100c3078f5891930f4c3c292ff016a11fc140875f24f216d42dd85b909ee020402983ff19d210dc5c6860f11920b1448180bf036a3ce25c6c0530f0a0a043af92790b7213dc2da85bb07a64bfc05a83ff19d210dc23f87130e3618bc0408b8d19c923261e987610ec605f4307808d08823d3401888c899cb11fc6728f1787ba480c257443788fe0f4c3b0879f0f46222c43f881b100612a41eb83dd08860e4c21b817c99d30ffc1e9878525fe02d423f87130e3618bc140875f24f216d42dd85b909ee0204029839907ae2004401888b10fe206c3d184af0952108c5c18b8d82f602fc163931897071b6c3af87610ec633a434e8cca8f0b0a0438d87130ebe1d943b084870922125405a87851f462e0c7b986f9000e00ec3708f510c5e096c5c2cb7f170a1a8c5c64b83850212443c28b7d920605ac79f47858502125405a8491090e1c6c389875f0eca1d843c28f171ef21be4003803b1eae18bc307825b16fa2dfc34d8b829e2f0a04243878512061e5e0b58f428f0b0a0424a8785000e0a0424a84870eca1e1437c80b50f2e0b141ff848d092211b4040817300a61c6c389875f0ec21d8c3178ced0cc2332405f817b199633a434e8ce699db49e40298f771eaa05f412d92f099931e8c43f88030f3e222c40d83ff00a61d7c1cc930907ae183c27b8f4f0b5e1b849874785850212343c28cc9068205747894cc999920a0424a80b50f2e0ffc6764cc98f0a0a042468cc912060d049564cc988da02041408495016a1e5c162805302f602fc3d1887f10061e7c445881b07fe1d7c1cc930907ae13dc2d785bb095e1a7498f47858502125405a8797058a0ffc246849108da02040b9805300c61c6c389862f19923c5c7aa817d04be1e1278bc281092a02d4676c7610ec619846604cc98502125405a8797058a11b4040805302f602fc3d1887f0f863dac98c4797850212543cb80070502125424387650f2e1be41ff80b5091a124423680db019e05cc38d87130ec21d8c317881d052e0a74664817b199633863078ced1e9d332e3b18ce519c13326663808100a64b3c7bb8f5504b61b841724cc78582) (ReplayFast.packedGroup 6 0x204029876104b64a843e387bf107a222c3d387dd017e0bcc0de86db16fa1b523cfd27905b609fc0088053086e12249898bb91ede1e7c7818341142e3d94202881c8f3f09fc93c879700220b6c21b848917723dbc134875f0ec21b6430393131ece1a5c040817300a61c6c3898f4d15ca18ac970869f180e4b3221bd2790ebe1d8c1c3838900a61d847b4808b0fe60bb414d8f57053a07f412d82bf251109fe0088797012a1d847bc84371f02001c01d8f4f0f3e09fc5dc8f610cc2097c5b3479f800e3d3c7c0871b0e261d943b0876307a6183c3178e7719aa200c13b866104f63ddc5f38455057110de00887971ef20204029875f0ec21a5c24482db1efe28cc36c8f610c0e10dc9688f4f15ca098c1618c031ef910de1e992dd02ba3c3a008c79709320044236847108ea11bc21b928e84ff1d8490f401189321e5c04a87650f3e1be405a803b16d200443cb879f000e02d401d880110fa12643b286f9010205cc93c80530f4202fc0de92bb04fe3df23d0c7a1111a20443d588039ec20b4c64747ab8ec248f47bb8095010219842158e7f094236623cfc01109321e5c3cf82f106822c323cfc7970f3e10dc0408053092a124c7a88f8f04b60afc0de8f7b017e48347b2479f9ee6124c21b401189321e5c04a871b0e261d7c3b2876107a6004437c8007016a18bc3cf8ba11e9e183c5ee8e768f3f1b845d0401180220f4c24c879705e20b6c97a42f18ebe1d943b0932a80231e5c3cf80070f3e125400883412591004624784950f3e2e2406d83ff07a61e5c04a927900a61c4c3af87610ec61c741c38389068214b440e8011057a2ebc722827d19a100461ff87970102014c05f87a310fe200c3d58011175e4b041789290975f3df427f8f0e903b0f4c7b68f671e1a0e6477984ff0f5e20241eb479f87fe0f4c24c8797012a05cc38d87130eca1d843cf86f90c5e20740de80b517421b847a78f7d17c6183c2468e770cc233b25d0c75f0ec23a1c73f86a31cf120763cb879f10fa12643b286f9012a020402980bf103a1e8c43f87c3016a00ec7b58f4f16d31b841328b6890fb331c05a481d8f2e1d8406d80cf0ec605cc24c83ff0f3e2e841e987130e3618bc3b286f9103a3dc23cfc0db07fe1e5c93c80530ebe1d843b184950f3e02e40de8f5b1efa0e1c12d83890f764c1c7b647bb81b6033c3b0876305360a5c0fe829d25111e7e24a87970102014c3cf8f5b1efa096c15f80bf241a30423cfc797175e09dc3cf92e105863d3a3cfcbaf24f21d7c06d8763070e0e2424787970102014c05f87a310fe1f0c66082f110fa3d52178c08100a602fc3d1887f10061e8444688110f3e222c40d83ff012a1d7c3b08399261210b41eb860709ee1b4417886db04f612bc2dd87ba9983033c7a7825f25b12ebe3b180db24f21d7c1c38389019e0ffc3cb80810ec22e845d74c118ec2036c067876307fe49e43af838707122ebc14b829d091e014c05f87a310fe200c5f182f12532181c12d93091ea92f8e06d8c8e975f014c3af87611ec23d3415f825b017e057c7c4879e971b12242498f8a96fb12542448f9e8f2f1e5c481834102ba4a4a586c49302ba3c4252ec399250500461eb80110732051478947bb8ebe1d8c66c8cd30b2233423cbd2790e3e1c4c1a487bb08da1e5c52e92ff04fe2c3252ec2cd016a3be423f847b18224c447c9827f1f311e5e236849908e21e5c14047bb859a49e43c180950ec229743dd8b7d1eae041c988883101ba3d5405a808b13aa19847a64b7d8f76297416692790ebe1e0c389871f0692240c04a871b16fa02d45d781b5171a3d0c2dc851d020e3cfc31780dd0c1e27425d7c09514ba2df45d780b496fb1d8c16692790ebe0e1c3b08b7c8f7729743b182cd24f21d7c1c38903012a1d8424c87970ba21eec79c8f5b0b8239ac73289cb25f21b54733869b01691eee4818b8d0ec60b3493c875f070e02543b087bb016a2df636a92f90616097c46f4a5d92062df452e81b5171a121c7a14b7d819e0b3493c878312062df452e81b5171a4acc79f4a5d94ba02d44819317175f020402982c7017e1e8c43f87c302d62f023ddc2c70102014c05f87a310fe1f0c5e08499120617445d787bb26492f06481805304be4a8477b4baf8102014c16380bf0f3e222c40d80950ebe1d842e08e6b1cca1a8c34d869f00d63bea5beca5d016a240c02983ff16fa02e40da8f390c1e097c965824696fb297405a8903262e020402982c70c1e097c34f4a5d819e49e43af82cd0ec60e1c4818095010205cc0298761092a12242498b8d16fa3d5c7a18f8b04be297434f82c3265a3da40478197052e06b417f8a2c96fb240c24a8b8d0912174424980cf0ec60b3493c875f070e02543b08b7d1f1e3d4479f85c104be334c7328b6105fe0a5c5f1827b1ec92e360de81b51e8d2df64819317092a240c5be816b1e8d2e1616192a096fb02045be82c3120622149984b7d87fe014c05f879f0f46222c43f881b10061f0c5be930b002609225bec903059a1d7c3b086070c1a1b447a486db1df520c63af8761059e20c2586c46d0ebe1d8497f82cf0daa48f43788f9f08f23e523c2c1070f0929763068fa091932234408478581160b2406e443d811a10f2140c76108e611bc6ad417d81f203720afc053017e1e7c445878d00da000c7984095a4f20a0404a80df01d2))) (q (ReplayFast.packedGroup 6 0x3b0a40ec0111d8120660088ebe902f004475d481180223ae2401c0111d6d20060088ebc8fe7004476b47bb834e1eea3f1c2db25d11e063c082828fb31a3c3b447d18bda00ca3e6c6850ed11f1e43c87d88f87117c3b447bb81ee021c05291e701451abe14187cd0fa2223441e87df0f360bac04983890f750fc6021921284ff01841f8417784b2097c81040698e3e1c4c7c8806882c701d43af876102ee058c3af876102f22b4c9798ace82c71d843b1816282ef3a0c5d0869d1ced02fe3fb881880d31e8c44280111d82015c75e89031d7e06d43b182cd0ebe1c4c38f8349039e0e1c3c180851d860b0c3e187c7010e03e403480dd016a11b40bb82ab256601c476480bf0d5e3daa0bbc0b500223b0448182cd0e361c4c3b08bdb02ee1104764862f04fd05de0088ed31d7e1d8476785d102ed1f1e48180111d7e3af416687650ec206b475b87c7032e2f6c45e82ab1d9e119c2248a8c8f8700447618ebd1d7e06d43af87610f86198404380cf1db206b475b86d5032e0c1445288a08f8f004475f80750ec206b475b819715611f0e0088ec11d860b0c33080691db11ec6950827b25391e8e021920480d3021402b80110ec21d8c16780691d9e01c423780bf0f4621fc3e187b1049207f40ff829b1d851ec616780110ebe1d8430386d909263b5c3068ec88f5b070c06e47ab840208da3d3c08b23d91e9602291f48f4318ec9254797808647d23bfc7a5017d1106083848501b90aae08381b3890e03720c8c4ff1ba905de2e08e6482c72e0c67340ad807e484a038c0111d7e03c47674011a4f2058c00882d7068201c405689030f621e9c2468190815b01c400892790f2d01c600892790ebe1d8c16b838700e202b41c8817714421dfa0bbc011015a001c93c807101120b5c02f87ad0ec61d7c1c3839103d6037424a834102c63c3c0df8f7c815b01c4008927905ae0d045c48903032206cc3d38495016901c6008875f06822e240b187b1259a0aac48187e2802320440bb808d1002058c05780b9002249e43af87610ec63c8479280711e460b4c1c3829b071200c43d0844080e320040088f251e42096c3b08177247a3ca42108163017602bc05c807100a61c6c38987ab016a00ec3178ea9162a2ba40568beb259611541ff8f2e8f57058c05780b924f21d7c3b0876305b6123c1c386d507121b6c3f94177902205da0d9c163002201c40d9866125611e9e57881630f4e055c0df8f468f4f3c2c0dc8f1882ef20040b180af0172004493c80530ebe1d843b18f211e4a096c0bb808b05da0b4c14d829d070e07f4952417784b600447968163015e02e493c875f0ec21d8c1558f2305b60e1c1c487f325461b6c3e386d50da220f424484930c0e201c79793091e51058e93c880302ee1e9c0b187978f56001a0b1c163100605dc41887a682ef49e407480ed103a05dc3cb47a79022200c4008761247a0044029871b0e263c847948f2504b60afc3d380b5007618bc23f860f1e8a239c7bd4803900605741a0801102ce205a0b1d2791206058a418c3410022057478448038e3e1c4c4018f91103b03ac0748011146e3c7a401c71f0e26200c7c880111e420afc1618f25110a3c8a401c80310232bc45d84803900200447928f2d1e42200c23c847b08de3ccc5728f2e9007096c0088f2d010a014c05f8f7b0f463e1c791480180221c7c389890306922bc457547e3892a47e417847bf8dc212aa3d5c05f0ebe1d8424782d925d60bc23d3c761247a004493c8053091e4b947d7802f073a49d47938f251e523c84791803907f203ac12d806d0f1a222c3df80ad0c1a3cd23cfc5c70a511e5e93c80e901d64b5477441918ec60642155c01115bd064604487ad0322008408880dd01f2040c0d84095922a1e32034c4891061004693c8761012a004406f80eb01da0aac7748f79010e11547788437016a00ec5dc8f610cc201a45b3443785b6122467442ab802203b407080e9016602c406f8095010249e4166890302ee3d0c7a08ee3010e0aac3c180dd1e7612142448f3f016a2974409887f0f862f0479c834124ed01a60348d9884ff183c73b4011812a1e5c13f80bd002202d4003803b0f4e11fc78d8bb9256a096c3d5401184fe11b40088797012a49e4031875f0ec21d8c34b82db070e1b6436a83890db610dc3cf93131002017c1278391020a47e406e87e325a6237a400c0bd15ca1f8c3f98eff1eb51fce02992348fc73ddc23c8f7c8f3f1e5c13f87610ebe11b416d86d50eca1bf221bc2db0d2e49e43cf8ae7086e4c4c7b3847915ca3db23ddc19303e51e9e9108f808f3f2b9c7b0427f8f2e025413f879f016a001c01d887d0f4e09943d5c05300c61c6c389875f0ec21d8c5858b6d16ce1a8c13d86610d362d9448b923d0c5d1e9e3cb879f000e21f401d80b504fe0254040817300a61c6c389875f0ec22ee47a6825b16da2d9c3518b650c5e0f4c90a8c0725721a7a3d0c05304b61eea21bcf6905a610da3cfc27f00221e5c04a927900c61d7c3b0876305b60e1c3cf82bd0f421e9c24486d90f56017c127839125a6237c08280dc8f571d843af82db0f2e004493c876304fe1e7c15e87a10f4e122436a86db070e0e2434b808100a62b947ae8f5b04d206f43f147a781023d5c1a082f11e2a2e345be810d03763bf23d0c27f0f3e0af493c875f0ec60b6c1c383890022) (q (ReplayFast.packedGroup 6 0x206c81946af8ef21aba24dc03701c2126a1b0c31f06c105d688e81752295337e28e83e8970703dc5c14cd58736142c1f44ccb87360f225e0c0310795024e0499118977f48a411b4b858e521da2436c2bf0c161b7c91b82428f3713fc0a2479590824c0a357c2db0dad075e0958215006502de0ba8259012502b61cd827e812705d415e80ad01d6224c05b80ad02ea1abc08280eb03fe0af40498b850f2a0a7c01b828303ae1f3c770878f0f3601b4250886c8f2b015c041817102ba426c839810f18122c2c84e8f63177d024e0ff82bd19820a7c04992810505024e3c6879501d60a7c01b886d0126075c036819909424352357c0b7015a05d466581c501d607fc02b82bd01061abc0b8815d213641cc087814d18122c2c289909d25522f0484b4ccb838a02dc056817503fe3304357c0eb057a020c14f80370d5d33060b39064980706bc0f940b7815a03ac0ba82bd016e224e04181672176015c0b8815d227a43ac0e7810f029a3024289913f161644dc0de881ba5522ee23c0c7790b7102de05680eb02ea07fc04181c501ee300c0b380b6856f48a411d40b781ee0714075801100ae0af40418f0102e2435c02480b703f216ec2e585c721aa43643b481bd08e60adc5ed8841014e433c40d8443112502de0088f01009203dc07581ff01060e243c08769053a2f6c05390cf08be00e486a840b00da02dc5854c8f8f1e01b2056c17503fe0af40568cc0970b07fc15e8c8f213102b60568bf31ff91f0e5c287ce815b03dc3e180f3015a2284765903f0092332c3b44be785b61dea3e1c0f7010e05d405688a11d961eec7e7804917ce0a7405381531fc61f0c02e8443038a015c15e8083207e2c2c3e492a9250a208c3ee8cdf208e1b8423a82f319aa12b266fc2db01ba11b424a894919b306f48214cd58b760e240fc4cd3872a0f62668c6ab208d332e15b8cc988be029a663c0df242133066608c8f210133060ff82bd07e23eec647c29f17c5304616d8c0789260372601c8cd034e0a743c0838903e5075e15e81d705052f9e0ff82bd17c70a0c3e78f6304812f060de8bb988fa25225bec02d02320ce411d47df85b603720bac17504ce456a0bac175225a1f7c0b5900a95cf03ec22e80a695b30e6c1e647df82ea44b40778bf3210e065c1c5829f057a020c5be80030f011e6634382b88937024c56c828282eb2ee40ba8be304ae0a1607e807882eb05d485f83f1178105d684392af201600dc02680e5053e07147aa8f5302ea0e2414280c1018604148ab815d21ea043c0a683450936064c04987990f1e01b40b883ff22b2144c8aa449b821e013457381f703f6134c2ab92290e4e13b41d08032850b00dc0f981f90326024c3cc878f00da05c40ae915921ea172c087814d22ae144c1ff915482eb00dc02980e5053e0af404182eb16fa1f843ef87dd03261e3c75689d300da025c142817102ba05d48ac90f51082043c0fd814d0936155c8ab810503e92f8e132900a97bb0e841cf872697b7012415b8461014d2ee65dc90bf015a2f060b3900a977f06f4239930497733d547a987ba97630adc3b44baf8e9216943bd4ba1820a13025c6c04324212e167b18b0a97071f0c26147bb808e1eea3d8c0570f611e0615e878096fb01fc9774b6980ae3cc234fc0570d3d2d9e020921096cb0afc7ce4b1580b24b2a449c0ed265122462398efa886f071421b488f80b23daa445c4792535221e0308bbe90ff01844484879809a48e2220c061088121be238930a90db01fc7c2486b80222f6a433c0c7250d218e20a922c80db014c036424180ae090204bc07f012d0a0e041828282ff02040bf4181810206021edc05907b50f6602c83d8812701fc0494429810a10a21ebc05907ad0f7e02c83de87bb01641ee424580ae0912124c0570491090e02b8242848f015c123414580aa0512213c085084d10ae042842a850f020c143442d810a10b2142c0830509214e4438852905b221c4164847910e211a3eac88f0fa9215e43f88569083222c938480f9116219a3ffc88b101d1ff63ff87fc8feb1ffc3fa47ef8ffe1fba3edc7ff0fb5209e4208826901b2104406485d90f2218a42ac87910a9202e43c880a909321e4424485b91262172427c893109d1fde3fb886e90b31fdc42d483f8fee20fa411c7f7104520f641e886c907720f442c483990d620ea2c4c8390b112c3616986b306ea0a6a585c057170903d607a803f1f5508363a1820c95d7022c9274ae981164942573c04d247d2b9603091f095bf04149044439811a10e2055c0870155029e04380a68877023421d443f811a10fa33cc7610cf1095602f82548537022c14d429381160a4a14ac08b05290a5e045829695a7022c8f5429981160a623bdc75f0ef513be39684ee8cfb1d8433e43eb80c20faa03cc05b00f1029604380a48147021c05140a9810e02a20a6c05d02991816395860489eb1cb427a44f18e5a13c2276c72d09d913ce39684f28cf71d8433d467f8ec219fa33bc7610ced0ce639783388eb31ca43ac418b8112062a0c4c0890311063e044818e87db01841f643ef80c20fba1f4c06107d101a62108068850311c41404acf80223d7a52ec74124b928de1d19226944301149094a1780223b6248bc0111da5237e0088ed0914b004476748a180223b32446c0111d9122160088ec690fb004476248318022) (ReplayFast.packedGroup 6 0x2c477a8ffd01e240fa058c86901be4b6c353403f807e05dc06f8efd03fe024c166838f038a240c763876b09364abc76580b10ed23d8c3798ed10631126e0bb80df012600fc0e2838f03e6069c9578fbb01ce40fa01fc17701be3bf4049803f1772126c0e1838f03e606bc4498cd91f9d2ee62e5838f038a07e201fc1771dfa024c01f8f0101ce240c5f18ecb17723eea5f1c1c301be0e3c0f981af1127070c1c781f9059a3b1c16181ff010e03d477882571dad00fe0bb803f01e20564884403f82ee037c01f889316ce3ff2449c89302ee037c77e82c303fe024c166838f038a240c0fc8ec70b8e1d2c1a4877b0e221da43778be2807f224c01f90eb02a642ea01fc17701be024c78080e7059a0e3c77781c5007e3b1a777c7a31fc500fe0fc85c70e960d243bd87250e460cac19681531f9e419402d8a21010e00fc06e803309260eb2449c1770126126c44990eb02c244f2449c0df071e07140f981a7112605848e180e72135224e88480e720e5126e24d90d702a6442a24dc16902c2429a0bbc1770936224c0b591189127126c0bb88931df91f462f787d091270b0c12f816b1125187630b861d0e4d1ede0b3816b2175126e0bb8efd01261edc0b390b31e56040c00882c303fe0e3c16681c503e607e40c981a71d8e41ec0b8815d09361da489590e5053a171c18b83451e151ede049810302ee3bf416181ff0f6e0e3c16681c503f23b1c2e585c902ba3bbc1a2877b0de22f8e18b8319053a095c5f14eef82e2442a3dbc0931dfa05dc777810300220b341c781c503f23b1c0ae87b7021e05341a285a50ef617342ab8f0d1e23013409f4f0f8be21c9a786c72f0ed20acc37783168f6f097c0b8910b0b8e1edc88681bd12253c2e377877a9e130ac44664eef82060b341c781c503e607e47638eef035d3c0e0b390d49ddf3b0416680871de211b42d48eef037a059c86c4eef859a3bbc4894ec182ba059c85347b7a21211cc88641779dfa0b0c0ff80570106024c0bb8ec11fea3ff40da86a70f6e041c0b78159059a41047f1810f039e30240a690430a2640cc23e8ba71292274c95482831616223c14e8257208e1bc418a47b7836a0b0c0ff8057010640fc0b7815920823f8c08781cf1812053482184f708e617045d3894910821dfc4e992a90f6e20e41438b0b0b3a0d5c0bc81e29dd314740a646a79ffa05947e741778126040c3538177255e2284765838f0ed21bcc15982cd062d05de08181771f9e0e3c0e281f90b9633660b4904098071d2c3bd46a78126040c77e8c03255e22847fa8ecb207e07141c782cd0ed20acc188831704ae1b6c3779045208e11d448986a719b13b362d285cc9807024c6018ecd1dd206ba780c7a3207d3bf677e900b1e0205ac89643a5874e0e943934f019dfa402c0b390bf02e205748ac90f5021e070c0a6851322aa3c04202915a9e033bf4805817122b2057487a809302ce42fc0878c0903860534284875102063d547a982cd071e0cf40fc87270ab63b1c3b4877b0cd636f41ad8cfe9dff20241eb4efd812603fc5b390bf180605948964c03812605de07f8177071e07146014efb97ba0f22663c48507d501060208cc699a3134c2764cc9856a3322434c86901c603c484c4869a102039c89d47cf84c24112058c0b30162037c3e7886905060a7418b86db0de2334276bc3450b522c2c3bd87c10d7e274c76b83169df31afc3bd4ef789260faa779c51d02e93bc602e81cf01b93bbe12b8a9c9d7b1a1433e46a785863b1c3b58779208e182c3538ebd147d3ba676588a117713b9e378903e9dc7005c7d54ee18bc2181276cc0172421244e16181ff0106244a76bc29d05053b4e16783109da3095c58547ad80ba1eb2766c1031d993b3e379876897730e3c16680f900920ac45dc4ecd871e07140f94ec9856a1da2763c3871d8b0ca41b6437386e60372155c2cd03a60aaa674c1d319d13b0e2f3867c9d831e8c0494ebf8d6a0372756c4f702992ee605383170f771a2c3b4417781fe4b6a049c09322a244948b48f771eea015c16180811d5a40840bb816b02e205740b39131231643e486481c50f76043c8468c09029a0384585918d0a264aa40de8bb9230d3ab67568ebf01be2e3275fd15122d207fc04082c307e244c40da816502de0564864918b21f2043c60481cf029a4634289918f230e183423e8b689d7b1fdc3e44ebb80a20f2275cc1cf00ba1f8a756c25725152d9630383ea82eb053401783e8812705d4049912101023ab480b816b02e205740b3912f22f243dc86281c5021e0534604851322f645c40de8b6522f93ade5ee83cc9d5b09648908081057e0fc489780ef036a05940b78159218a45e487b810f039e0534604851322f645c423e869f1d5318348be4e678486004c1ec46af892a1aba6adc39b07d133b615f860b0dbe1aa2674c2db2435339e2f0867c99c34bec1ee481b8bce18aa05bc6810cf9024e0ba81ff057e024c14f82830f9e3d8c12c8b0a812705d405b907b04b2206c049816b17e63fd240dcf2b1e5a03dc3dd90b302ce4b6c7fa40b7810605d415f8057016e03bc0da8ce104b205bc0ac8165213641cc83281cf021e05346048513213a2c2c40d909699c302dc0ba8bf302d63382672c49107d133860da80ef01060afc02b825902de05640b290411fc63f3c0e7810f029a302428990431616))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c100826d04a92d5602580a6965f2d545a183b5165d083e10782110e4d3e56393821106d93e4e04284791081167e2df859e9f231ce43b74f8f82063e360e280dc88af115c3b44f8b89260fba7c4c2c90552080c1494f87805e3d748ee813a9f0b3e14813825f22a53e16133825904ca403a7c1c64b0c8a36d27c0c6390c7e18cc6d64f7d8c7e474c8b2860f23753dee2ab8ce789a6339a7bcc5db0bf53dde7b280dd01120db27bac449088a41827b9c6e71ee31e244444f6d8cfe1a1421c4f6b89261dea7b4c10501ee419a7b3c50b074e1dec30b83ea9ecb022c16980dc9ec31a1433c475b853e07fc3ad4f5f80a200ca7aec5e91eb71d3c3934f5986061a4c04e82b89eaf11fc30483d89eab036c064825500363eaa7a1c6e105e53d062858f3d89220fba483c48b120d3ce61b58ae89e3f0ad418dc0f9014d0c4e18d80c706253c6e8f087709e2f02840d84ee59dca0e4277ec49524013b9615585d497f717642fb4a098c2627de427884293d321142fb49cf8c9a1d5a4d4c7450eb105060888188827b050400c813c91731a6c3b7407380e622e24ccc7210c0901ce4e780730aea27a2039c0731412273c2ae8f54930b1a043b4490787460faa45cc073141249744c289070e2e1c4c27688b91351241e4cc89f7120e1a4c0398a090e522fec3b44ec18bea3aa64238860941b04140fc49f793323c7c1e089f71d821f4c506885b0ec23aa2760c07f01060a92506c07314121ca43e9885b1e85266678b899887a31a2437e43c7878e00741e84a058faa21ca500c0fb014d26ee025845911cf0e741e448b98b06266477e868b0d0a3b943478a05140221844fb85db108e191c1db85f4906f1d0c92e4073917220dc4d480730a5e13bc26989850a7a26ea41bcf4100e7239c4fb8073110620dc50687331e7101ce47389f705d23aa403982e91d821d8477ec9cf0aee3bf2381c32306d901ce47389f7140a19141748073108a22e441b8a0d0e6601fc38189e90afa26a47ab84f309de0ebc297857f0bea1d5c4cc85d711123b943c48985094a1b9434b867708b2114c84f470391ce27dc502864500e6211445c8837141a02040428f1b13523d5c27984ef075e155c2fa89bb0e063cf44e74f57906e283404080850996134c4e789bb1e7b16542b948e79172239c4418f1713323d5c1748f3d1e013d5e7ab89cf07823d5279ec837141a021404186890d063cf45024f578e3a13cc78f4f558aee26a27a9c7610ed13d4619183389e9f0f042794f4d8ea214b27a4c30b0ded24ce26984f091cf20dc5068733130a15543ab865711ce089c4994f478e421814028839f07913d1626984ee917322e44e74f399e721d5a7a1cee50ed13aa67548a00917315ec2bb88b89e8315244c248b9917226a279fc72f0ed13cf6500869b0ccd3cee2f086769e73192c4c248b9917204d4499c35512653cce3978ce09e630c2c1c84f2f85a60e1a795c72b0fb13c9e1d785f49e3304cc27949478bca178c0194837939e251c41b885d0ebe3c645008ea913ee1cac3b4868f0af2266278cc75f1e313c9676885d0928f251c78fc9a91e3715dc4e74f0b8d821afc06e8ed1097a174276bc6c101b93b460f681e701b9251e4a3875f0e5a01fc04187690d1a3b047688906928f3b5c4f48f0b0ebe251c4e78f198af215dc4cc89a90d0a49ba785c081010a162c2d289cf137613442b9494794023c5c4cc8a05128e1c2c39887490e7e26ec7858a08928f2804040808501061dec34b866710ca1fd41b18381128d3c4e16d86d29e171d7c7898f0d11060ba47854f178af2273a78ac75f0f993c4e32889849e1b15043ab4f0b9d521f644fb4f09860a0e42781c28b0cf13b5e76b875f0afa3bf2780c72b0ed13bf693789a89deb0c1437c4eef84060a52772c6850d1e28044fb8ea9810a020c7544ed7810a01fc041857f13321a4c342868f120e28044fb85db0cd23b4643287db05493b2e2cb88609d83021404186890d0227dc5008ea98bb619a2673c13509dd3386343876899b3015c40392fd25524c1400582429983021423d884097c7021c07b80dc97730064119489380960292445c43d1dca3e8a434c0ed01c203ac84747cf84d20e64202809587b2025403647c5838e04140d947b780aa13fc445880502891a9e397872b047115b601c80eb04d21044036449b8bce19da0efc1c9022e06220bbc69308d102ce36e86090d51024e39392290066178c11d4067822207040d0818880831a0c673403f812600fc8a587a3202e01040b5912e80cb0c5406d84c280831e8c80b825f02e205740b3917921ee43140e1810f029a302427b851322f645c423e8f09211200dc03280e100810196202917c808301b43c689151d520f7201fc0931dfa05dc06f80b3007e019403380e901da0384020913b2102021c3db815d21d6043c1668eb91de2073c8a18485029a44dc27b860f19c22c2a020c04103be3c240b8815d213641cc2e581c3071e07e20efc0111d82330404381c300ba0b341c78eb91de20aac0fc84b51d8e0c5c3bd82b501631c2c3b44041a1323c24781403f82ee037c01f80411fea446407192db20f5010601f8177016602bc77e80930162126c0208ffd01c6077c0ac8fbb0f9e3f8c043805d021e073c155814d208613dc58587c5107215b42ce4041808205da24dc7a30d4d02c601f81770126) (q (ReplayFast.packedGroup 6 0x70c0a646178e92185a790c63117f5332607d8cc890cf03e44334b8980224892039c0810ec20214796923d1e52020c7918b891e424b9479b871b0e2601ca98dc7632633072c3c54f3b8d063cea966c1cd25992b4e1688ad2a62f0e742795315879613b2989c60f16294c4624a82d501b901ce307862f00e533562488cd4a61f0b741c8530d8e761db2985c63717f5091601680190471025604a82449edb3db433c53078e4a0d22587c043161d446e07d80a8962b025458a510b892a074c3bc85b49f4307fc8854a858aee16142c18a84832b06547d0911aa60709247f381531fa54c0639e87370e763aba0b4c1691f854bb632392eca5ff1d443a783eca5f3191c31d86511d314bde1ff92b49b7336cc98e8db89b671a7434d8db2a5eb1d3c2ef86248c7b18f431c8653167118f659f863d1b6d48ee943923aa5e70db41549242a5270d6c1aa8c2090c74a1c825886320a14a1e9499286a5e31d4428e8348a5df4bb46d78653166d4bb632a865116f54bae1dc83b7165937e66fc83b51b654b8631886470c8a36da7c0cdaf1f0236a25ffc51717fd4b762fe92dba1ca1b9a96cc203046d4b563938bdd25a717ac0194bc38e662f0c3b652d187362b92967ced10b460532575c20915d54b3608f9272a59712342da52c98d0a17b42198676941317645fd869d14114b0602580a2a1573f4c0ae90aaa57714dc29d92b98a82389a956c045242147f630791fca0fb017495683f907fe44020cec4dd0e4d06560ce819520f94ad695a840b082246da95ad19d082e4682959c6050e4213ca958c5690ace134c27952ad80ba016c7ef83f31fc94a0e1fe92828f5f3dc43724787907e1eba256c78709594a9634e8610a5471a747c852a188021034814529da53a467c20c91a0a53b103c20891baa5370fe4202840323554a4e20183ff080a4722948c1ff16d128fe1618a3ea4e30354061845b24e2130a947d03b07ea40c281fc68d0ed101a603488a09f7b40fc2268fbca513009400a83cd0d1e0f22943d287082a105c8dd5287a36a10648db528387ee40b2940c7210e2a14a2316c5d90be918a631687150c511c1e0db90548e031c1c38085009e9f134c7a752798e661db293bc693014211aa938c025002a1a2c34483caa4371d1c90d482b908a20aa04ac01300060252928c6890c09429602e805b2149493e3c6891507ad48fe87582388e871d0c3ac52398e8a43b291bc06100ba134c294523583ea42f2916c06100ba016c8278fe909fa40e27edc1611fb5429612490a502ca489e0ac8fc2a14b0174124805b1f8f3f6c0a98fc6849305ac0b3815d2149055612481550289488606a80c3098e1a2c26051bda44246f430591bea443183430791d4a43f1ff444e521b80c2017c35c862ca42b1a3c79f520f8e7e1d62876c05f00ba0c841a44fff80ba016c8768fe502b23ffa876c16b02ba43b2906c5df0c5519d633986750c49482615f8b68962b2c5412152058a2605328fec2c7048547d6276813ea3e312a4647cc8f103d47b60228076a3d748ac1f551e18bce19fa8e1c0d9019207e28c7c6c50bce18928c6c39d0871042e085819902fd461e2b88180a2fb01540df8948a2f703dc0d180a2a2e313648a9c3ab0e4d442e1618248a1930d5c1a68b049ca71cbc8f34dd783e2454a4dfc1ad0362044493949ab937e2ebc2d287350e62185c4d54aa7891e19bc1d5843a8c2f16945d7875f0aae43242e6833d09a61cb429184ed23fa185c39349ab85b62a9c2bc85770af6373c4d689ab1c662a7c1c286cd1da2174425c80dc954f0b6c73c89d71c3627641c286cd0b0a160c06e8ab322b2378a4dfc7371c8e1cd439b8e5307060e141c091710b5227044df80dd0af2375c2bb857b1c1a2a9c04d9255221649ca8b8c9c1137e1cc43bd86cd01ba15e42bd8dd7154e456625c8f24a2af0d3c63b5153897217428a8d151024a04a454c515194a2049c632514b80ba053401380dca287220c89fc8450be944f63b18768a2771ae489bc7470ef544c639a8756a25f134c896c7510e4d44ae1db91258bb617d2890c3b50c9617d205ac75f0ec202d4368c2db0da144763998756a23306b40d58047014d239e302805111cd445e3a88522a21b1a6c760c5db1d82198a885ced1025a06c287cc6990bba198a87bc69301420ae287ac04b01553b0e046808b1d8543ae3488768a1cb211c43a50e3941618f447c50d993e215d44ef507589421b92838d0d920ea111483850d98892113488050d7a1c605ac7ec50cf862a0e4241bc55b106d432626985a50e92149a862d1df0edd42e6046808b0082021c01580170d0a42e285fc67d0cfe1a0436b50bb8d2e1dba84dc68b213542e61e68468a167161c2bd8994a15f21243f6508d810e022c182908ca14f19843735097810e022484b509d8aae3d1284dc08d010e12dc23350998bb617da841c27b20ff022c841907f032e066485c507fa106021c045905d032a41fa84bc1ef0359249634b85db04f61992456c8ad024e049449248ad914604a4456508f810e005c045802924620ae417f86a6a11b1a3415c50878c8e263a841c0870116022483c9117033a42ba840c27b222d41ee326864511e9411e3d18390a083131c233500f810e02240d64ffd819e03042634fa18332420a7cfc2d1041209527cec10304da08041658237062a3e6634487689f2f) (ReplayFast.packedGroup 6 0x342a6f9cdf30af239aa685d44d1a1615e4698544d8aea15fc684544b99ee5126325854f288f17dca22d1e90ead510e534857514d551061948f2ca87f0944317542b81b250aaa1ec86128771cb4a1cc68b227950de209840d08024672a1ac3af09e550ce6a2858114dd50c634485df0c0950be297926b252550b63a68726985b0d6c616542b8192120ca14c1f30ba1509e1d7812309e55096a128a910afe2b02a12c5870b0237c2a10d4210afe16045445423a846342c2c38a6aa84715fc2c08a62a84337a42c38ab8a83f1d3c96a5415a82a37cc2c38ac2a82b15fc2c08a92a7874f0c6298587149d4f0e2bf8581148d315662a858714a14cb69968c68a77f1a249df4861a82a1a2c9e18860a83b385c2bc8dcca8371a8c9e3885f1f21506634486f4a82b21841d5c43f07520eaca0a4dd38af2374aa0ac7290ec60ca43a2872690c30dbc430515989a22f2a77ac68d1de92a5654a85750af62a5a54ace130b022a52430c86122b250541aa8d1ea82f15e46835415869a4562a05c5791ba14d1e70e85751c4d4566430934727e63184a0a868b0ba2502c4459159014215ec524540b8d16502a952d3c70c664a92a0ac86118c2504e2bc8c4ca68f21849a354118aee3a02a07c68b17094d86346913c9e031a247804aab8b0a2aaa430c8610d1610fc00e868d00621a2411d517b8aee160c6ee4861a7861614430917b27e615dc9b0540786b630c29b0cc831d022ac451d9360a7f715d4558517b90c215dc2be8e64955715dc2be8aaa90c34f0c78093fb27e62184a03917aa7e7120c9f95407a80e1744a059158a80f15dc2c18a850ba237940f79406a65715dc2c18de6a2f74fec2c2932b096e17442bb940f190d4566012808d1f46222c00e80f7227a45ec051871106da079c8ac540f949a07bca06c35b18514ffe1ad8c36a65715dc9ff4861a7f61614210932b281a12dc37a8697091e222c0508577155a2ad42ed866310c2211c8958a78a81b10f4241848f1dea15dc2c1940727f94cae9fd85850aee160c5268c51014212dc995940b891e1bd2a04c6a30e721db2a03c34f1a114fee1b793faa80b15dc73954038c9630f29ffc58318a14fee9fd93ff280315f42bb8e68a7ff15f42bb834f1a614ff62c18de4a7f715dc2be8c7c9bb715dc2c1857d1bb54fe62bb857d1cd54fde2bb8e88a7eb0d6458353f3896e10f29f8c0f701454e661949398a7df2e8c9cf53ed8b0a29529f5c58315214fa62c8876ca7cf17743519324a7cb160463153e38a9e30ea5d1cba30df9302e60586fca7c30ca49efc74f06914f762be8ac0a7b715f452753d9896e17429ebc2fd07214f5625b85cca7a712dc37a53d1861a0bec06e512b8c9644aa9e7c73f0ef54f362c18a62a797012405553c9869e29b28a9c3a922a54f1e2ee86a30cc54f1685d86f4a7871ca489e53c1891e03729dfc3ab073a18129dec04901494eee55085871ba14ee6683858714c94ede3199130a76b0d4c58f539d869e4e729d9c0fb01494ec62fa91e922394ebe39b8d2ea75b0eac2f84b25869e2c929d5c34b169d4ea61a98b18a64f120c99353a7890610ea6c5c5350a92362a9d2c76306523d729d1c3a3091610ea9d0c6a31f214e7e24786d8a73b0d2c5ba539b83163b129ccc36d0396062a965d2cb12c14e5e3af87490e4d4e5632b863f16ed4e4e3a6862ea7231cb4918538f8e5a44f29c6c08d23ba13b4277839d271704b401953439d023ac472c8eb31b7a4d0c7535389a1f23b2c9af53878c8a192c62353859f46120c2355317811a00cc09c9316a65f4cbc6aa5383869a35529c0c6450c8e36f278cc3c31e314dfe430884722494df60f789bea6f7072c1c35379805e007409f53438d3a4d0a9bbc35915ed4dd61a78353165539b63518e6ca6e744c46535371803a08e29b7c34f1a794db61a78d32a6cf0d346ae4025804a4d9a9b5c4d900654da69a88c92a6cf03547d14f018ec63c029b2c34f1a254d8e3898768a68f4d1c6305361869e34da9afc6392261353e1a78d4ea6bb1c8438a8522a6b719443ab53598d3a18e49235357820a131a9aac6450dcd4d4e24786d4a6a315d4643534fa2e23e8a9a6c3f50c214d2e43986e4a68716549a153498e721a743b653478aea318a9a2c52f0eb94d069a08e38a6870f548df53418d3a38c299fc69b0d4636d299ec69b0d4638ca256c5c109594cee01983312477136c3934863a476218a99cc0b11df14cde0878348a66b136c0a48f4ca6671a8c923533180a20f323cac0f30f294cbe1a5834f170d4cb61a78d1aa65712dc445532989664c9e24786f8a2b30b4c8ac8f649c6f1a6471b532587aa1842991c69b0c8a2f0a990d11d0eae1cdc63d4db39b6636ea98fc52f24b94c7634d9246a5ef0d3c69452e590ba22643b752cb869e27ba955c34f1a7d4a967659130964b0d4c59242d18c8e44aa104c20905a20a6a94ec5430a8a14c46c7529b8a86151462451f181da47c27b3c5111ecd1f3e23b87ce83af08940eb4b7d821e2df2504c63114114a0e39c92a49e8703cc7a1459f88e6167a912c0ef25551ede0df87b6816711fc059486d84ba21b28c3c10116cd44be24c92f6a19310149414f8fa5364a727c1c1bd230d3cde1ad90c89e5b1cb48974f298c663e0a448c2cd1f1d223e0788890886f041421b42c5858a223a587c26f161d07360e692ca9e47))) (q (ReplayFast.packedGroup 6 0x9e478c89cf1102477ca048c811eba5134a3949cfa8064c8213cc733139e225c13c49cf8996165c41689cf276e140c57c8c8102864792a8cd50f29a5545ea878381191154561c09366aa2715d41b789a92a1e513aa88c3f70a01513ea278c86aa1f52344acc57d12b1543610a8225006525661b78958aa17490c0d0833892b353bc2ba835b1a25075e397818729321d8c4ac8d1916361d3c12783390692075c1bf9501029954261a78c88a9ff0d3c63754efa9de53faa83d4d50edd5416345846aaa0715dc5f6550189b23d72a7fc9a9268d4aae9558c8a98cb0d3c63254fd8afa38b2a6dc64529b64762a7dc6b929f344ec37b82ab0de953de2d6877a972b2e541a78baaa6ff4dfca7154f58c9a53c2a79c3cd08c553c63ab91e9213153be4d49400a18b15dc7304871a18a21c296dc64905ce4b6c84c53f9826a371a714d3f91c51061e0168186a9ab176c44a8899108a1f5417487891ef20a9c33194d50dd153b63a2856124b94a9e04692a6a9d71db4752909890bf538c42f8772a9d301343d554e7869a319296ec64725b9535604783af0842535284ac58f2129539699f92e5a5ca538e2ed8664a9c305341a454df869a34caa6dd4db21313e563b18f9528ad537650081aca9b71f6c426529d8afa4a72a6bc57d29ad53662be85751ae92e662ba8b98a9a715f4a6954d78aea385270bc5751c2d535624c8464a9a715d46304be99cde2fa473f85fd29a3211c3eb54cf891e454c7d14c0780c2301aa66c03109b9532e1a68c40a9932f741e554c78ec6515c1b6802d0062137410754c58a4e14a424885b4a98706ac0d68047027d53063028051046552fe2a8853b1ae5152e2a585371b0d52f606485b6a97715446c054b981b21302a5bc4d923dd4e5e26c939696db0d745b654b5891a10f2a59c4d90e4d52c6241843ca95f10841d7846298c7318c2bb8c7c979b386c1718bcca95b012c0d754ab8aea15f470f543d85c61b9a6f7c5831bdd342e685943d1b8d517e43891df0ee51fee439887105d2477c3fd4c4d8afa15fc6264c5398c6160c6294f71891a10ea6edd45f1ee24d7a6e3cddb1b8d52a60d581af01ee029a6e4ccf7076634226e3cdc90afe15d46e34dc99b9215e470954a78e56177c7ad54a59abe15fc6bb54a3a47a148aa50c5470a9636929f1d4a11a294a6e94d8c491926150c636529ba9464a6c9f154a3987e152463154a18a9e33caa4fc86325774a4c624834d1a054ae61a7835316354106043808d0182033c820529d8aea386a299c533253a154c95d8e0e8a674ae4a4d8532a5734ae4702549d8a7a35daa4dc5350a92361aa4cc0890052515a299cda50a663932a4bc05b00be09d2a4ac555187d524e643853918e152462ee86990cc9342e685948f8646523609a833898f7522c644858d18f5342ea1e8d0b2265522e2c8858f18e152262ba8c3ca90f056428154858aa615046395133a8ee44caa41c1c503555206a4086510ca62bd2a40cb030cae311aa3fc651188551f66548651188951ee61f865119214fd69fa8c36a8f3159c2765373a23a4dcaa3bc57f0aea3142a3ac4d3272d403e06080cb03f2403aa39c32f0066061e0c39456a8e315042aa8d86866303242d8432f865e0cc4019546f8112021c0d7546d9a7615e4687546b835606bc07b81f8a70b4e142344f998e563e62a34c39d0875519e1718d22a4971ccc34e8639249551963a7824f0bbe189a84ac5911a45112e227844b2129518e2f285df23d5342ea1e8d0aa61b16549864d0b869a0dbc68554618912131aa2fc69d0c721b92a2ec62b0c4e514624983e88ff71a6c33186ff0edd1f5e17187d70ff60a9c04781b103aa0e32a1ec72b28a14c5e3b18033065e4b52430d31710c137b6a1e8ded1cc93a6e1ce843e9bdb15e46f64dab9d3619143288daa9d373a6c3258dbaa8a31a3c89e5441808e028a2ccc599190550f62bf85751bc14fee2c093faa877161c62b53178b0215fc54648619bda161c55e43ab8ec65102012c861004a50ec1d551398afe15d46ee437583b644e2012c8610e5a1d8c012837527e61744a1d843d087e036c06c8031005e00741d4839d28a24c5c27981a10ed21a3414a94571d8e1c6477c437586ea50f46f8544f869a34ea6f8d44f0af215d46f8544f9cd215fc6f247058e0a0cd2a26c74f285f17ac393542b9ce615d474553c781f2028a9c6c5950b1e393299ccecb1cd215ec5604ecb8aea160455a437590c21d8ca1e843d087e120c01883a9073a3b2c77c871906ea4e342e8942b09e60684a2b868d26714e361ad8d0aa267314c2bc8c7c9d970dbca1e843f073a0ea4018843d0906036406d88610e5a1d8ca27944d287a10fc1ce83a9003a00c421e848301b2032401288610e5a10847659453271a14bc0fc9133254a4e946175133986e317464a81e118960ed424f91329d97218491e944d287a10f4247843f07520e742108df328aa13b497a945d278e3b2ca174c2f86b630baa1fc7210e2e50faa2ecc8d0aea32029ccd39902220db2a2dcc890aea3252a2cc09f078611aaa2bc36d05a60a52a2acc7f0aea322aa29d453149e15ec63e54538aea1604526544d86de5132a28ca3b262d37ce6f985750afe379aa26c381287a10fc1ce83a9006210f424180d901b621843968763289a513e2e8942b09e606843b4868d052a3b1aa26d43d069e) (q (ReplayFast.packedGroup 6 0x21144918b8726163a9a491c9232132370462fc6351d55273e39d8e128faf192c32686451679132e26587d712463aac6e08e5b0e7a500ca044923a5c21a6c84c8ea50ee5209ea0d8e551d56209c6db47d798263ad46ae92e10fad1c063808e8885a313d422d85cc804b0dbc01241d798664c8c61b402586520b440128e4506b615dc69b4025804a15dc49182d11a720e0401281d72a120d3c4e7492385a20e0401285771a7a1ccc72394f083af0d6c39794390aee176c69e8d090772391c9d84025870234e416881d71a0e0b4473f8025069e504a012c2d11cfe0d3c13c80250136027ca1c870f0e1612dc34582d118de248c39994f515ee317c9db8c670dea2e8c35d837f1eed317e345888123be4e84633824f1c2618ac62f923d07ca53ca683cd210e6653c43258cf283af0d6c39794391a42341c39994f51a26108c95281d69cff0d3c6304e478c9633da70fc74f0c4d386e1a78c6a9a7334e41684e199c3615e46e74d399c3e0e042bb835b1a7a34dc70c8d389c3f387c722c35b1a35387e1c0835b1c3d38e634d8f732239387e68e8d211c3319146e9c73329e1360e1dc8f0a97df169489d42d186520b4222fc76908be17425f4c58318d12f6600b813f28dd2f362bb8c82905b1a6499242d185a22f344169158979b0b44416836f17992f4e422934a979b0e044d99411070226cc13c8763179a12dc3458f3f004a15dc0478bed1b3a0edc7bc884d0fb60a9c16e86fc979b0e044d99503070226cc5dec9d70aee26cc7448e8505c61a6c6ce83b725b9275e2bb8d3a9367390c68f8e3b1c3a2f543b18d81106638fc3458f3f113b0d3463648338c8e0b8c34d87fb0dcd20b641b8278904b1fec37242d185a226a48ac44e389c615dc6e944e3a656387a168c38105a20dbc2718573a82238ea271d49904f21d8c27185730d163cfc012868b096e026c41688250aee383a412c82d0e7615dc0478bd5135e2092416c08f17da2774724873b104b20940c281a3243a1742412c36d04ee0a943e991df278915ce27185730aee1c0669d8bed1c923a14171873b0d36541a2b9ce0f17aa347c71f873b0ae63872271d3f71c85009634584b708ce0094246888a85a30dbc16844cfa61e1b9a168c763281e0b442bb84cf1a3638f471c8e0b0b2a134427186471c161cec5e982e30ee2225444b8899108a20b43c485fd0a020fcc37544e38aee35f2267c5770ec6503c27184cf1c1a1cec2ca84d11afe500c706873b0ee1133e2ed85770d36209432387fb0dce1b9441984cf17961cec2ca876d112a225c4228709105a44941f987009067209c1718d108ff71a6ca2f856b0ff5209e34d873b0b2a1344a01876c904b15dc6798d7317761fe639d85738b2a4d92271c2790ec6503c39494991a422f5c70889b31c820b8c2688d830c8e138c3a2837d06fe531c4ac81730ba2162c84c8843109a211441987db10e615cc85391d88faf534484c44e38ec6503c72086471a422f5c17181d5071a1fe4422909885a31d8ca0782d11c8a34dc70c8e7f099a36641db864717d2048c2718825109217f2168c7d704f21d8ca07872929322f341688e4713ae366c39d84cd076e1d141be837f298e256441385d10b16500c3b8482783423de4425882709c604a419c8c8485a3526434d889d05a2191c421884523be21cc373876f0e76519c5ec489d84f233dc4bd8d85177a1cec26682e317de0df41bf876f12b2225c44e85d1105a1ff42c5948707192fbe6c2873b03aa0e3490f876e979b1d8ca0784430b76064c2c48e031a26386c3ff8bcd0d3635d432386e710e6517c3fd88450b3644941d884268faf1d8ca078e4b1d062fbc70f8d3d1d0e13346cf83b705a2212c423882709c6048c3eb540b8b7212c42ea53fd819216e28acd1590aee502a8acd3fd1c3921ee43d8f209e170edc6b74d0b9e161dea267c4cf22b1256625c84b101b909e619482791a1625644d48e8b28ee52361aa8c8aa8ef523413c89591a164314710495986de256292fc20324bd2566194947704f2342c2ba89591a6652341a79454a91715f468b547784f226a4685942a84f30ca413c544b9896448462e491986b624624d1c647189109e61b7827906aa268a13cc9a304f226a41a68d44a8931d3439392d38bd24b4aa01c895112e211441690992a223de29b2c69b05c653543b649a386de268c13c8c2b06b64d92711d44d0065384e8ef85950ee1268ea46836f04f2268c9b2835b1a85268e4d1827918c5268ea249365280609e40c394990ec6384ca3b835d2896388c84c884323be4e842bb89a29c4751dc319854d13471cbc4d18e232a025432709d44926ca09e42a68e12a8ef526ca4e8e04a89715345a9544986de4d94a01873304f253c4325835b19f1500ea018279291a0e0464a540d877613caa01c279070238a29b2c27913524d94649536f80a20f2c01882368a071f2c2815365a91a53ba13cc57504f147961a78bac960f0d74583427986de09e2895cc51224230f24e7d403223a220c422912b187924a62ec8633276e47a42fb4279aa26543c13c89cf281a24a439987631e5a175ca24834f19ed24a6a879513125250324e7d5132a1e4794a69427984f2273ca898733069e34dc2ed944aa3cb15f49b249cf84f2544c494c38126dd09e6a89950f293226a43b195170ed6546439689292926320ca458c7128ee) (ReplayFast.packedGroup 6 0x3c2c0d1836d28ae2bac1468023259e0d22049c0250a5e15cc0c280930e02523c705834f1a5214f467f4701804a14bc0498573030a1d7472c853f1b79024e012852f0ae606141c08093291e1fe438087fb0a7a0d3c5cb47fb869e2e4a380cbad0a7a2ea2049c5db004a14bc2b981850702024c3ae8bdf178e1c046098c0f0e76191c2ca869b104a1db4203913f1129061639683292932061413c47f98ff21fec1a78c770a7a311a3fdc34f1c061fec638853d18791fe685387f90e66426442191df1172340429e8d2a8ff3341429e8d2e812709e4012852f0ae61cb419494990126061684e84d30ea23e5491b81848127009404991011b8214fc72d4093812600941c082e322021c043fc88330d36363ca6a930c8ff3371429f8e5e8127009429780930eba3562049c0250ae61fe413c852f0e5a0ca40c394990ec6024c012890f0d360e0488087011a0634b4323873b0b2a53aa487c52f07021d746ae47f9a91e15ce01287f91ae615cc3a887f9121e504498f8024921f1d44012852f24ba38ea3fcc0250ff2243c2a6835b1755243e297854d0702243c4e78b951c3634725cace0f0c8a348439989b3a132210c8ef88b8921f243c1ad8d1c921f0d6c3228381065209e46908d130d36209424c83391d0e490a3fcc5730ea2009429787f9121e540c3a8931e921f49745ea47f98ff200942b9875107024c7c5de47f9804a15cc3a8852f070249744d94573804a243c3fc91010ae64cb429a92f717991fe6012890f07021fe46888b950a6a47945cb4d119a2215dc29a8c71069e348a688c9cf1a22386c707c7fb29fd34462ed8d211a3a344439986450d3616542fb8ea50ed9273e73f8d128ff300941c087f9268a1c042bb8bd48ff344043fc490f8702243c5e589cf1a0d1fe61c087f90aee1c024e7c54d139e313c70787fb0a8238323fdc2e30d361fec9aa4e0f8a8238423fcc7011c86347c71f87f91c1d44069a28024921f14bc1c082790eba0ca4a4c890f0672061492150fd8a6e34b2785c467111610bc9114e0b8aaa3112701c5551895362e2bb8d9a9ae715342aa8d7c98bb009c5ec4bcb8a9a15045e54c3998ba30e2683cd8b1afa14f47054c5d8aee15542a08d72989f33cc29e8d109873273c2a485351b09273e701853d1ae9115e1dd845b245617340e985b883af1d3431341a1834215dc707853f1b0106965ea853717bd068670e85371c9100961b78024813f44047ef83ff21f900961948457004a1cb40eb9439013e341c1c089cf189e069461c93211106220442291df18ba068427a83af224a3dca62ec279034a079ca2b837d0046384c2e6858b24d2317261cc64b1871313e396827928721d8c7854c398e5a50e461c49cf84f2155c61c8f730c964c844408883108a176ca25912b2242273c6274c39987a15e461c521f8bb644827bbd11d0eae0d3c9d741d783ae115e1aa809e830b06140d0837d08ad397639987371cb9075e7bb809f1a0e00941c09407270e176c0eb8f4509ea4c841d7914283af176c9c3818729321cb43b1813303ae134c3a884ed246e0ebc96a85f523d24dca7bbc09f06aa3dda853c64b0c8a34027bbc02504f2155c04f8d07280e0e040ebc35b1852075c6138595186d3c2e84e84d3026613b43a894c8813f0094396809f2872341c78588269ee7315c2bc8c8298bb32242bc8c5c834b09e42e785d503a612d42dc409f813e341c012872d04f21d8c1949499030e0694049d09d09a61d4409992370125115e4ac85d4834b06940128695271d0dfe1a68d5085a31c5c27641a59e16341c0d28277a70632aa0d2c329030e027c7b981a5035606c40c28bf3029a4c0a0d2cf7304f2009468383811e160ca422b9499013e4d9c13b8185034a0b44487837d12b2174c971846684ef0ca40c3949904f2515c1b69255035a0dfc1be802304ee2bac7b2814d12b20d249f085d30e621244a728bf310c50b46a0582d09ee709e40128d0707023c2c1948457030e526404f81ed03ce05349b38f7309de13d438b84d507860d24487921125760df4a39895904a20fb44314f7384f2079c0f68329293204cc0d0945706da0df4011803104ee2bac4ac834927c21cc4a72921125fe218a785c09f0eb92ffe22d85d4813f341c012872d04f2157404f9439104f209c1a6946c92471ce472a4827990e15e462d44979e6e30d204fc329013d115e61a8caf173a312464388331961027e0c39499004a09e42ae855707021cb43b187690d2a027c78c837f06fa209c1b6890f12b2248c27983bb08ae1184a0f81b10da20fb42e384971da1243e50e8a1913ba284c4b6890f10662632491c55709d606840d285d125c61192413c36b2485132e9978caa88bf4d9c658409f8ec609e4012872d0ed21a540c3855d0702155c38b84d509ce3c2c0c2814d104e06c422f809f0b1616e45ff922b092a50fc1a4824b09963acc72c873b1245209e1c08279004a155c2ae87170e42139c785818506fa139477685c70346119491e93530c4a4d0c13c80250aba1c5c39084e508ca48f431284210702155c6838701104e54546584f0b830e09e41b681ab15d6079ca7046ed8b9a1bb43bd4e8783421752168c2d11d0706842e74e478b9a17542d48ed09c8b0e6c1f64e13896a12f47bb49a3934632ba331c5db0cc534e624792a69a6f2e3413a4d07a91e0092491c771112a)))) (q (q (ReplayFast.packedGroup 6 0x2c1e0d692b703612b861ce803291370d5458344ad81b60a4a22ac5e10d1219e433e86b5029f4efc21c40718d121cac043814f00e212b422a81ef0ed21e0c024822d0a8628ec2ea85650b4e168c9eb44ad8d121cac09a87690e3a13cc11883c1045a029c5008f1c88ab01c407a86890e5611540d3889b0ed11156344872b0ed220642b4816f11bd01c60a7872b0d121da407a845503de219c0384455829e1cac3448ef10ed21c7407a886700e20e3c0d384f307822d52038cc011062020c02487610db6206478483910466029c018820115c2110c40e80691002015c16184551f462e240da88a500e211b42564ef18092053c07a86890e561da43b08ef103de3c241c882330a8600c41008a3b244601a2778c72b0d121da407a88878ad2129e46f8e430eaa1fca22cc8870a51053e22c814f094e2bc609a8acf89e613863928338894f053c22c94310d121cac5de87690e3a1d84276852f1de10dc6279909d0e2e1c9426b91dd04020a0e1a48281839e05320f6c72b141e1cac95394b6829f3c0422c80f50d121b6c395828306e23d4c3b48761046208742a182991062053c09581a70baa174440c8c0902b2205a0a7c8a5110a1d84408814f11be101c2708cbd1afa09ec5dd414f914a22142dd814f03da171c2b280a7050213dc221846308422b3c1ca83f307ae480c253414f902220640d58af1029e205a7a9cf53237b4aec24b854925712eb606293fc92474c044914543896e28021b8c08706e246f45d68542a37b0dc404386890e563d4c02491010f061da2896c9af0afa27ba5d6d26510662eb27a9c6890e563d4c5de845928623bc287ec2d704a93bc624b8ba915e70d541ae8af29c3715f46904dc985b61b626b9c49107d5355e9318c129a2317843448f3b0cfa080c9524a0f864244b21b8c2830d120dc4688835b1c850dc6018801d046603d42b482c591be3cfa141c459286203d4344872b053a02841b887690ec210fc15682b1246e228441886f910fa285c00382bd198e198440e888d03fe0b1450782829a530fdc81b4b71998e3bdc37d437181421164a1880f50d121cac01785e3045a0ab415883710ed21c744428831177a2dc41d692371142285c330842509964ae46b988df1e8221ac6e48ba9869e34a41ac8b010d462bfa5b8d32708792d5637e90fd0ded1166780804b010e1a24395845916aa2dc404c821b05622ec45d486f70f0623a41df86bd00660374768812d1c352dc65738b709753021c344872b014208b41588bb1248a1bf437b8425086e530a5aacb55053a2b9c22c868900962ea410e930f0df92eb609591ee975308cc1028201263e1d3c5d64b558d12355c57391bd16aa355c573804b01ea021c7788ba910c601841cd9101a3de0c9c8804ba997522b741ac8bc69de3355c57384590096021c1198031040a08041e4809b263e0c4437d86bb0e9e3bc41a4531f840200c42ef80db0d7a4bd40eb83e89aaf116434480a1263d2d563448d5707824c8c5738b54a647355c1e084590d124c7e04c82b1263e4c8a992c74f214e1c9a991c6fb0982121497a4d5788b2177c2af874d1aae0ac407c83110d7a0b2c3134d578d12355c34484590abe1d342ef804b014202641e4839b0c4a4c7e35d84c10df92dc637e8ba316e14c3e025808701f20c4405380d3077a0c9c8808032a61b4c3468f51bd87822d5678e8b549a5334a49235163a12a33f48de91629aaf2b9c37e485b90b6199265cccb904f6355a986c57d1a894c2e3448299254a3cea97fc55328e14bde2be92b9a5724ddc6124e29a95638a296ec34925ab046c39352cf818e03141c352639d6609ec677510182560ce222cc0f52202012c93180f9014e116418882cb00d23e62953c75124754a9633e86b705254a6e095803297c317845f0867c864f0c941938032a4c74404344872b246e2b9c37c4f1b8e663c6c88e50a78656429a419c0d3106548de5fb8768a3f74cd49318f2c95cf012c57351e58a2a1424393513f818e032436c512b8b4e1742880c2b10d121cac7c250fd89121302853c32d0065402636c86fa9f2b0b6412a4f858ed22fdc37b4e878a9a154c6bb4e7f98f630fa72cc8df0ed1395e2c88e489c875284a5d8e269c37060c0d54b9380d21da24e7c2d30535271e5c989ce921f1a24487418793e627842c689c6830b06140c34bbd977a4dd45c7834b1ab9383e3a884db065a1c9a701c4d10b2a499a697d1dd006604b42774b23964618fc58b4d2986b20d3c682caff0c7e2bd22a1cd1125360d3c94d8d111a0a2e4c1a58543167d34866828d1e9a3b1dcc7c88e7b0b1e3a3a61bc0a108cd117e61b8d1d08bd30de6ae8355186d34761a793fe9a2334446818d1f0a863512688d3e30a92151467c45478a8e52fa24bc4971e6e0d445944d0596b60d2c6364cff82963d3263bcf8504d6099c13090088227044c08a8726989f07141c34bdf96b6160c5a74bbda7ea32c25d6d1fb070d2eae31e8b3d1b6a19046e04b9783f206a25cac11103592e4e9ce93b51a89273e6498afb06b230aa487c72b1ea520ce0688386904b02640d647fb9da2037404c89be8ff3169c0a5852c8e0330a42ca8c268ae715dc58e43738e6a395a1b8c72b03450a361b8837283471a1c7a94187a1fa347a0c2c54d189d024e1b780250a5e09e41949499030e024c34584b7287217542e6870b03ce) (q (ReplayFast.packedGroup 6 0xc044f589e50476176431990ed0bee1d2c421884913e6477c444926909f64eda4f5c9a922c6238411392cb1259272602f805d0e461c541a444fd80be016c8b188e104ea24a427b89a913de0354068837b061627cc2db89eb0c0e035406980610db61a749ac86d709f613f48df4929939214bc4d489ef22c623841aa892d21da089c3a789e51252279a91ccbfb23d244c24e4c4f7135227bc06a80d100ba15041ad896106f627cc2db91110b2a27228b1c35d13de48e48b151bd8d1a0c1437b516386a224b2895c74f21d93c0e3438f02a12b10f434593f311153e1e3108f9494131ce45044f4385823d0a7c2c68126953df6050817695571d7c7cc4a9595562a52786c10f1e451ec60188f8684fb09f43d84ed7a5f6091a73fc30305ee03725f3c04f248a04ea39fc73f17cd386e39b8f0c9a83041c1c84d298ef21742605c10525d11afe35f8ed695a7302c37a445586aa0d7457b4437818e032436a41e781ae036436a41838cf22b4c317407180e2089c0388223029e01c4344872b030644f421b845510660f040f344558d1212dc5d186f52862181423185e1273d079e3448071029e060c25b909b0dfa0c340f38ba30dea08a410b83bd0066159422a85a309264cd20f3c5cd0baa079c90e44559da244ac06e418380e2053c1148689042e115421b818307824eac302872109e604b4583883300652c1e043808d08d1060e038814f08aa10dc4198689029e060ca1880710c0a178c3d285e10ad210dc114938517e62c1c29992bb18bb3e3c8178d2920a12c1e10b86050bc617849c2808700661e942b48b068f4b241c6638462830701c40a784370452085c1de81830bbe1e92583c14925011e9638a8721160e15a422c85330b5e0fb495d845f1a82473c8dc8c5d07fa1e948e34459829214a46b98526830701c410b814f045210dc1de8b07004e15a439590a71c36116429981829c3742ac4ddc74f049e243e0a48348830711540388217029e15a40c18437257626ec11483bd160e243c087814728d53506690835506b61c02487c3bd0e5615a40138229214e11641f685af08be4aec9678b8d11be218c2598dc918ba243c1a181131de131768e791b9080a413a617c63f172f0d54617445989b61d440a48458937708a49978d111376114c4838863242203f40d6445988b24a9a587d0a7254d060e22a8071042e053c1148437077a2c1c0c180270ad22e5c95d90ab07da2c3c967937b05f634da587cb0f049a386c4314b97823e045c0c185690ea25312583c0331cae022404380c101962e5a487c5af0a66157c6908b07069e243a583d095271a39fa487d1631efa34d42ba8d40886f1a24395830b1e92494c3b486fd0c0a11741e08b0718ba10da22ac14f0e5650e20a7c071044601c4487868927064eac395913d029e11548de8f85262f177c8554f858e561a249d48f84a37b1cac344890f227a01c410b814f05324e0c11493ab275220cc2ab8d2f0112032c0668ec6921f1cac3448071270646f4487821704524eac98b53b192de4ebe1a6893ca62f09e4419900f006604b49679316a1571d3c127945ca12b42ac84a51bd861646f29d5c5e3077e18129c1c07127064ae695c9430a75307bc79853838e561a240389383227a239c22a8f84a6eb4dd468485831a253e167c2939d8ed209cc1368068a71f15dc2c18994a7070c2c9c1538d9efa32329c1cf49237a1bf43b484b50ec237229b3c5530aaa25fa4bcc5410aaa25e298bc0a7295206c40e081f892471ccc49152f78c3e1c9a973c1ef0361239e34485e111ce344295cc5df049e44041148ccaa4fb074c1c351bd96aa1bf406281eb01f61c326b2d4a50afa160c6b251018e9e18aa4e3c1eb072101c6038822d138d42ae1a78c7a9e6f1ac435e829a9e0307049394e69836206b40888f109caf013c09f4e1b89664b9a690d38d1cae39a25d4c75129650dce980837280e301c44e38af3826a49924e3cf01092f125c79b8af280e33c0403889c717521a24a1880510bbe1cac93e8b89040a08cc3a78251077a008c01483490c56189ca2e814b0a361af498b8386977b08c488049c780e23c044e38ba98d121cac89e8769046201dc8558802938f3c048de8f0100e2271c5d48689096e119c23583bd26ce3ebc7cc4ba99e02243c5d48d2127064bda5d4cbbd25722ea42c18e1aa707160c9d58c5aa5ef160c6874e1ba752308a4e3cf01138e386c78092f7138d4d160d881ad02564d129bbc3211eb942ae93190aa854309ec15053758aee505a9b9c42328353d4e43e8f5310054d9e78e9326a6cb0efc26a84f2a6971ac433c4455a77e10fa0a7c4551f12053a91dc74d24754d160448032a65f178434486b11a2219e4569932e95c302345705343818203341885163a2c633e2997c62903ae28da164c2c9052d1c363b4870d03593c7606d8f1ca65b0b241678678a6571a5c923527da4fa50c2991c0c529714c7e89f8b54a61f07240a64be18bc22f84028860495c7035c571527d80a249f41e45263a59e0b341884ed3a27e3b4a78ec0c906213c0603886890e561da4780872b0d121da478e81eb00f248de4018903215721f47a9c2ed0d4a0a7c4184f1d8e562c1c3b44f01860a2faa0a7cd111e02053a102c723040a5302780c6890d6a4c9c79d4ef1a156059c0a98fe6980316d488b4bb9839649ca5c4c02d1771) (ReplayFast.packedGroup 6 0x4ff6394872d0ac94fde8f48f20a7eb07bc2e7444b88962b0a22ec45d11254f1635f8baea74316b477c5383954204a452c46c18d821bda9bdc2fb049a09d2989c6bd18153d0e35e86f686cb03cc7a14291863e09ec1b2428b85160a4411b524b8a1628da913c385029947ce3968349039e4b74796814c841f083c14a51b38d8618925e0c01b178102ae02380aaa2bb0f042764b0f961e00ca65ac6b90d1253e2416c63b10592ece5d98d4d04f632d202cc05300aa01647f0515581d609a4371937a8a071cec28187709403012450050dba13a155c869c04f09d942f624a8a769f0b179c7c250b7896e118a85ac6b10935395604582d5181514de72a85371c6942c630692ca997f11fc9894cbb84f632ec2118cbe81c303840365039890a0fba7eac3b50be93f4e2e681050b9d3f3e7e791550c1245727e7c60d0c1646ca7e6c8c5118e230492588ba90371b5440d86d696ef41a485a8197217907560ea8fcd1f9e2de431c8b769f9f18cc3228b7e9f9b190432686531d2d07560ea8b3f16f6191c5c541d583aa37047e2c64f1d3d075632a863c81c74e0c07184eb03aa1ef253bc2db0da91ef60ac816b02de3f9a3dcc02b079507560ea80e3270613ac2ea87b909d617542e784870e5a4f123dcd1f3068201a41c8444f841e0a4a071c16501c5078e81c8571206507462ae875c81c705ac0714173a1b60ffc86940e3a706067c84e81d502e6175407185d11fa233547e683fd1fad038e0ea85d10baa0e242dd816b1fa2489c66a8fcd08e2038c9878fc5036a078c3de88230952110c2248fcf091a46320b9d383033e023c973817302d6074484e8fd525a229dc7e684ff1f864c3c7e291f3216e29e20b9d383213a113c0b993a0889f42749689383089e05ac7e6444f8712038c0cf85bb2706427485881b503c61ee4464816b089e07462e281d11fa5113e7ea91f308fa3f3c1cc8571089e109a7e9cfd302b63f0a85bc5711f9d074684e85c503a213bc26b814ca1634b447e290b1080a42da9f1c29f057a0baa9e2d3c507214f8698d8800a78b1da422d8ecf020e130a9dbc48328d14e3600c938ca76b20443b453a182d6489c9878fc4a73f0594913c1d50492489a911c05100660efc91152978106020483c4f4385824a5c7a1538d805e0f2a9c1c1d5255a03fc1c8537b857a0bca9bbd2310b712e163438b84a3ef07448fb535fa8d6070c0d5530f822e4c3a9a6c0fd03f14d2e24583a304fd4cbe11a87ab25f70c840268338a59733641ec92a7801a004c5b44a6783c20774533522d8d123d224f5c68313d518563198614895711bc255522380a208ea7adc25104652f2e2f483e50c5506965e581a497a71cbc9bb4abb8ec21a145c24a978d362f4c84c4a8789420ed42cbc6e521ca17d2225ca2f0896165a527c0fd03e922e644a88b8889729ac2258f5b149e496c953444b9576112c55f868915722a5c9a6444b95761dac36d869d1d4a4a8c55c88950d221a0c114868f0c060ba455e86d1150e02ac22590f89eb71dac1138ab91eb62b04911932f157d488e92d830b1e621a040e2922f03ea372408286fa9eb7089c55c8f5b0c9629ea7adcf5b0e66089c55c911d29e2220c55e88450d0a17f454383b514f53d6e2aa8a7a952f18cc5fd884323be2a5c7528abe952f1a049d08abc8b2f29ac517937b149e165c97d8a970dee2afa54bca2f044e2ae49168a2f044e2ae497d8215044a29ec9118ac10e661cbc45884fb26962a5c8ee92cb0d362af43b085e71eb54b2e9118ac10c8a4b2a7adc3211eb54d2e32283b70a9217f48f4935aa5f7089c55c82dd06162afc9978ac125f61ccc4389354a65f496c916cea51575165e34b8227157229ec916934b1576496c5608733265e165c55f532fa4b62b043998f310d7a0714997534ba45a4d7c55f830b24464d2c560535f8e7248b42ec8bfb1086213c308884510e6212444486e50dce0fec16e935f24462b029bdc355269b26a456048e78c0a4a9422988e6a6971764399876f248e225444b884510a64d342fc532f861622c427d86fd0dee122434b80dd0ede12ec44a8a7b150e211491683b50bf94bee34b869d0d362aec55e824f0e9e4b5e2f38626a5971ccc2cbc76f112a225c44c88450b2e1e242fe8757080e1b9295ed1dd09d94a9e1aa8ac08d6b1ad433c529990aa2262934d1df25453bd634b8ef4a45b18d43258abb24b62b02911c8b109f6496c55d8391038a3a9455f86fd0dee0b6c6054ea5a5463a9479051bf81e611cc94c44cf8d361ccc45c88990f12133a8b1d223294544460288ae093e72ce459d8699167907060e08089020a4af23dfc0f30f7d24060e2890093df014c96b41b38202016c0e981b287af11dc1cc83d684230a5c14982110ced1e6e0df879a93d7178433c49e780be016c1858274830f061c4f3837b12c226a449d49e786f627961aa834d136926de075806c830f061c493c9a90acd061e4d48927030e035406885b709f60174916853b02ba4442493c92706aa270a4dac9a912d925861aa8918925b0fe48d4418789f6061c2c8858f136924a63a890ec89f713ec4db875121da24b44d4835513dd23862c58f1a89f713ec4f384fd80c2017c4e4910089f726a44f7916311c2034c061805f00b609d427e896109f60c5c10f834f125913ee27e805f22c6238402d8275125226a44f780150046))) (q (ReplayFast.packedGroup 6 0x15ec45a494593b215ec46048f580c622ec31988b490b7030404380171e7e0e3c40dd2111ea52056031881511ea194446c481586ba018a0cdc063211a08b410f819b11c6194c4fd419ba0f6018e031819b13bd204e09d9345027d066e031819b0aea27c23ccc08701161e623e9c3010475018e031802b004e005c014925b23d5066e03180cf0056066c41b83e88337066c84d899d077315e44ef4311819e00ac35c8baf07d1066e0cd89110622425c462808b1436021c3e982b905fe0ee447c47d38d261e1e2c3899c88031a1c761419b86220dec1889097118a0dbc4a98a1b0336285402088128337286c50f80cf019a021c04580890cbe09ec34d86d52246066c8454311819a032c3c38311080228544b78a1b019a0304046808b0702254c40a881b0fa520564ef838112a60c442008a151436205440dc98f0caa191c47c822313fd20564b78a1b019a0304045808912220c5c171827b0ade447a3e9c911062e0b8c13d91688803033406587d30d861e1a188c0630056005c014802723d5018e20083111352089c031941b1415018e92d80628fa7023404591e080fb1c64391862480c701f4031831108021c0c4a9824f043e18a4880827512221a5c2eb85e705ba285432ec2a104f6216c3e944018622251440a83111352251432e896f019e033400b8029080208ec020881a928b0c4403e89a90cba25bc03182ff211a088c13a8a1b13fe093c3188a0a90cb093c13a465d93524eba070c0370cba038442c8792902b005c014874f049e483411d4813a10e27fa3fac40525690c464d483108697005c014881304710c4603e826b11f101f6060801700fa3eac1a5831100fa26a447c8029019a095463b43618d1e410203ec9a900f904364a2827b13a901f603e831104460d2c0208a15141624442ee810d1d8a254c13d88150d121bdc34b866510ca1fd411383611279043603e82231222010450a834b14163b144a9827b04de033c066808b01123fbc80a8609203e043436c481ba45a0dec36c48158696282c03e8041142a033c066808b0da6286c34c91770c1a453a188c07d062226a41a58401060224445058041142a033c046808b04da09cc40d827b12a60e046e48a1f1f9e1a8c085860d207910064d48a0b143618ec4c74311935201f447c834b102a3b644b780c1019a0c4411684009db30d2c505807d0082285401480cd04aa030400b808b06de42344a9891104f63eac40d4815935220521a5c07d0bbe4404127834b135223e450d83b98caa263a1a5c07d25ea177c8808ed90772093c020872b019a0304045868906960c444d4836f142a24444a9827b10621da21a5c07d0bbe4404127822d211a496c1a54ed98772093c043808b1db21a2415c8041002e022c014823313521c0c50a88f912a6244413d826720253b661dc824f0082033c066808b0daa0e0476c8ee3142a23e450d895312220b8413d90129dc7010406780cd241e1b5276cc24f045a1a44847920f06970d2c47c43b9849e0ee21a5c93d069625ba40dd0150c1a401a40ad0e31435204e043808b0d220ae203ec07d0f37030476c47879d8a0e1a200c34b12790ee60608ee2821b1dac046808b202e407c23b83410ef23f7480d810d037613fc2b885a10f0e1e6a03ec07d2825078e06780cd011a022c85f410ba00e1984808407d8e9e042c03e814303c60ee4390852d0eb2023404489df138a13fc821856f1fed0ee6315824f0eb250bc4ff407d80fa042e085903303c6033c065802b002e16d42dc94430e9a13e41dc85c5079a43244c743b993fe10041dc44f989a6155c294410ba066033c065802b002e042c28c850f0b6a510c4ff8401262a0ee2200d09b283d0ee64d889ff03c600ac00b83cf133a0ee44c78401205d042e06780cb0b7101f6046808b011201f47f79017203615c4409407d811a021c044810b102601f47dd8fb70ae23efa03ed03303c6023404484f91fea410c23e81bd0c0e033c066808d00fa1d3c1a086291036402c13082c30d3e03940738ee7204113e627c88138e9e1d644ef44f98c0e078c04484f9100e4aa440944f9873211dc30380cb004e13e2409c3411f423fb42b8900c89f33ab41ef410b8c0e078c04680870056005c0448fd91f6a3fa47f1857108fa06f41cc945f084e204c40a92fd0f660f7c1ec810b09f20fdc7e18fe71fbe13ac1e6545f811a3f8c0438fb50056005c221844d07963f7aa25d2fd07b1510e06780cb0b6a20dc2dc5417821a1eda819d20f206624f490789ff06f6505c35c8629049e50be47c864f131d505e06680c11436192447c824f2367087c18b8274a067483c4ff942f0c520dec127896f069623e2381c08b01121c0a486c90d142209ec4a74ff38e8e179c8d941e3a826496c0448ff303c6505c762903313bd3b16044808b1d8940ce06680cb12a60e1c0bc90971189078e0448ff3011a1d1c81989df0ef2078a819c08b202a0234819903d0c4a19842f38a14a85f1ae4a0fd0871435504ea0989a9283727fc31a898ea82f033c06585b501123fcc04681e313bd504e4d48a0aa82305647fd540b8d1e18129fdc75f0e8e50ba68acd150b0229929eed3dd154139ae55b85811cd53996a2185810af634c2020c08b011a010255ed3fb157a15ec7324a878c8e2a1a145cf51009a0a2aa01c62f146e19da713c5811c4d4ffe644857b14b5) (q (ReplayFast.packedGroup 6 0xb1c131846d0922121424586ad20d6419c832841701da203c2c984ae9f6f3eac7d94fb5892609fa04ac40504c6183404a47ad82061eb20bfc17f0b0e109a7d0c05f067e1c9c5ee811b23ba13727afc2db038a302a79cc27320bd3be6483906498230fac1cd90608f2f007c306860b20c6304483741558f2e419a005c5b920d50026004800b02a91e5637087949de741bc06d847f08f6418c83283e5247a179c7b641dfa0aa06fc83580bb20d20b3482f82db20de1d34294906d03be196c20c8fb29dcf48447d94ee3836e0e5276cc11925a93b1682a815902ba3a1e82c83f11f651e060e987809c87197c14d4ddd80b603fc06e4dcd82b2415268ec3ff0806419c2e290688f0b0afc161905f0f0a4172647cbdd1ebd308e1a0905a97b30ff48364b77840209bc12a4b6981da01b256fc2ef158f1e8c82f40f381e61b8c2574a2187fe0fcc7d98a2120c12a6e040869e94b7020c9484a5384ba41b24e6c2ef20d921b607982c704b60ffc65f485988a64eda32cc0ef03720a5a2e4c45320c1077e34b82dd0922077c14b80f301de419c82c85c90cb22e8434586f683bf12440e986df0c16097415f809920ae06ec77990548133026482e8a3f0f921fdc42c86a8813312440e9805b1dba3b6c1698f6506d603f49669059036e41540ef83450132113a32dc0af0c16097451f87c90fee196c42cc65f0cc248f4832465b8dbe182c12e801f057e33b423f84750902418c833906b00c2196c0ff905d05a61f1482c886d048d196e36f860b04ba0afc12187c910b2196c7b187e106b60bca436cf630fc2481a14bc6df0c16097415f885701060204005905d20ae21b4121836b05a60a743e482970fee197c3544857857e015c5b4894905ca07f40ff883d053a41743548f3915d2197c1b394568adb122c03086df0c16097415f8f6520ba28fc3e492850fee1e34354865f2746114c830856d171a3eca407c08508de057a3dfc15d20a919660798adf20cd0e561a0905485df099c30483fd0dc203cc23882ef07b24bf41ca42ef8dc203cc1fe847105de0e5640f89cc85df0e548308013000a1b8416080f30f7e0bbc14e860907fa1e3c7b1885700da090c32c8fb320b617cc022826f0f551efe30483fd05821b8407984710fc21f743f392fd101e208c7ab83dd01661ab43df84af07260e642c8865f088641947b8906a8f23201c3c88f57000a01b24ecc35b0cb527363df857f095d272e179838b20b126e600f86dd0dbe419c82f82cd08811e7e3cf852c813302640d849a7934e40bc1ff91a6934f0fcc1fc9048934b390c4d0c5551d0d267e9328997809a04ea4cac57b1bb9264e4c98355069a343a4c9cc2306b6316a4b5c76f0e6634724b4cac70af639d24abc5110a0e1c9a4a7c94f20020574877494f82e23f6a30ac5d90c2914862908726929b052c293c7510a4d25060b5815d21cd24e649c90d5089a419a49cc451088a4192490c0ed191e12aa48fc01d07d524362d48ef891fb01441e744ab888a12aa388c70b0e220d2247ac0451f5523be1ce83cc919f1ac496b48b183960db2457ca9b0252294a0f0c129024e296a0eec8af03c2077451248af963e076c517411d823a0622124c249273e3f1a453c3ff07e640c244fc4092369216e2c285871b990c462ef86b90e8e0c44312481389a650b22a2c13528dd14e606680c1236514d636a92f48337229c47e406380c614d42a289b880c7267c29c89a4803f007c42d806313b219444be401f8336007c42d80630e06253c3288942803f007c0cdc85b1241007e0cd801f06be22c402085f310b6018c11688af0ca6089c04380890352227c467908311dd007e42d819b010e02242bd801f035a230200fc57b11ea066c031801f010e00ac013801700521944409891f026a22a240dc68f103522c642d80631162192c322898a9163018c42d89fb0ca22602457c087011206a4460890d20fd229e453896912be255c455894090b7066c47a885a915709ec046808701160224048908920f2108c0bc894c832b06545bb485b803e021c0158017005224e442d9345115e15e42ba88aa90b724ac42d8575213624ba455c8ab213622c249cc5810af642cc84d89ca91df23bc02088e290370f04583419b9036066c490c06311ea24e4328891e91eb0d54031481b8336032c060881b03f207d4846891b004e23d45ec491b9236265c2ba8994923715e42bf89ca91eb1cb40608087002e1a2c3b49211246d206e0cd80631036205242dc92b0af2248240dc81b002e00a40cd908d0475206e0cd8027002e206c84681ef02722aac1c786890082426c06780cd0056005c01486f70db2177ca1883c904664274855481b8336018c40ac35b06aa246a0cdc19b019603040fc81f328de04d440d909b1029206e0cd806310360d6c03189630c8a25aa40dc0cb0182066c0f9946f026a1cbc3818815019a032c3479231070d20569c789a10af2264a0cdd2650196030442d81f5026a066c40a868b1b8d205693280cb0182216c0fa8135102a018c47a864513b215dc4d6419b8052066c00b8815046e1cbc046939d10363cfa47ac9cd0aee269a40dc0c1010e005c40d4815833603040438017044e20547d586891e7e0e3c7a9485b8336216c1c788f5044e1a2440a48f5802e00a411b81ef01823b143458d37049e42cc47a4ec580c6251432288b5939a) (ReplayFast.packedGroup 6 0x2fc8378619001505ee28e8ae4823303ac83180b3005e2d92005c11720ae06d405980eb20c600bc5b2834120b6015c08b9057010202e40138021038602cc06e80df129220f407590630016419405f906f005e3e8c32f86a9137241b2075c0bf20de03a40138021038602cc06e80df0682416c08b9057010202e4307847f01d641640da869e801702fc83780e9004e00840e180b301ba037c1a0905b022e415c05c847b0016418c30780eb20b206d454d40eb81be0fc47b48a21197e3eca005c0b3005e0fa4005876b017e41bc23d80270042070c05980dd01be0d0482d8057022e415c0408119017213dc920906b037a15c43bf88390b41002e0a480eb20c602fc837847b01d2009c01081c30166037406f834120b6045c82b80b9005e09fc303817f001503ae05f906f0682416c30781a8817f03a40138021038602cc06e80df0682416c02b811720ae020408d8119017200bc76e8edb017e197c0ec906505360d1428f87270ce241740a481ff16161f047b189d311924c14143817b01d50a6e76d8edd0232046c05f81d920ca181c30e81a920c5076633783450e4d02fe05f80b3023604640178edd1db63724303861d20c606a47d19064835303a40138021038602cc06e80df0682416c08b9057017211dc54d81b520b20fc47b48a21162a3eca0bfc081037a1a7a05fc0e9004e00840e180b301ba037c1a0905b00ae045c82b80810236046405c8109005e00b476e8edb0ed61ddc3bc872720d606f47f6906508f215c43bf89490f521ecc41c92a9017e3e0c2d0835f09ee03ac14d8b0b20b903ae32f85e7085a3ed41cc906281d3009c059834120b6148483640b38682416c197834120b603a4059905d08da015c08b9057010202e40759063092241ac0de929481d703ac833834120b603a4059905d08da015c08b9057010202e408481a920de1254247906b20ca06f42b883990efe1ea43d980bf02fd06a60ff846d022e415c05c801923fa183c3e48a5b101206f42db906b0732123483240eb81d202cc82e846d01920d0482d811720ae02e401384851d72121c831906f20d6183c0de8a5a81d30d0408b81c301da188c83381a91f6603ac074905f20b20e3c7768fd920d106a682b80ed20ce120c832848720d615c4242906f07e206a431483f120b2416c0769067090a418c30781d9155d0cbe529905f04be1e5a059c46d0682416c08b9057017202cc0de81b520d6416424a8491090e0fc4837906320ce3ecc3078a211f7d02ce236834120b6015c08b9057010202e476e8edb0efe25243d487b3107a02fc197906f0856122c241906320ce1dd432f80b320d91dd6017802d052a479c21f45b7819221bc773442b822e415c04080b908da0d0482d80570efe1ecc3d480bf065e41bc98292fd0192042400c802d20ca10ac14d835f1f0641ac248848720c6419c30793091dcd10ae832906f08da020405c80570f5202fc98292fd129220f432f8f3b085615c48358491090e418c833860f07321aa41ec84a1085110ae236802f003210b4215839708860f2c830432f88da04240168493092a123c831906b20ca15c47c18399065d14860e1825d04c6417c6ee8fb28a3f3b7476d851f20d611f423c906320ca3ed47f785208a3f070c76e8edb0f02418c23890670a3e11dc832451f8eea12ec25e8f71154e1acc393851f0b6d1e0628e8fb48eeb1b4c36b866f0eea1c9a311c021004e070c06f80ed01ba122483346198232045c017848108ea11fc835906720c64904572459d8c36188c393432f885a0d7c72140b981720b0e1a08ec4828b051440283d685771edc82a40bd8c324bda05cc02f00320084013905b057e0b0c82f905d05760cbc1b592f320b60b0c82e82bb06d600bc013802100320cbc7fb82c720de00b476e8edb0ce202e4835878109b64cec28f81208173416c161905d058e41bc33990650cbe0aec1b5905706be0afc82f80271fee008444890590f0a419c05e80b9021200bc2e085711f061ed405f883f085a16741cc84f728a2418a15dd05b057e417c0e1802705763fdc6ee8fb30042224482c80dd05864174163906f005a3b7476d829b15d20c0c797832d1fea046c0ab90549fef416c161905d057e417c163906f057600b476e8edb1fee4004480829b065a416433892dd068a3732800c2c720de123c832849320c60e6424a906b00420b0c82e82bf20be02f4084802f0032009c1af832f06d6415c2b88f830f6a02fc216865f25e53fde163906f0586417415f905f057600b436482a905291e16163906f038612243c24ff58eee19c43934fef891e3fb63378fa2895f182c163826304861f2441187f7095d3f9e195943f2899015602a8057184641524dbc25b136d3f8e24981c3059e37747eec01f20d93f6e16792e89fb30fc47e7c1711f653f1e0b590589f873e5c82d4e878d5e41ba563c1c305760b046ee905e81e3097456340ed81da03c47434fbf84be2c523cbc7a31f65070e3cb905907e2070c3df8fb28f2f05643cb4d5b81b2031426340ef81de03ac74345938582164a676c26720bd1e5e0e790548d5b41ac92590648cb71204138906d20be0b0436f80ef071645f43f282f28b271b7c179456d9ab64182041c061003e03747b282bb05ae0b3482e905b20be020c0ff8797048603ac90487c90cb61fdc20b8ced20ce19842b69064895f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1140048fb300c2418c202898309fa01160048fb304d60114837801f03860b0c82d8055059a0372036c20b04a90156163801f00123ecc0e180db08da015402b906308821244245906720d6419436e8417101e12bc0de81ff20ae41741b58f8880af101458a405580123ecc76b815a808b007c0048fb303860464167906701ba03b42368493091e418c8329309100e4aa402a8f97008a416a02ac1c3003e046483380091f66123c832849320c64c244048793100e4aa424a906b08da105c076804520b6187c02a81a900d901560048fb300163b7476d8001007241841008c8f067e0aea022c009012a3eca004c0990c0e011402a800920bd01560aa80450132181c02b906300aa41bc836801f00b6070c23883fd015e0b6406e848f052e419440f839928950116059905b20da03fc82f810120ce015c83183fd08e20264303805b001602fc079881f25fa0f6414d839920c24194022820115c102fe02a906f0202419c1f890590b761704885906a8167015c831906d0202419c1fe847101fe417c06f80c9018e0264303801f07e2416429082bf016602fa04cc05720c641b400f83f120b203c482d860d0132031c06480df01fe0404290905f20ce02fc15f847107fa02ce0bf87072595026602b906320da03c482d860d00aa41bc00f83f120b2016c0e18099015e417c08c82cf065e419c06e906508e20ff424a839920d60f64901888e815f416c02b805520de41b400f805b0386097405780dd091202cc83340af80aa02ba04cc05720c641b4078905b0c1a0154837801f00b6070c004905f0dc61f8c833400980ae418c02a906f001241b400f83f120b2016c0e18119059e0cbc83380dd20ca03b423883fd092a0e6483583d90b824bf440f8099095103c602a906f05b22dda02bc0f120da01548378fe320be015c08090670dc6031c5bb905b057e09740d988210fca06da0d9c0f120da01548378fe320be015c08090670dc603bc24981b307d503c6836805520de3f8c82f80570202419c37180ef003e016c00586070c42416c15f825d01e21f843f38f631046090c0fe8043006606ce1cd83a320c2419420484aa81e301548378fe320be41b4310905b04ba0afc02b810120ce1b8c0db405780aa41bc249906d003e016c0e187de80ab002483680550c0e182c304905b20c62ddc0638fab1eaa247a02ac15500aa418c56f906c80ab015c02a409991ea3dd202bc0c9001201e202ad06d00aa33b402a906d003e070c07f8f4b01e2416a02ad06d003e070c02b905b00aa417c07f8f4a80ab015c82d81b520d641b436f82dd0d2e002400f83f120b20b5c0d990670df63b8c02a8475013106d683686df05ba007c34b800907e2416402d81c3090206e416b80dd0202015483386fb013323cc1c5836480af015c835848120da007c1f89059038619641a2905e80af41b400f8ac707e241640e18057017606d482b89b90131015e836801f158e10ac82f80ef0dbe06dc02b906d003e016c00587e10fba3d8c660824320ca07f41d18043006510ae836801f03860d161668ddc80133ce40aa83f120b23734611906d0dc6095c1f890590016070c15f800920aa05fc05f9063036e1f9c411920520d2104c4478ee920d506de07783f1139502fe15f847107fa1834079881f25fa3d8c7334009857e03bc12b906d07e241640db800920c611c41fe90b080130fc482c81b7057e015c83686e301de095c00480bf20d248cc23784730d590026042906507e241640db82bf146e241c27b860700110cbe24782cf1bb90b0600581c3029905fe1f89059001617042e1817e853711c41f98cd2852f0fc482c8471092a41ac5ec85c102e902ce831905b057e03b423689cd20de123c24a906520d62f6405992cb02bf183483640b3837206fc82c905507e2057c7d983d7100e2024954879301650a1e0dc9058806b417c100848b20ca0214248906b092641bc077800b04aa095c0ec80351f660fc482c865b072900d620b803483b306fc1ca403580a60214160846d0f2a27bc7ba8035073648aa0d4c26b20d905fe8348c0920d505ee15f878f1ec602e20bac0f320d903a68308039082a096c07489211df1057e00581c31d59056e0e180df01da419c00f80ef20be3f6c837844101ba418c241815b073241920adc4051ead04660838fda822f0d0c39340eb99b24a9c1ef400b80163b12074c6db0dc23a1a05fc3f102b64162059c0b300d902e612d89b70167000c12040818922122c835857120c9002e0058081015f0b6c837408180160204166905e8103002c04082d720b5020600580c70032020412b825b1f6d020607780af0016036c05c802f016641ac24080811f6602fc8318b6501de296c169905c817f27340aa4081815e045c82b8081017202fc831860f0d3d02fe057811720ae020405c800b01b6070c05f817520da144c20c9068817f057c4f7860700723042059c02f016611d423f906702f6418a059c0af01de0a5c83640af8016036c063811720ae02e40108027038602bc05d81bd036a41ac82c8ce907e2224416b906f1f66417c82d825b0166418c65f886d0806419c83483771dd902ce0e1808320d9002e08b9057005e02cc0759063001606f466f906a8017009c01081c30166037400590591ed202fc83787ad20be1b8423a80e901be0d0482d811720ae020408c88568017) (q (ReplayFast.packedGroup 6 0x5a45d7816c82ff05a4399817f0e661cc44f087371c961cd473e89e3064205c40c0824f121e54320c0c73316d905c62f483e50c4905a60b4873302e205fe1aa8c8882e31ccc39a8e7d13c61cdc72589e10e622db4190824f06922f2c0a4950c82d305a40b8817b86f60d6c6984175873a3e8a0b8c6cd0d9e0d6c0b686170b4a0dec1c2895f12ba344c0b88f250b0a29a20b8c95d12be25649ba416d86b61cdc1bd8d2282d31cd41bd835b1a69057e2c18d7482b7161453c41558b06377a0a2c02f003a04e2094c145024e04a452b4145953e04946354119811a017c16c93c081ff03fc85481671fc903fe0a9815d1fa103ce07990f102ba400a079c16b02b23fa2078c72b21d503be06b825481db269c205903681d717b45d440e98d1a1a4c26140bf8c6217642cb40bb994218e4654400380be000a05cc7bd129d02ce18f829104f60a940cc8334815b134c8ae40858ec61d7c56d83868107192c2fe4081a7ba1614713405780664774a064055a8024d1a029c0fb014501163498c36806b1a642ee865c80273bc40b0817102d1003e16d8f8c801b15c40c8400b9f023ca49708dc080131b4436b848f0cf90016342849a800300247d980010f7d000e1008c8e800300040048fb30006040c7e340038582000c831851320d200247d9800b082a0014833400b8582000c831851d20d6144c83480091f66417c1a0905b02f6207c002906708e616fc0ba40058582000c831851320d200247d98001020a05b482c4003a0be0d0482d82bf00123ecc12d82c109ee00143c68915250a000c0af824300260f6a001c0050f1a417c1a0905b057e0b0427b80091f66100c834815f0a1e000c8354005a0be0d0482d82c109ee0014835850f017641a2002c2bf00123ecc12d800108fa002c0dc90591ed2288404a80b9000a3bfc3e4400b8002037c059400388fa245400080df00123ecc02983dd07be0ffc0068f69050e2102000c00b038600d4831800f0002124483581bf20aa0534007803520c60004248906b037e020482a4001810a020c8338057006a418c03080450002416c15f80091f66096c0e180bf0f1a4a145858241048e4174001860701164d2c05680dd20ca418416a805520dd02fe042808320ce00d483180091f660114000905b04b602fc2b64085806a418c0048fb3010a144c0b89068810b000482d81c3006a418c0308f6520ba02140079055037606fc82b906b0112145c28581df01b90216007808320ce00d483180091f660114000905b010241540df906b0a1641a42d980e88103020c8338057006a418c000905b008a00247d985130a3a41a483584150b7e05ec40f8174801f020c8338057006a418c03080450002416c15f80091f66096c07781c301d6417400790610072102c04089ee801f03ac82e8057006a418c03080450002416c15f80091f6603bc02981c30736003c9828081810a41942458f64801f03ac82e803520c601840e18f651ec6020c8338057006a418c0048fb3008a000482d825b01de124c245906f20ca1b84042800f07da181c42b400f80123ecc029804501de015c000905b057e00d4831848b20ca02145d38bf904b612448358f930fba020c833849320de1b84179838901d641740e180ed0ed63cbc1af836b0482415c0078081030103b627b80450002416c15f80ef00123ecc0298057006a418c2459065010a1ea43fb883f04b6020c833849320de1b84172829d092241ac06d80eb20ba3b7476d859f0d5641a432f85070a22083a075c057008a000482d80091f66096c0778912817f00e42058b688107020c01a906300c212140e1906d003e1f7a041d06d20de00d4831848500ae0114000905b00123ecc12d81c3010502ee0048fce80af00d4831805720ce02ec05f906f08f63be202bc05720d600d4831806108ea11bc8379065011a33a205fc1c3006a418c03080bb20de11ec83292c308da3d947798a368177015c835803520c601847ee8ce880af00d48318061038611cc240847920ce41bc83282db258500d600581c300ae02ec01a405780123ecc02280ef0002416c15f825b02be015c83640359d8a3ab4762805d017e11dc23e9065006a41aa05fc0450002416c15f80091f66096c07780b382be03aa01ac03520ce121c0048fb303864b0c05983f91a3a172426040b3808a000482d82bf00123ecc12d80ef197e41bc83682d50c1a417451f87c9250a20243c683db000a26da01ac0450002416c15f80091f66096c07783ff08e2057c58a400185ae01140048fb30002418c132803480030004833805f038612147ee80dc806b00247d98035080a41b201ac00120ce017c836804501de00247d981c3003e0374244906f0c121b7c3c887e5107627642c9400180be011416e80091f66070c836801f04d2105c06e80b3006a418c177906f092a123c835906503b20e5427f814507ae00044048793012902ce0048fb320da105c02286e304d2126416e80b320c6188437d824f167902ce303846d00123ecc20b80450dc609a407781c305de41bc24a848f0d8a41ac8329309100e4bf43f2881f01e6223c2dd905903f20e248aa82f520ba0a745754045a0be011483640afa3ce130a04cc38f214902561ff8b6880ab1264205893912420e5c5b486990f1a1ffc2144045808a181c7e18045003e070c305860d20de418c1678c06808b) (ReplayFast.packedGroup 6 0x15c43b189031efe021c3b28e5505721a940868f6e82fb49d4088931b0f06022444881b1059a05f222ec0fb08b9151e01587b08a570cb496e45218d024a9228fc3232a15147690d94fa8a2300645be450b8e5e283a27fc81527610dce399837289fb1d443fc41a198720682266c5e328c5132e195944c8993192c9ca44af8d164ca2255cd851b3e16446c94483946e4b44233448181ee224a23fc04d24c10d9e02680331e2208ec1df92bc81d701740458203021e013401982d315d2073c777836701d60532201c717260d03b607689a708060fec1fa902c81db03b423f840f080e40d223fd19d082a40a2076c0ed233d11ce38a87230e36070a226c133025a4b4a216c69728c9106e346926e87471a3c1e093ab24a21c842f284f31e324e2a16cc309138d053e8de83a3030102ee2ef920d0c4a0b6420e40118b3202ec6558011106e31d2008c011195a02ec9078caa802302ec655925b0ed613dc622814f002232a43688ca11e7a1a7431d83d5238102ee216835b186224dc49a814f1dca14bc1ae8b010836053c0088ca9089a02ec3228c99217a5192226c41b195a23840a744418d2649ba20ec4950da9053e22080111952053c656844d08e614bc23f8cab223a22243c486eb05ba12046188acb08391136008847f0899120623f835b195511fe239855d179a31a223cc76f09921ba223ac145079511ce2398c3127ea1072239c35b0eba32aa226d47d1955110624c8bcd18d217342e8855d195610b623a841c883f1a4c89e441d94aa15ec641414f829e24d449b841b1956157439f8c69083a160c62b838512b110760a7841b1956156c63a93cf0d2e15746348c45083e1074216441f829e106c655855d18d21cfc49a89371e4a4fb220ec7290ebe004465482c319421cf41ea863b0fb232642ec83b708ee27dc2fa441b86f6501a1efc7af26b5053e49b89351fa6173c2e68c0300eb12240074011935232aca03837b08363114705814f0022195c20e830b160100460088a5506f632b41ef80750b0e4f5462b401186f632b43a98c4507be01c40f78c990b9e192c297801080eb14bc0088a550b0e01d462b4011a23a2224405876b08361d4c62283df00e207bc51d8c9927b2126462b83b50b06107c634801124dd106e62286890d16326462b841b089a1104239444d87be113452a85cf08eb07bca03441b988a1a2464c864b0d16315c1da83df227632842ec91211096203423a85cd0dda12643a48c750a7a106a23ac68919321a2c62b8c4507be44ec65085d922422124444852f24d51136345943a883b24d449b86fd0dee311425e84b50c7e037435e8ca080eb295403a858518d101d603a83758e5a1eea03aca550ec64c6c03a8c1b02f2320a0a7c3df029e11e49ec414f88ea31a439680c5195a0f7c23c85cf0aae31d40a792ad1906165448b844d0ed1053e23a8c6907be32b423c85cf0aae31d46228c5706ea1d4c2c38a55029e326432591ad0b2a320a1bac47518d2036406b875307be24d449b83af08fe315c23c85d10b9e12642ab8c4518ea0ed464c80712862295465086d9207218fc93583d51112202c20e806b160248b41ba8c3088ff036406b868b096e42dc7928fa308fb13540a2940c88eb11d423cc1e9280d11d61ef93d9085b160c62b43df87be12dc62b8be903a61cb4216847507be12d49bb44758e5a11d41ef85c5097a10b426990db2422396223acc4508ea155465543df885a1bd423a842d126a24dc24a81d30dfa487417e830d07bd11d641b925b18ea1d742ae8c69099a31142e2852f085a162c650873d07aa499c41788550b06315c37a8ca1188a17142168935126e1a5c23b8c9908ea1bf42d586bf01f23c2a23bc5d90c6a184223ad419092a2b4a226cc75089a32b2239c52f195a31d439d846d876a020a226c6891932311429e864b1e3511062ab8be8885b1a2c7b940ed81da46d2215cfd309861732214c5f7215e0d121efc4cb164a2c041ac8c3087bb0f7475586a31d610f7634d869d1d4d0f6e7578eb50d323aca1ecc74d0a510f5e3a5922706910e8e2448f31020a003a1cbc54d1c210e562ec934925324a0a05fc69d017d0d962a3854b1aee14fc70242bb89d60aea1afc04f09d6491409f4345863e0cd2036c34905ae01b2197c4d509ae47ba0f6c32103d90bee342913c85eb21143f587050bed0bce32386451b890bbe43b877285cb1de424a86af03323722163c6ef0ed1006e0a285f124ae006c09c42c38e8e16a4366877a82eb12340ba42c1a05a11248154297a0e243fa138c271052e2d1a15dc04f26f20f32152c3a507d10a6e00d802d02750a5e597827107662cda148c13102564b4a143c04f1d6d09c69758b2e84d322bc093812518cd099607b80a884bb012c75b425b8d36538a121c27104a9025604a8471249d09060268049035d083e13d9490841704549b541ff8c0a3b842f1938483fb0c845e98e2283f304440c541dfa10a113489a4047808e4eca0ecc0f7008e02920e1c3a507d906e66908e948017002c97c81b90c9618fc74b41b9a5f206e474f41bb8e161c4c8f341b98be64be462f40838106192ca2241b780620a4c14c82d5259106d673a8e6d1cdd06ce26984d5215506a634090b51f0a14ac33a41998ec226120c8c2fb0d81060634683050df905fe35b8ebe82f70f0c279416d82d205ec0bf416982fe))) (q (ReplayFast.packedGroup 6 0xe3c43b44fb844e14f4185882309f620bc411c6330c8a280a27dc53d0616089c4fc4023804613ea069c0d30a7a208c41f8acb104a15a241fc0d3104620fc06880c30b9607d241fc3910a79208e4118023107e13ee27d88f6907f20fc069853d01aa030c56589e7098d20fe411805d00b6008400a81390025208ea4b8822904b1e0c910926e9047034c3c1882324423cfa411c02301a623dc29e872f0f06018402d88d707221da42e592710aaa31723f4c78324291dce3428f3e8ee322fc4598f21116d034e011853d01a61dcc3b88acb10451dc602d805f0ee11dce069853d00461e0c0108015292e235c47b8acb027215541bd912b11f623949ac88f11f32223a04fc06100ba016c83e809f107e4412353c5550a8225da069c02300be016c35380d30ee3499442044fb86aa2342069c6a701a6263407fc4fb0f06017402d80ff094a127c50c837513351a9e35381230ee2061c895856710491dc629e805f06de25441bd8a1d1392018440f89290b1624ec1a287e923be1dc43b987390d2e212a353c0d30046017c02d86a710830d5413a88d08d4f14f406880c3026a07d41c840d381a614f401080150d4e2b2c09d46a78d4e25d42bb897a8d4f018402d856910c5034e069805d00b615a400940d380ba016c85280130b8e207c2b2402380be016c63b82570f06034c061801500461a9c4208f3e8d4f095c353488f8f06005401186a7102a08da43bc53d0f06034c061801500463cfc1c888418566210418a46a7802a008c353823290df1a2c79f486d8e7626ca353c783002a008c353923e8e23017c02e871090af018402f86970d3a212e9c98a0690833e6411b483f88163f8241ec37b0a7920ee8f4862c907304d427a48338d2e50f2417c63913e9207e030805f00ba100c7a6453d905e207c4d4853d0f060344061806100be017402d8403139243b4285912b0e9620cc7a8835b131a270c50383d50aca04d40f988c303b63fec0ae90e8905f207c4d4853d0f06017c02e84031392142c895835b104b018402e805b131a270c503853f07aa40dc0ae91069047230c2bd89dc903f26a44f28919127514f64d4853d12c225b229ec81f0a7a034c061805f00b646ca410c05d00b625047ef81591ff1207e29e80d30186017c02d88d5063231da40ac68d1e7d14f629e89b521da258229ec53d0e9e259229ec53d0ea2256a29ec955136a18fc385853d0e9625c492386a30332259a409c6990dc91fc62ec86310be91fbe0f588248c9f013ca5640b3908621343f887db0fde02ca321c8130c863a643278db68c87190c31b8dae90272cfc5bd86351701203e2df904b125a46da406d14d04be407216ac6770cfa0b5422745bfa25e16fc81d480b8d1e0f0495946e3823e52a236ec6dd0dc64662404cdab1d3a4e0475847a998f61ea463e48078e5a14cc7d348058fb60a823ebc8050fae4bbc6d6865716f120164028dc11f8a2e2a402d2ed25de192459f47f98afa385a3fbce930aea3a123f3c3f7113d1f968d591bb07e64722006c00d21f51e768dc91c707fa473a137c26f251512a645e88c10d36231a237c0cb0e060e1a006d189230a46548c59191224e111400644498ea214a4940871d0e4a1f7a173c1df22810b7e16f82e7181d025e237844909521e7404b47e3a3ba13ca3efcba9161d0ea61d48bd2852f41c414b907308a244223eecb8b15de0b8c59441c78baa071c2e647c989d248623e0c5cf1ebe17323dfcc93068a336a3d8c7b11a011ef61ad835518651ee625e86f88f6b35641a68cae8f67396c1ea8eaa8f6337041a78c468f5f0d5464d46df8dbe409c370904a8dbf1b7436f9022837f06fc8df47ad97b606c21b4c08b262104760e5836902391ea664a859518e51e5e2c7858d1b211e568d7916f0cc24692354c6a9242d1e4e2c3858314e91e469dd858527d51e3e5fe8c0f18263a94602478d86aa2e7a3c2d1cb0dbe464229dc107098d0f7627b92ff0a7636921edc3dd07b51e0625b86fd08ce03e43ba477f89aa135ca864777a5fe363c2a88e4c8eeb119c96084628ed718d42ec8fd48eb71d241cd85ad07d51d36361849a8e7f429c01985ef1e591c3e00b87b88e0f0fac67f470586aa30a2377c5a712991bb65d1838683c30784551812518dd1b0639187210d7f0524090466f86b619ba35bc64d0cae33ea356cb210c962c5a355ca6f0af634ea354cd7325010b5e16b84028d3f0334853869e8d4b084c11080328d3f1d4446546759fa607cc2e74127a706049c0928c6c8cdf0d3460e465d869a324a32dd387134519668ef8f908c8f34542c2857d14d518ae0ca86238c4629641ad8a428c470d541a68a6e8c3f12dc37e461986b6351a30ac60d0c1f0d54616460d9a960d3464e45ad8b5a3daa305c6c31ed918266908e88872b18c41ca45c9857e1d6a2e1c73b27d116fe1fe88a68b6f1cb440940e581ca4f8a239c7350c29024e2f98092804b17cc01242cb8e1e11ca0b4c5bb02d1090e165824282e31d340b845b3855a497a2d0cbeb1ea5167e3bc90bc8b331a2c85b45978ec22e122c9c2cd120116463a68bca86e71dac49141d98ea60dca0d3c1a703b115c63418ee08adb1d249d0407f80fe4a5a2adc4d321b507260e4929e8a971d843af87130e361b44315810d892629da03ac761038a041416d8d390f0601d400f8f9b01123cd43af91f91f5a) (q (ReplayFast.packedGroup 6 0x490a20dc75f0835251e2c08a608b5719046d4415b82b616ac39689470ebe36742bc87bb1add251e0ad85ab0e5a0d6c3af8cf70af21eec678470b86120be406e45ab86f61c2c2d58946929b134c47b470b8e16482c2d5835b129a2a023e0c7c10ef5256e6d785531b41256639291f292ab15e453949518e8e23ec393470b82b61c2c2ae85ab12a216042bd8d9292a329ec2ba8a78929f0d6c6d7470b8b561c2c4a3835b129b15ec6ce470b8b561c2c540494989e6135c26a822b043200ca4a3ca610af633da49dc6952461054e0ae81531fad24e663b8a270b0e2cb2222c0c901b207ca14bc29702ba017602e8fbd088a11447dd464f92fa15d44bf4189831206ba025c4ef09ea135c26a83cb0c9e012c0c44935a0a2057488945ab86f60e042d549299ade15e46ce49219b5e15046c447ad8af2365a2d5c9211252056c2d5893519663404610831f041a33d492d8cfd0f5a134467b4935869a248449a892902b6157490545ab924216aa327c64f079524de678857f19f124d6a448c3e925b4c3c9af492992424aea0d9c7210365248e0e5948292432bcc0ad491f8c9a18cc59c418b97e2062a48ec35518811f8e07c80a88f271e4c6af4015802a1f8a1b4c01506d1112600a84488f8300543e047df802a1f7a39fc0150e7d11fe00a847e8eff00543bf46a5802a1a9234fc0150d3d0cbe00a832e889b00542264919802a3d7a48ac0151dc90e8e00a83a2829f00540a74367802a0d9a489c01527a1082e00a820a9203005479248fb802a4b4a47bc01528910a4600a829083fb00540fe417f802a05fa47ac015258523ce00a8c8e91e30054888400f802a003a02bc01500ad239600a932491af00544a348d5802a32d2468c0152445232e00a92bc9193005498948c3802a4f12460c0151cfd22fe00a8c0a917b00545704371802a0dc245bc015177907b600a81ec851b005414648b3802a34ba457c01523f50c9e00a8326914f00544ac489f802a384a449c015214d1fee00a87fa912300549eb4547802a151a447c015112121ee00a8be290ef005476847c5802a1f1242bc01519d10aae00a82aa85fb005417e484b802a4872420c01523dd037600a80dc80670054019483f802a477241ec68d0a3920be174885082b70e040ad482d975e169476684890855209600a8e46883f107c17d8092904316142c18a72903f00543a583851a15201639781988f5b176439e887a854709ec151478b8d2648c23c1c57d1b49070600a80a11e2e49dc7be81c1035d1c2e1ad8a6082bf1cbc19082a482b7056c0af878b0ebe503a2d5d4cb19f5056e0af878b02b63604345875f1e7e0d5461d415b82b6057c3c587830b5615dc2be8d928b57426c00a875f0d161da438584b7121a28ec2d582fd0ef21be23c1c15f0f161a2c3af87831b021eb467947e98ebe20523c1c78b02be1f442bb87828fa31d7c43741838bce060a3c1cd9d0f0633da3c5d20f0f151f0e39491e682b715dc0ad47718ee242623c5c37b02be1d7c3c58cbd1afe35e46c08cf30f8635f43e88bbb04f6536a3e8c6930f591f0e3af86850f5b3cfc1a78c3a8f171e2c2bb8d951b3636746cc86450afa05b42a694f08f17057c34285771b3a33dc3af8f3f0f070d3c61e477786ba2c5a3b8c80510991cc62118ec08e2300b4a6645c98bce1b0c33f415f82be358c2bb8d5e8a7b161c2bd8d6282bf15e40af44fb8e5a066223ccd811b0636ba1f9c72707bb00543e8436b802a5432177c3dd0eed0b0651b8ff283133c040d841878d1e11aa0b2c3bb09d903561b5878a81a71f0c2e440d1802a04c494d40c384a2387a04fcb7b06aa2bf204ccff902ca05647e58fdf00c3043c0a6405f9db2053202ec2c11f71005600a87450eb2005202dc5dd1059008e7f5816b21e50086a088fe0802b14f404c87830186027c396802303de1da400a81350f5a2bc200ac0150a7a026401181ef013e017c02d8186802b0264011853d0f06027c396876903de034c0688021002a33240d6836f24e5008e06980d50a7a008c185853b013e06241c7805b80ba016c05c90a509d601820c4c0d30a7a026404f805f071e429409a818786aa247204fc0d30a7a017402d809f0ad203fe1c780b8813f026429e81ef00ba016c0108015214a02e409f89290ac9017e04c853d00ba016c02f809f09f604d4896856503de02e204fc05f1386034c29e8023061628644c6809905ba1e0c06a80c300ba016c0108015030e07bc388837b09f61da405c8a1d027e13ac39d80610932130c23c86850d36284a030c82100c2016c7ff809f07e6102ca08405f81a614f4011830b1432263416e80d500c2017c02e8021002a03fc1bd840313921d4440f84fb071e2874294858b027e215c275855705de208429d84091ffd03fe4c680990a7a1e0c07f89af225a07bc79f928910420ecc1db899b0fd227f207fc98d0132034c29e8023061603547bd81350a7603fa04cc189125202620c4c015004204e427d40998a7a034c00a8021031204e404c46a786aa004227dc0d3013214f20c4c023044e20f4895818901a614f4011830b143227f450e8ea5140d062606880210a7a008c1b7818921da1cc4069838f2256089c27d86a7002a030c069853d00460bfc051830b00ba016c3ab8883108a1dc441290d721e6065c83b482580b6208e0ae81592009008e069853d0046) (ReplayFast.packedGroup 6 0x1a24a18863325fe159c08080510e56007c95c8f47248a01dc46f81fd092d18ce0d4875300960404a1880510bbe1d3c038872b003e0f041de855f0a665174449825104de237ca538fa103ee28720d4c75300960404a1880510bbe1d3c344872b003e2a8c0d483d92756134c1d5843911ca4b3c5aa84c1242223b403486f503a633fc12782511f0d06a6080943100a2007c1e083bd112615a44d281a90ec6237c9678b8c8353177c3a7872b003e18ca084c6890ec63ebc37683d108ce0ac45714101a86201442ef874f0c0e1a2400f81010c9619349d5945d04a209bc51f8033035216bc74d88e91142042448b83e9068222343db88168c9b192ca1880510e9e1a241e48f470abe14cc1cd920d04de237c19d94a68c9750c42ef874f07820ef42af853328ba09bc291c8df1f310406a1880510bbe1d3c344872b003e2a8c32583d92756134c472837905fa29cc37e810101f616821ecc74f07923d1c2b4859102e20f941ec85228c9750c41e08569134a192c46f89051719192e00f943100a20ef4449872b0bbe1d3c319d4a71c1e000c30cc9ef0691012e319804b0c9a257c3a986190c7e253a319c64b0c66012c326835b19f9284e2a0854d1c0d272e2a685411c11257e6a3863f19f51eb64f0868b096e4fbc3c041918d16064400f83850ada244c06e84bb0df916ae92b8e0e85e70d744e5414f8062007411b404b86de0bcc326801f00960ddc1bc85ab0616053c9d4861f1e6207c413280dd096a284c37d82e5091e17344af92fb24ca295c097855709d63c8c90987ad153218fc14b8d6695330a5c6fa47ad8c66192c3d68d6894af193452b8a7f950a29ee70a857b1531295e3198a852839257e4af835518a9271e1aa8ca691930064053404b85e6193400f804b06f60ddc2d5830b1192499479889190dfa1a0434586d927f248ba464c64d12be271c31f891c8f8b1ea486e436786aa2bfa025c2f306f216ac7a4830b0d160e4437d8105009649949fc81f480970bcc2d5837906ee0c2c37d88c9003e3d241c887c5020a1a2c8de864d0ea634dc0fa834104960d0c52b8a7b0ace012c096836694f7134c2964a5792be271c31f8d6492bf18cc32583551885247e2c18e208b571934264c4c9123e13242d58b368423084433d48c9803e1214464492192320e42464c95f01b91ab61bb80dc8c9b1ab41bc82f30d5a295c4908a7f258a232432682f30e9e1ab44908a7f14f6232600f91bd11923c2253fc2f30d5a295c4908181258a29fc326ca9b0c992a8e35d83e70c492a6e3a7801f0e5e0c8497d8bf1265e23ec1a4862722020ddc4f786bb0c3a037417e88670b4129fe49082f30d5a1d3c0c08a7b8c9a0c8453cd32f141d29d641f872694e7007c17e8f4301b929ae1bc80dc8f530d543d44a618afa160c5a24a5b818a52f252bc92124ca193252ac6810d621bd2326c09f0c961934529c35515e9027e3a9835d013d291613c939a948701a42d04a3f8e5a20fc4724a1994321bea510c38301b9287690c930294330bc405e8a138ece1bf22a3c01d0a8d283e1a48a0786420534087833894071c842f489a709dd27f6513857b1665269e09b89a693f31c8422684ee93eb1c842f486b726290976231825d08cd1ab6490835b0d592796390861b0a59278634593d2936b034493246218ab627d21ecc62107b2052c96f46b7a1a613ba356c6b70d59248617989e505e627844da824f0642248435c913b25e218a24fbc55b0aae27d61e58cd093df1c8428d910093cf11fc27949e185e627844f289b51243093c3a78920872f15041cb49e5861621944f1c3f11e612786127874f0d7244ec4eec6270c5217a467249b58ea64aec325860e935727241a44921864226d41a492cf039e23b469b465b8b0a4f6a179c75305e6002a322c54b01850bce3a987d705e61d444908753003e093c2c889af06aa196a179c75300161d4c17987d687a71eac4d142f3924219143258d8d049e2484322864b0ea60bcc2a083d31b35063e088818e87a713443a781430b2a1c8c1e947cb93563972280d1571a550f4e399874f2202189c1e986970a021f2c93c49218ea62484005473f8ec21cfa490c9dd12421d443a9801f0fae093c2c8824f135e1eba4eec7530016194449087510ea6007c3eb824f0b2226bc48e49d9933e0a6c0a484488f8316943e049218ea6002c49089d913ba0dec75049dd9242393c2a0874f0ea61f5c127835519360c840a18e7093b324844e649a7825e00ca490c9a70ca236243a987d70e9e19443a9824f05e624841aa8c410642050c6ca450386aa29420a1c59509a20d240a1850293a716142bb8aac939b0d6c6a449cb86b62c824e4c3790299271e1aa8c96938704b400a49b98afe15f46e549b7a79229424dac225043e1cbc1948763003e1d3c12783490a220dac47d83a5220126be1909265266e0daa4d3c7530015268e29582829337224c3ef498d841650b24c2c4d911ed260e0f8895586120e42410c111027514f629e895514f11e4e410879292ff35ac2c38a7e92f715d46ce4977987e1604522461f8d16187a4bac55719a125c6255858f0b2a361a4b6c27b25c9259e13d825a922b07bc84b891527e925963b0877285e7056c6d882f31b8525863b08f328d8b1b1436380dc89171b148c7848b0935056e907837b02b5257e082889092bb014441f418b8316)))) (q (q (ReplayFast.packedGroup 6 0x7c2b489a52516237c0f642058096177c3a781010e56007c5c4927f040a134c292805111a2239410086448a4b1cac00f86050eca279a102c10100961d3c3a98569040a4834128823300a215c405d83410a49081694587530ad2269446f927f1712012c2ef874f0e56007c35d860300a2081447280030a36100a35dc04b0bbe502c08085e58bca359225dcb170ca6340222ec74f08ba49fc0af84ba8bcb195c3288a6116b114d62ef83c5147d12ee97a920d04a61b5222ec5df0e9e51741f482530a69030e02585df02021d4c06186910c0a49ec2ef822f0d22181410d84530e9e1cac00f8d5b097e131c1e083bd020a224c0198569134a237c3ef811300be4c0a061c04b02021d4c0614453890a122497a40c38bbe1d3c395801f097e502c1e083bd24f6030c4208569134a237c0899264818712fc34785df28160144229823317c2030c0c0c43728c1051e22285d082130d5452b410180961a243a98147045a04040c086fd0602125a080c04b028e088c02581010212051c25b86890dde1d4c03884bd014a12ec395845d154d12ee25a84bd0d121bbc00f821b107e4eac44985df294e179406e8beb060e1bc41f492f488bb0c145f58768828f04243a9804b00e2040434481470dfa1bd425d845d061a1aec06c849528511aee34486bb0e562a6235dc6890dde007c10b883f08ba4eac3c944bb80961a2400f8109275618ac080804b028e04243a984970d121bd437e872b061e4a2c25d86bb1f2e1e042478b928f031a249d58ad308722f82377c019078a1e0235dc68927561d3ca1885df0d7629cc028830704660804a2e44bb8d120f0425d860528621f120a3c04b0e5606640258101021212f425a86ef0d124eac22e8229003e085c41f87930066224c42d9211111e051c0e58120911f007c358488b8af6161c6ef485b896a12dc9d391871b921bdc7cb806924dd215e12680dc8f271cac00f85df2156239418380848ddf040425b8753009601c488d81090dde216c3c98587165a19046b44793944e190453e4781a7561cac00f86050e421c6c38a89e68ddf12d425e86892756007c3a794310bbe014493d85e501ba0c1c1f4945d25ea094437885a1147d0c1e26985570ddd0426025810904460c1a358d37b01b90c1e02581010ea601c408483070f02295222ec01f061648b449083d0860f1d3ca1885df049e4ae41de888b28b904263a9804b00e2040435881090f26012c3448f4704361caca1885df12320e6c9d292f51e6e0c1c1e8845d05710c1e025943107364bd435d801f060e1bc444788570ba1042639589e10c3e04245184a9983322b4a518c30517ee1eea084c61f060a12dc4f0872b28621aec1de81090f751ac63a9804b00e204043588a990f25216e32b863f1462161c5a447938f26195c31f885b14612a6602581010ea601c435887818e5606643d646b18e56007c3a7943100a21ac401783bd073e0e6c93f90f5274a483497a81fd04de1aec2d0890324c60de444846b18bbe1a2448c89e10c3e1e0435886bb0efa4252542c35d06aa341252ac793150a18fca0e488b8d122a6437e877d14aa1d442ef8aa31232222c3c04a998bbe17943a88aa30d12007c25b84bd1e8e246406e83e509f9296e39587610bc2383a52bc35b184928767cf8f950cf122be0a4806c8d7b074ca6245e58e9e1af412986268977007c40583a3115d040602585e5044e012c25d85e5143a4a4c02581010976179450e8c2e88b31d4422c4a1d8d12007c185922d0dfa4c8c2448ba11121253e1a793c292333aec92844e589ca1c9a2f2c5e502022a9a457c10f009a04e23dbd3bd057117960258689003e24649d585e50c57499409788408bcb012c3a98071020212ec45789190c561edc50e87210bca043c27745e58096179438a87230e361c84395801f11e6253a50ec68924a20f145c481391e8a053406c8a1d231a2f82315c68927564a2c395801f00260134449862a943b03649918ad29233012c457868925161cac3a989a51cb122be025928b020212ec3a980710ad2159c3a884d300961a249d5801f0f6e24640a4850f0a2621044a780510c0243d454d88af0e7e3a6c521494f80961a249d5801f0e56181438d89e69233193419082048eab1d5446f47c58e46295a315d3630c9912ee080894f00962a6410b8229143a00bc1f6875300e2246425d81f725fe1f149878147021e089c52d8bf30c55296e00f937b0352527a3e2c04b0d122a643a98071020224644cc84bb03ee253c97f8227027a09245c68a5b0f89287600f8a1c8f8b1f14134863f252512ee114801f06160f4425d921126f60de40d44a9982022a64553c35b06ba2c8a512c35d14492a66025894f0d1224644cc8a990f6e0de40a6810f24ca2e224ccc3c11332457254cc101129e4bfc48c8753009601c454c4a9b84023e548de823295331a2454c92fb00ee0b1254cc7b70d1204f454c91ed00252a66302820514af1c543264a1d8066235c1de925092bf21042f181ec929f1d4c48c804b00e2012c0568a9492331d4c02586890ad20f04302871b11d31a24937488d8e5639623dbcf09003e1aa68de89190301193694683488c97178c3544633912600cc3ef84db263604820d4c4bb09660372080c75300961a2400f874f2862177c02881a90ace4bfc08093ab28ba094413788df147d04060d487530096) (q (ReplayFast.packedGroup 6 0x12c10b801f045220fc1138101000e1d7c39587530bbe5194855845307c6492436786cd005e4e9400a8567028a21dc3bc85d1177228040d640c3844e001c1bd80c2801b000c003875f0096007c272800d065e0f62272c003000e1d2c3af804b0e56007c34493ab09ca0c8410e8231134e20fc39386010029139600f80070096235454240398e56180427240038006012c11380388bcb0d6c68c42cf849a34da01cc00700720dec61792928187030c16745358c720372160c3bd281500e6001804b044e012c2ef80070e9600e40808003049e519400f86cd11aa1d4c22e856528161de42154039803e001c02588d500061d2c127920d0bbe1d7c395852b01760e6ca05837b00720d3c626947a807324dc32885e480070ccc0068101000e012c1608003000e0e0c1ec804b045a1d4c0808eef06421d7c00f83850586037406f833306f60c4c303874b0e56057c97a920d299e09bc29a86030702189c0d08565203245cc8b6916b22f200e43e745358e961d7c161815f25ea0c84a53801f07060e147a388a708ce21ec69440038666000c00642c18d060b02001c0031b8d017e089813a8007012c1ec8321000e1d7ca5385df0202007c3a5872b0ea6502c2af845d04de017c00142c185821d32292c049009a06c222ec5df241a0e6ca2e43d98a4a0cce0038aab0095064632d93e5149104060c883d900960ccc0808227059d064602583330202001c1c281910d76089c89943d980960ccc003875f0e56007c2ef824f1c1e0f62199c00706660dec55343338202001c3af804b0e56007c2ef88d51c1e257ca4041018202012c19983c5003e001c3af83bf112618047964101809614d408080070e961d7c395801f066611742d2875b266a085c05d88f309b20cf47a646bb803e15b44618639922612f41e8445d820218e422e463f89b6116231cc0070a6a06446e34333809614d4003837b020218fc061c333069e030c31c865119f918fe00f8689070a15b492882291226178c46b86f716e21de499a453582020ccc5424453877e14d21f1c3c128150406025872b000e1d7c2ef8e0f003e040412783d98b2202ea0f3c5a50ba10436395868f24610406025801f000e23541a7835306f60f62003c355021a001c080804b044e0b3c2299317077e079a167c6bd0c7251fa0f3c5710e56007c3a785df049e51940d990ab241a152c21b81e7099600741f180dd002a0b3c31f465789ae02ea31fcb6710c9043608686570c7e194431c804b000e0d54377463f80960434003822702020d5432b86bb19450436025800706aa043431f86390ca21bba32bc04b0ae2001c2f086570e9e093c906839b215518fe080810d0de21d5431f81011b151d5608085771cf11bc6719863f1afd0436003810100961d3c1279465021a483232bc04b000e040422983550cae194431c800700961bbe1138c428d7b328c31f8c468caf012c003810106aa114c32b86bb8c7e089c6234657844e328a320c2ff159517962f28e250afe373a2f2c57d1bdd117622e86390ca235ec2bb8d9688bb117431f94d91b4511763fc8e8c81871d4c3d8863f0185114e39585df049e51942c8854b1c1e007c05dc217045200ca003c101001a012c08080070176114c00f845d0eca1794197c321065e529a319c4d71081117602585df0e9e007c9d586052516517412885350c6608b4292445380961cac00f84d30aae42742ad800d09da177c1df88e5258a1d5205dc101001a1794003810100961d4c32087650d0608b42ef874f003e07b42b2845d08a6173424880ba8ca715dc2c18de28c831d3c02585e5043a1cac190801f0bbe18141168101251618cca5381ed17ba23cc90c811b0ea6159400946338ec61d8411e88310c4f189c328865315ba2cec13d8b088c4f189c32b8dbb198609ec5e2462796222bb2155c5cf055617522f2c1010a4b0d54a4044bb9686161c51543e78b0628a21ecc4bb0ca22c9a003c101000e0032133d40b02fa202a102c0d7018a0c520bec7150e461c6c390872b00da043c14040c39a9e328a006c00d0ea618f459e86411b69003632b86510c7e2dfa003c04b0bbe1d3c00f800d0d22086c1168605000e030c9d5945d0a6a09bc2d787a9122d030e02585df001a1a44302810101860ef42f240c38ea6001c2af85330096003494588df0bbe08bc10d874f0e56007c01988e500bf044c08d8012800f0034025822f0d22086c3a78101003e030c26993ab0066052400386bd0a4d001e39585df045e007c34893ab09a623943028761043600cc0a488930e9e13ac02f863302423d3449183e702fa29dc00386268187003402585df045e1a44302821b0e561d4c00f928b0ad226941ec88df077a266a02fccd5017500360258753003e08142b392ff0a4a0c84006928b043a08c446f883f294d00362928321040a4bfc3a9856700961d3c395928b11be529c0068bdd0f924992006c2050096177c39585250ea608c419092ff0ace4a2c46f94a7018604042b8940b08ba036c0648eef062a029c46f874f01b2017c2d792650226486452283e3075249cc431800d04ce191614b8b2c8a4b081497f87530ace012c2ef874f003e1494945927f11be51741288b570a6a13d2292c101040a012c2ef874f24fe5174128823300a2502c2f242058096177c3a9801f040a0c8429285b70eca4eac31545258bbe) (ReplayFast.packedGroup 6 0x4732071d00501c63f02532d1c1236219848ba4955919a25540514a6389d625a61dd89688aa3154429f8e4c94c312fc7fe8a578efe13b427783bb025e0daa370c68f24dd1b7636e91d3232e1b848e44a5581b6032491790ce94531cbc38183231ea214e45144a4d86420de453c472386421d141bb8379000e283a29cc7230bd214e2524cb4f08462daa417c6550c762e0202dc05b105e083a523d33f1b8529162c2857715691f163e2853a947b127c6fe453b8a764d5c1c84a39867201340fd4a318c360d22517d22f26ad28ae7a083ac9453139c3934a279b6636fa501c5a5103d194e3298e1891af235c4498f2c940314f40b48a031116286450093e70af62a4a50ccdd50af62a0a35dc6bb1bbe15d46f54a038af2161c55b8aa527ce2aba445c88b151528066f38d6327ce377a07dc81b07821a3c9b293850092005410d80a3019203ec7d1924c935f29c42bd8d3c8f0326bc2c3878093f727ec2c38579147927ee51c857b179105a639b81690af615e454149cb939634242bd8a6293db27b45268577149127b62c2857b18c1279e51685771455274e532857b1a25198e42282e9224a52bc331400d801a345a3ffc9d314f5162625b8f0b27a9109e2c487ff084d2796517857b16c123ee7ae88fb11c9278639a87371a4d275646680a3097217524e6c319057126b62c289ac9397161c2bc8a689187230ca6b90c4937339842bd8ab8935f291c2bc8a4c935b15dc534499b858221024b4c325067125362ef85b6928b1874296492395e215141df88b6864f0efc19348bd826604b446b4813a4ee22f402247c186aa2e42223d0f9088e204a32dc5ad1ecd0c96392832487470e8c32d464b8bbe192a321c71513c918ce3a487c08993132432141cb8a8a18ca06ac1cb01a9239e25b95048f930e7c3e445ad8e9216b2188c31111a90b062f182c08e7b1354a0642ed8d12239a075c2ed01d507f639781fc851b1c0c146409587fe02520ffc68f03fd14de4e585368747206c1d1405b8e7a016a3c0c57b18a1109609a82270a8a1e049d4842491ef15342aa8cf2918f350c2be8d1a8f9715342a08ccc8237087c08d43cf97ba013c1e747b18e8e1d7c4dc46298e5e08aca64411b844e046c314926506163cc495788648c53046c190874f049e0d240e7808513361d3c12786b9227618a497889dc8f031dfca0686ce8beb48bc0fa80fd020a286413a45eb8e5e134c84e855b025e23da29cc5eb0185046e46387530e9e0c841278349039e046c1bb8a070a2214e44cf85f50ad225a44d6857d13d917d648a9097084a07bc60488a70ba114e6190874f049e0d240e78a0715e614e42ab894512d114e6190874f049e0d240e78a0715e60dec001894d0a722af4399924729e21a5c4fd89ae8a730c843a7824f0692073c503852f26ce25a208dc3210e9e093c1a481cf118e1cbc00180850a7205344d1802d004e00bc08d85d70bea1e043d887cb288e27322fac753140614bc2b387cb0eae220c42285f5139914e639783210e9e093c1a481cf010a14e23c0c9230f0126e647d8a7482a3054488949378bd24e5a237c0cd08dd231e190874f049e0d240e789370006231c4dc836f140e144411e89e1248e4c7478d8697177226bc04689d50ad600fa4d7d2fb049e1d3c4d788fb07ca18ba4f0c3210e9e093c1a481cf140e1ccc001852f12d215544f04969842a4bec932820b12d127864c489b3130125a697d874f049e26bc47d83e5222e167c9c948c786421d3c1278349039e26e41bb8a070a2227842aa88c7133e38a42718915212e229c2878a3a918f1d3c12784d315e625342ab84ed075e25a404181690af615e44638a93077626ba4f0c24f0e9e26442c889ae93730c843a7824f0692073c042899b93721c0c4cd49b986421d3c1278349039e02141c380cd1337281c4ccc3210e9e093c1a4872f132f0524a80836a932b38bc2bb8e74929b39ac2ba857b158517d62eb85e90bd617d44d39434926f24dc12783210e8e0e14507493786421d1c127837b06921d7c3978539829254041b580170182484429c4923a01e1b3a490c35b1cc9247e2ba8581155924662a286cf07762bc2468ca6d0af634ca192c325134e05ec19348c3a9ae3882447c88f156215e4546488f8af6161c6f0485b923613b427a878589aa269a36ec6dd0f09202e0f78b9525cd1b8e3b2872702261b8a3faca6116a615fc5a147cf86b63532212c1ef15961b3c17f8309005e007434a80a71e7e10940d6431b85620c6a3e2c487091244da025c04b0b0e26523d8c5410a9a38323c9c68f13311e063c08a9f0b0238923c0c57d0b0a2afa3bccf13175d1d6e24486d48eab45ec6e585791c291d36a458d3e85cb0b9437d46f79372247c6f4418b8646062a0a0d27b0b41047608e81cb02820ce2378cc4d18a51bbe65c8bb68d9f089410a86cd864e034419c46bda77216149e644bb86722fc44cb43e7897616141f346bb8af215fc731465b8d1212dc1e0861f0efa11aa328c72b0d1248c4038463981ee0ae2319c13526ca18cc2774627a13a051431045358a6a2a3c2bc8ab28a6b161c2bd8de289cb2eb42e844538bbe0f8a1ecc72d12990cce3fa90c92052102481a432f803e14d2080c3270187269c19c404b955a15e4544400d8aee34ca003c20104a9000e025800d0446000c006804b0666030a001c003001a))) (q (ReplayFast.packedGroup 6 0x3cfc1f686d10d2a0ccc2218551239a47048d790a322ce414c238803d04be47c2010c00f06f603fc03e855d0a5e2b3c097872f0b960e4416e8107059a0de447a8315029a089c1368a0f00d240e40058a650042262c4c789911c7226221f4c77d1dbd0b465348ede80fb03fc03e89a90ace0bbc46f837505a2089c11282151e620c2c54c922f038a2e840fa80c10efe04041f4839b0df6218c0ad84ef0db20cdc2fa43e981fe0b4403e8f31038a07d4060877f135251e2168c07d01fe26a42b382ef11be0dd400782d11f324dba168c07d01fe26a42b382ef11be003c27084ab026e50c43d58237029e081c168945c85ef0bdc085864485ef0a5c6b5407d81fe01f449383e905de13c41138a6100160bdc82887411c8a4a1a278c92701fe0fa417788df00fa003c25580511c8a13c410e8793077e12fc08088630f8b1c0c47f44f185de13245f8874110c6356c0a68934895713842558137066e08740be92490e2e20fc8f98481819a001a1f4c9270eb901f603e886504da283a03ec0ff0902003c43380510f8a180c10e83bf078201f408080cf0e060fa443188fe85df13c417748678902003c07f872f09c204dc097833710ce08742ef860524921d944f1486781fe138409b87c58f56283a37cc0c1019a0c52240d25b0acd003e16280ff0902003c116821f0e5e074426487f30ed2394c5d882af05660e4494681c518ee1f1443386f9140e24d237cc39101fe172c40780ff03a2132463b87c50df228dc19948678aaa29ca407c4eb24c91be61c880ff159e3c3437c840309d91be67868c7703a213242e58aa7148e0ccc7c58a790f2a102c0ae910e8903003c10c86f909011ec659b8b4116723a9459e46f9860a1a3478481c5153248bc0fa887b020a0ae437c8b0d227d1206007822b043208b407f821f124e1d7425584c91c8a1d0443184bf0d2612023a0c15b05de1b44354d1d30aa3203c51344ab8eba132417b44818776410408042f7818613c455240c382b60bbc25585af239d003e07f80c3011a0bdc24083050d1a3c2499393f303e2003c37c4481845608640468101005e0e7441f84ed0aba08b410f87d70fe607f217bc0c301fe0864115808d02020e74240830505ed120607f821904560234080839d107e13b42a883910eca07143a042f7843208ac046883f09e60bdc10c822b011a14e451b872f025e0cdc3d893530e9e1892061c0c3058b1aa478440c3818608ac10c822d01fe0b1424087650d261c3c9c6883f03f91f165238b3a8903086407f872f0ed20e4438f894b0672021c24083bb134d06061dd9041134d01f625f87c525a2060403e42c5818608ac10c822d01fe087c39788670eca1a4c1c881c50e822b3c0978337058a13b44fa89e38e2e135441f880d2456033431288fb86f61b52162c0ff159e0e443b2855d0b9604bc273874f03fa0b1419988d906ba263a3a0c22b04321cbc0fa80c10a72252441f833709da1c9c3a0856690cf030c10c80ff0e5e23ec3b48391227a1c744a58867139e13b43db85cb08c523ee061822b043203fc2a888fb010e232a47dc22d043e29743eb87f309c20cdc097822b04321cbc15c808b107e23ea2a8c0ff0ace0e443a08a99245e071443d82b9129628a44e740c3845a087c18282b30aa101f61dd904100fa030a2a8d25b0fae1fcc79f44f1a5fe1542270c4e109e103fe54480ff0e5e066454d43f782b635c46b68d691d4a359a04ccd711ac616546b0402193c6008c04c83f70041278e4a08411004522467c5867e9097002433c45d3897e0cca291c26b240200242f6922a84d719e433d808d07b909268d591a7082e40ba027c04f079903fe07f824913c64a2a124caab0eba068446f80ff0e5e09241858227044a09d4932899f10ca0d0c92b805e8493092407f852315561d74135424984921aa407f45238d120d9619084ba84930d94542824886cb03fc798804d066e0e44784813b061e12ec013868906ca26a41bc8565112212d442585d286cb03fc7988f09066e12ec2b083650a451aa684686a8955b12dc3798769296201a24a1c04d24521c9c23f85e3046d23fe4c48973128623fc45488ab12f9208e7c583ac8047208c0114aab93521592553c297169503fe07f8753000615940d08a9b150a0fc40acd14702b2444a552d1ab20a23174205903923912a8e1cd88628cc319848e9401d805e007409d4a9f88162b948e44a9b81fe1d4c0d0856500062a1449a4a99818e035c0fa4a93897e3ff44cd4a8f8c063cfa532c769114e1a521fcca790f2a0fe45324a8d96b6161451a40ff935215940d08a8501fe089c118928b11be004c49a8337027600bc08a9215248a529c1f68c5d0c7a3702545cbc704f6331207fc0ff15130fc482340ff93522a140d08565126a1f5c00580ff10c92a161908a38941f0c841bc8a0e95070c84507c74f141d20361d2922b05490b16190872f02be0e94915426b83420b12130c5650342237a085c26b14f20984085426b84d6097c40691670cc2456a4b8c25f22cd019603287978b960e42255c97109561e5c6d34a4782b62cf45a08b3110da2cda407cdb9148d042e085900a86670ccc4074a7d94fa102c20b909294fb427c208909094f716843b44a79a08a4074330905294eb3e3c9474a738a7e2d7a538c53f13890196083806494d31a549e384648dbf1b7c82943ff87fe) (q (ReplayFast.packedGroup 6 0xe9c60043cd8ea20d24100844904160e942ce8b7087971f5c3f943c799ce129a1decaa307990a7e767829f14750e7e2ea85cf020e3b3c1b0c4870985054686f815120a10bf659d8b3d167e133c5a042f7a38a19848c042e589d62f9a163c0db01920c5214fc5a70b460bf2146c8631996055e0ab80d308321034209902c850331747c792a114e909f6562857b1ce500860108fea84c72ebc244877883971d842f381ca849308742ef81ca83d31a0437e41cba4762614019415f8ec2179c2db415781a6055c20784072095055e8188415235104665ba857516d503fe07f849f094a2d3207fcb7309422d12070c1992011016689a903102ae440a007ca89135203fc3ae8059001e038408c891502be0ef41b088b682bf003c070811902be245417788df00a201641e6802b005e0e7c93281fd001606fe828816b126a3c348a3415f8a8a04d44b44119801e038408c81cb0342237c5474119878e1c3c5e0813512ba13ba070c00f00b220e407081a124ca089c09589151526034c08b940b1ac9045e2ef817c81c3003c48a8117001e20e40d088df1e7e1a1402c81bf01a6057c0708118837f003c08b88390342237c79f868500b2046429d848518ba03840afc00b0e81046600781171072068446f8f3f0d0a394c02c87d7029e025c3a0932f141d045e0078059022e07bc9fa9259090e35042614117801e20e40d08059097e3594069c24901a61024205905081a7412420891c8813337046b784a31b490166069800f013203fc92d8059022d03fe0078af30ac902663ae80d3001e194407f8135013213ba07fc00f0ca2034c0d083c711be21ba069c0d3001e03fc92d8af1022f15849d4872281ff1cbc0cc800f0aca159c32884250a8a04d427981ef25ce252438b871d0e421354292854306ea3cfc3d585d11e3e517417240d3801e1d743288af1058a068446f80d301fe045c18580e11f161bea08bd32f029e283c1f640ffa07212143a7815e81a7003c48a875d15e2068446f8f3f0d1631746b240998e3a135402883750795025e8d58c5d153e414203fc5cb06650086887840b2205003e544872f001e066403f8021001e089c04b89650e1d025e01080ff00fe085404c809704ea01440078101005e1d843978321068623ca04cc051011a0e74080409780420be41368215044e01fc02889a9001e03fc932837b141e0dbc09784eb1c8a002c7c485230d0a1c3c1ee867f0dae3bf424485cd10c6030a03fc021001e1d8407f872f044a026413a80d324ca0c8403f812f011a045a03fc275047e15c41bd81190056021c06080cf07da025c261833300fd0466932812f06421d8439781178efe0f7408b40d38042219404cc00f013203fc0108215044a0234080843506120be45354099804209b410a8225001e03fc932837b141e04bc1b78f8913920c841a484030e2a078c03e83ad0201025e342846880fb28dc4484021801e1cbc0cc802080cb1ad421c40598eb21d7438c84eb0671008600780ff0042258402c8041077e18aa02cc96526dd008607f800f1352499409787610ae21f5c010814f265e283c1f6805912ca025c032833312720a041c7802280b3159c255402192c2003e01080ff00fa003c397926525f60c8409783e900b213a4275809901a64dbc1e5830b0742168439380e7868609d2069cf99077e1fcc00f884081331a2c2c4405981fe49940978321004201641138f9928621c4c94689aa80b3008403e800f24ca0fa447380ff025e0c8497d872f013213b43ae87170e3a1c844d1836f149a08043bf880d00b223fa04cc02100fa003c93283e911ce03fc097837b0a5e15740698f310616260c07081e90b963c8c13a86fb1f1604641998099000624a204cc2971ade35c404c8f1a81a703fc03e855d0042003c93283e911ce04bc97d872f265e053c96c8a0f07da132421f80d30666039c1c88c771e461912073c7f3058e0a0417b40d3955a1e5a010c02101fe499409780d30c060efc4208f3f003e1fca069c0ff00424994097800f06f601f4028880f0eba034c10a80e100161fcc79f84570d2903861278a0e81a703fc007807d0042203c3ae926506f64dbc99787d7141e1fcc72286d11e7e116c2ea88631e1a154488a815d20a5008607f807d001e008404bc4ed0e2e497426a87210e3a2b3c19b812f026e1cbc1bd89a3047e08041bc883f101a48ac2dc842b0b9e48547ce823710ca016403fc98113162644504898680b331744bc8a70807b0a5414c80c701b60a32010c0ff00fa2b3c273855d001e0fa419b812f0b760e241bd802100b217cc113821d030e019c368928d007a0fbc51b80db0192036414a8315029a31dc553864500fe017453c8003169d01fe4348a7d00fe000c20884171492468a03fc7950816464c8af917f04fa034a01ec6d10666154403f8bab238246bc851905308e200f4228897123e101fe82691cd2142458413180030c7a0382033c5df294e1d9430240598aba2b3c09785bb0e5e138402c8a3708ca1a5489e8f3f047a1fcc44288a5100620c44508809007a10240738cbb012d016612b837b0b760ccc02c8a0f00161b442a891cd238246bc851905308a211c401e91f080b3095c1c4826d15d6093c1c8836f00161b442a885c71e46019c8e690a32306466c8ea8059222a01fc15e829f037d13861bd85bb029e1f5c99787f3141e) (ReplayFast.packedGroup 6 0x168c5328a3a806f003c0108af3006e26a408e403780422bcc01b886f1b8d00de007875100422bcc19092fb0e5e00dc1168eb7039602347be8dc683bf236c2c188dc83974bec190800f0ea20084579872f006e08b475b821906f600f43ef950103bd00de01092650256003c579837b006e089c4af80cd019e010436a89a90182033c2638041011a1be44d2856905a100de007802115e60c8497d872f039626a4043808d0ea23adc06080cf098e11942b480371ac9072e97d8321001e1d440108af30e5e3adc1bd9265025607ec4a187ab25b20ddc390834923ca146c3ae89a50fae459488090512356072c12f82710d0a212a0fdd2fb0642003c3a8802115e61cbc75b837b0d9e26645d481df874a17b44d481cb8da226942b4800b05021aa20cbc72f212e2b2c14f82cd122a0c5408380f914764b9c40585050a1a0cdc4a1411d8ad20f1a01fc08d010e0a5c4b9403d843208ac3664037877a055a010c00f006e20dc010803d043e08b416283ca807b008401b800f106e00fa010c037001e499497d803d072204740108f990e5e1eec3a8832102ba267c51c84bb005e136c1a4879f049e2dc20aec55712ea2f74310411d8ea20c843978e53043e08b408e899f1472136c3cf810300d904763148974804300dc01e800f0ea20c8497d92650e5e04741a482010042089c87e85df0b6e017a010c00f0ea20c8401b803d023a0d241009265072207c41bb837925f620dc397932f049e002c0cb899f050e009c01784db0b56116406e879f12ca172c249853d004214d40ae86de832f1cbc4ba812f09f22f748f5411d801e0e440f8875106424bec3978a390682134c4ba8f2d2452180469b8236807b0e3c01b800f0e5e0de401e875106424bec932872f133e017c51c8027069209b47cb85df0c860d942d188c0807b155c4ba803d17fe1da201ec557073d00de01b87130eb200dc01e803f060a3c245f580f706f207d201fc71f06720fa42d087630e3e1d8411e883106720fa440193e1120620640cb87f300062b44520827b14bd00f601b871f067200f41e5822d0ebe0e241f48a55100614ec45283790b6a245c01f85a11206206201fd3e10ebe065c2e08ac106ba112a01ec0370e3e0ce40268227043e25542d0871b0ec209b4034923d0fe644040054037806e003c1068a94806f00f4162803d043200dc349821f001e1d4419092fb24ca1cbc01f90410416047451c806c823b1d44081840880bb3b0c0e5403f807a08b410f87d7043200dc349800f06424bec932872f1e5a04bc0c0878b160e092429c805d0da24eb4234877d0b6643f463b89fd07f22af201ec00f0ea20c8497d9265006e1cbc01f81df044e00f418583750ad207ec75b83cd005604745b8828083bf1d44190872f0816025639784d3025e48a44a1881b046d00f601f800f006e1cbc113803d0ee616ac4cf403d807e089c005821506f6003c19092fb24ca00dc796812f04924eb42f883bb074e025401e8a2f157a1b441fc81df14f10926342904107b900fe01b886f06424bec01b800f007e1a3c820824885a3007c04586dd05ee284201fc32125f6003c397803f0f5608dc9ef89ef099500fe190800f1332009c4cf815f007d0926397824882ef2d6c2be8b74815f47041ff905280bb003c02e890710de1cbc09b812f133602bc1f591eb04322952057c3bb029e0f8404a8177013a02ba04ac46308ca1a4c34282d080bb0f9429c83250b6d00fe08d9338806f26a4007875106424bec9328095097e1cbc01b83a5007e017417e8d730ad2017c51c921685fb003c04a84bf24ca4bec01b803f00ba1d44081411d915215ec4be410386421cbc02f8a391461017619087510e5e0e942698f2d025e48a423f84cd23d6022c046870f02be167430e93df0a26055c46c810b131100fe190800f0ea21cbc1d292fb24ca089c10f8215081a47ac6b9812f09b614442b48526806f4bec932800f007e025425f8037001e017493284030ea20c8439784d3025e01b4914814b0206257c11680410f89040e0ad811d153207d412a810318ee1ec208ed2fb24ca04bc1b78377251a047463b8b330aea2cd208ed28d02b608dc5d58f890566148c3688551061e0bf202ec00f25f6499404a803f064212fc79685390806193a01bc227012a103400592fb24ca003c01b803f8276009c2044037812a12fc9328403043e4f2c1bd8321001e3cb4097803f245e2a6436b80370182032c0fa403786f6095c97d800f09ee0dac1ee83930aa2428c8e091cd006e414a01fc03f04da0e4201fd265025e0c840078f2d09a6089c04a821f097e100c9e5837b042a1d4497d872f06de0de408e8ae907ee00fc88b86af0b6a033c24683dd11e601740efc55102d6452201fc4eb0ed21a54336865f00ba00fc0b581de881b087c1bd82270642003c127836f13324f7c00f8a3902be23fc08d8a1b142a287c4ff91d7152d100e19982e510c50c3e4b89052812b003c3a1800f0e5e02541858305061e499497d83210ea20dec201840b8ad228e425d864b00bd1026397856913b1100e3a883210e5e134c796812f2452250c11b80cf0d1225342f084c115a502561c881c5001e1cbc54c922f03ea2e8406084030ad20c841bd8f2d0a72038201bc0370129100e1c881c503ea0304917800f0e5e499497d83210ea20dec1e681fb02920d0426991f308fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4e420d2c00d03a60e7c3a981c70a6612dc3e881a4838f00340e9868b0ea6003c2b2840f096e071c3e886ec881f0e7c007840f0006230c0ec87571106211484c835b118d103e0e987d100190e9e1cb8417061b0c342284397814603e422841d3873e0c84006800f0e5e0e5c1d383f50ea2134c25684730a5e4994097936706d6103c1cd8bdd222e14a43b291f703a512b63a88307010a0572239caf300065054a108dd310c10fd61fa839715e612b21fac00f073e0e5c1d381d907ea000c3ab888910aa220c4228af3009628044bf847306b63432239c5870ed62b221fac00315e6505443083f50d461aea1d3c397074e2bcc007861709c10e9e1cf83210e961d7c1cb80030e5e133412583a70e5e0c841cf84cd047e0e5c579800309ca056c0b4804b0eae220c444884510aa11cc2c38579243e2ac2239ca1911160f5423944e5872e2bcc00784e186b6508a1cbc00f06b64dd20d2c7530a5e069429b87cb1a0e0e5c50985cd0d4609ec2c5885e899b1d2c3af83d724ae268a253c28102b5128e23781b688e305fc33c43f583b21d4c3ab888123be25ac6f941d383a61bb20dbc3dd036e00ca1cfc805001b0c8425183f50642000c2518471099a003410a839f094e133e01585f104e23cb2253d265042a04bc3a8800306421cbc207827111e5103e26984a6873f1d4c006852f094611c42669265025e04dc0078af306421d84796840f07ba1a140609367073e10442c5849921663f32266c00d12f2089410a800d09462bcc297883f24ca269c0b284ad8aaa14f2253c52f09d911c6251800d0a5e0c84397875f0e9611c430b8215044a12b421f84a70b5623cc42d44ad8c2e4d9a238c3210e961d7c251800d00061cbc2568215074f08941d3872712f220fa1d3c74b24ae17c41d083a708e20a0a263c541138113068ed86e512161a6448444ad801e128c579874b00060c8410a8225094e009c06080cb050607cc0a6826f0045129e190872f004a00bc08044a3801e0034246c35b11ed0e7e1cf867488e314bc1378a7502b505b63b083dd0066454c33b867d0d960a4a006c321001a05b41fac74f049e046c3b085e723e505b6007816d001a2bcc00183f506b626bc468873309810fd6579835b062e272a0dcc3af0c5906d65d6841082db1d2c3af800d15e6000c190800f0e5e06d410a8225037220fc39385d702da03ac30b89208373000c01585f11e5a22d40dc85d901d50ef60bc9128836b00345798003036a22d491c81b9917615ec4e841b5844a0034190872f004a04bc19c416d86b62342075c5f7109222242468756804b1d2c3af83dd0e4e47cc125883e801b0c84007872f24ca003412793df0236073c50387610bce03ac4cc9501019e182c237400d864211c410a9265026204ac007872f02da1c0c4da83810006003401281b4801b1d8c00183dd0fbe07643ab888311121e241de81b90eaa0034253883325910ef64228bfb06ca05520b6c00f095a11c400184a302c205b40dac995223a0fd41de85770369058610a9265026204ac34290b902c206dc4da43f59102477c44487891a2e0fd471544c18eae53c4441884517f61f3a256c003001e128c22d84ab800605b41ad800c894f2f3c2bb8be482db129c39a87f902da15dc2f244a78eae53c4441884517f639dc2bb8e308947055491c875482ab50742bb8154891b0d6c4f0448594724f7a238c00f07d30d6c1f444658bb2184a1fac3f5287a2f449518bd688b71cbc78a40058d0a1d1c3618005146e060a18bc685062d115e74e8df71d323a8c9b98e7288a344fc3dc444b8aaa256a21fc4d302ca269c7a241f9a8ae07e421ac0d7052a22c2212c4eb009d106622d869482eb05d43ba846701ee139220bc4b708d623bc3ba426b960e09aa027c01d009d105628a934e882714bc66882ee8823071c0f985d4881f17bc0b0439d826e232a0a3cf412072051c1f74327878a0c9a0bac39d10b205d40a38fa284d71dfc279425fa57e461c908825f08ce03241dd8fa284bf4afc8c3846a82c30f7412f808b04d505660ac816102de43ca206cb8d07e2461c272440b9c7e15dc74243f587ea4cf49a044098e2e1c541d644078bda06de0db81ca87ff031c06486d684bf1b441ee86710cd6033412f43fd8ce60a621face411c6e38f21f0c3f5286e0f848d483fb23410fe68a4838b23350fd63f287e7234e0ff48cf43e1880e0fd48db43b387c20ecc71643f7948a38742bd8aa087d326b44e943b387660edc6fb43e1876a0edc6e843cd8f06360204cd1d701310ef6001924683c71c840f1883e873f07142e743658ec21f3217bc2f70ba252d451542f7a0720bda19bc5610e8615a2192c3eb1dee241c06d8210862f1d84937430f8d02148433b430581ae031418b407d87de12b403e42fda1323c8475342f7a9620eb2166c7490d9253da031c063136227c429889c4853f3e2429142978526212a143ca910af63792139c3db016909c63b086d1007609cc3f9425f8bda09ac91586d683f70f6c8e841cb88663af20dcce2b0aee39c20cbcdfb0b0e2b3208ecad50af63a1201bcd21037218242c68e5e801f2a240074021874a14a2007c00f0e5e008497d803703de425c565837906ee04743b2870d01f20c6c06e88a70b4628ea08ec37706f22b2c84b926502560c84397876912be0a7c15981970d9e260c5d480dd0bda) (q (ReplayFast.packedGroup 6 0x4f7c0e480250296087c006800f0102022c04680c108de2314488895312de277c2e481f303b605e48408a1481030084190872f001e093c9ef814b010a265a03ec13707b100960108321049e4f7c0e78a82804326a40108227043e0094006872f00fa2bcc17d8093034d01f6010821524ca087c19181f9001a009418b83f680430094007872f0102028c07980e7064249941138751026208540a3868b02c2403c4da820b0ad201f41e387df074a0974010935d0966052c2da4161866e00920a3c00f001a028c0b0821f028d058604080e7043e028c012880502c105ae3a4875f04c61de40f3815b1d6e16b4957833281e7028c0128081001a003c073821f24ca089c098812b042a128c07980550d16499409583211e7e067c389828281e70f6c0798eb519d6303c74f8eb106e625b2079c0f3176a352c6ae8d51196e3554790827b1d52096a079c3db02d603cc0b78eaf1d4e0dcc972416f9e42210c42691df0fb64a8c8ec8c1281e70f6c0b580f31aae1e3c752827b1d4d03ce6718ba501e618c4872943c81cf087c07380250fa2028c006800f028f089c0a3416b99ba3a645fe816b1d39051e0a389d7081615dc73d8cd717da3a040b5c2e30069051e6678e35028e347a073c45b0049028e01289190103028c0cb80e7043e0034012818f044e0894040868b074d028e0cb80e7001e05ac932816f08de04dc051826d049a08543a880250d160c8410f872f038e10fc4d38a630966014c23486d9007645c2051c2150ea200943458321043e003c3978349259e11bc0a580a3038e10fc531808509661054234416ba4ca08940b780e7043e065c012868b001e05ac25b839702ea11aa0b5c21f001a003c0fb82ef0ace097c2d78037228a05ac827416f81ce087c012800f02de49920cfc26d0c3d065e00683f7031e039c1908197001a0094113800b042a133c99c8557087d065e932822701ce00340c783db0da2003c10f800b26721aac2068305049a09b462783f8831f039c006926507ee009410f800f02df04bc09b82150945039e07387d10049039e073872f0f1600920a3cbd51c5a38fc71d82e30c621dc2079cce319ba3c8467540e781ce00341fb40e7801a03cc00683f7001a4ce4006822706420e0c3a5875f004a003c39783852632056c00581c3031e051c0b780e7075e49940978f1505060bf413788450b7e0ccc43984c114c905be56a8ceb1d0a1ecc1de414794de35446968cb7028e34ea073c5fd108a21cc42687db0ffa210c414874b0d5609e4073943d054e1a5c3bd858b071a067c55a8acd155213440b79266831f33745628e991ce639440a3c17907aa44a2079c6172671039e171827881c31a0479f40259352009203ed2cf242100960128af307c101666fb857f1d1500964d4800d004a1cbc02c8323042a087c7a881f9044e066429a804b00fa3a940cb407d9c02161c56b405980fa1d0c02c407d88a201641068059001e0c84006872f044e12b4a124059935200343c8800f001a009403e822708ae499410f81370856085441f812f06d6063c190872f03c65094143840d0a7a039c1ce8885028e038414191530806105c2e28341128201640798ff120563f7c8148635282d03860a3871501c21022073c53d064e14fc21288df0ed223cc0da86f301cd06d60da85cc850f115c1b0884510e60f6c00589cb0a6a50f44fd41e388ae14f41da828681c30bdc222843c81870ecc23c407d935201f4228406580ca0c3a03ec76107ea00949328137001e04bc23783dd043e089c3b08321001a1cbc10a807d03c61c9c3a2800b01c200dc2d784bf0ace0bbc3ce80c281c300943a2800b043e04dc006800f081a0384182823f068e008c20b8dc11b5e37145048db6860b09d418288ec804b00349078791004a00349078617284911460068790804b483c00680251be110ae50a88c512a624444ce88ab13bd009611380250ebe003c397842b02b64994190874b099a0e0c1c2890d038601841378403097a037421ac1f3003e008a215c21f004a089c397893a882f172c9098402804b0c84012920f07c1009619c800d0e5e04bc09b80250822482c2ae891a88231e1c46243f58d0249ba1f5c2870b0e15e455a43e1801a45621cfc15b0ad212fc1f583e086c317ec7bc85d91d4d01fe03f84f4834f50147164047834e011c2ea43279bb215e47244279948215ec5f6426b887219f2006c21f044e0032070c0e1175a0d8420841a5877e269a0cec72f064e51d208dcbdd0339038621580d90ce9003600680e102361d3c12788ce81c309ac0d28f5106420e7c10a800d03f20df41908215086a0e04381872f0a3e09e444f85d10b46244c070426b834a0034397943907e9074e3ab8883108a17f4a788bfb1bf106961cf80030642003400781d3034a09ac20b80290056032c2f880851e59105e57987510d160c843979265026e04bc0e3918700a60dac1dd84690fe645c20e3d265025e04dc0e38af3001e0dac1dd9505259e028a135c00d03a60cdc4d0826a866f1a2c00784b71e7e2fdc37a426b801a074c3458003066e3ea479f425da2e209720d2c00d03a60694579868b073e003c20b84b70fa20c34208826b026e10941cb88e684d72bcc00684b70d160e7c3e8800f02ea09aa20bc1d3034a2bcc3a9800f03ee159c52b8017004e03040659211081f053405c41c78d16) (ReplayFast.packedGroup 6 0x49cca35408d811a0094011874b06421d7c006872f24621a541158219176203bc095813502d643f41eb40ef8ebe06bc5dc802f023e069a046c02500461d2c190800d0462248c116837b06260454932812b01de023406080cd019e3eac00386d3098a0d24141877b0a1e0b444d0803481df0874116874b06421d7c006872f12be250c1eb80ef02d9045610e822d0ebe008c3a58923064208c43979231070a17fc39386e301c204540b6c06103cd00961c088050e5e0d943af872f19c21cbc011802524ca04d43a5875f06420f3c098800d02ae053c0b682cd073d05b600681c2804b055c3a583210ebe1cbc118822d043a17841bd80250e4e04ac08f838528d5055e3a583210ebe003439792311e2a1a1c3418bf101c204c411b87ab044e00a41a482830a1218ca09dc00d17e204d4070c1891772065a069c18f0fb902ae5ee81a6812b141c2ce406da94e089a012c6830049017e300811a804b01040b6402387020dec01187e901a5008e04a872f0642008c036825101a608ac02e820924ca1d2c3af80ab00be28e43908025152902ae055825104a61cbc19089370ebe00347968617134e186c0be86930275034e011806d012a4994055800d29d102ae3a583210ebe1cbc2ef894d0462017a02ec68700b9025604a87e900da0c84242800d004601b404a822d045608643978321126e185c932812f134e48ac9ef808b010e0304066837b06323eac15c8693098a104401186170e960c843af800d02b618a49b380d30a2604ea04ac023064201b43a5875f001a02ac89d86b9012a1c842ef822717e20134028899f0e961a8449940ab801a008c03680e117e202ac4cf40e186421d7c03680230156529c26d899e81571d2c190875f1e5a25342698617044e04dc0bd804300a224cc32d85d302b502562858517272501b6006928d00461d2c190875f24ca01b42b6834906f6052451c8f2d09a6185c1ba80e1087a1fa40fb8207009a00343978943046e02ac060801f268618047d58c7703ba0b9c46d406da4ca008c3a583210ebe00343978095009a0864116834906f60e0c0a48a391e5a185c03685f1074a110409dd2c502b612fc201406d80da0f7204ad26500461d2c190875f001a1cbc1bd8313027601341a48383029228e479684d30c2e0254113894303ee05d430080c1019e007c0cd8fab098a1b4c63b815713e60fe209dd26500461d2c190875f001a1cbc02683490a1205242898a39044e250c30b809502ea23fc9628a930805045e94584a680db0304036411584621d2c190875f0e5e169477d85710ef2033c2d6933512bd01b618c8798804749943a583210ebe00343978023009a060409d805f1472009c08a8117044e20f40364181809a0e0c3a583210ebe0034397812f0506001c10083852276151c91585b106221fa411b40e18ebe0382011d2650e961d7c39780230302013409d805f022a177c1bd82270f16078a04bc563012d078e1f4879083034994011829b001a43f4932800d0e960c843af872f03020454087806c83031d2c190828282fb021c06089cc80471cbc3af832124ca06042a3817d026e04bc011821907ae040413780c1019605341bd81f30171008e0c09265026e04bc190800d0e5e139c0ed80c10196007c7d5814d06f607cc0114181a4ca05f4116812f0e960c843af800d0e5e087c0f183d700da001c06b806082fb499409b874b06421d7c006872f044a08540be825b04ba060439083d2830304dc097874b06421d7c006872f0e4e13b49fd85e723da06040ad880d0832218a12ec72f0ebe0c84932825b042a08943a5825d0e4213a442d82511345097612d821524ca04dc09783210e5e246c0ed425b82fa089493281370e961d7c11381e3801a135427492c503c505f61bd821503ee0894932812f0e960c843af872f02fa151c2ef88411346032c137840e82fb4994097874b06421d7c006872f02fa1c9c26a88410902268a0bec17d24c90856112800d06f6499409b874b06421d7c39783850cea16a49628215054a056c14087c9044d0856932812f0e5e1d7c19082150a8e0034962837b070a053442080c108690856932874b0e5e1d7c1c28321025e053400682150e424a344d142158e960c843af800d0429089e006872f177d05f6006817c844b1cbc3af832124ca139c0068137043e4feca538236843f4994006812f070a0534273874b06421d7c10ac72f00d907e6013802b09b9079e3908321001a1cbc4d182d704a9025e0ad87d7012d070e03b84c903850316062833081ab035409041e382b60a04663815702b5076e3af8950839f179ca01418f85be356416f818e838f003414541c382b614cc2af8aa4836b343c6aa84231a7500d61898c770069069e9148f0e833f1b2c36480dc833b012418d4197809252a20c7c2e1176905e61ac8e6482eb1784020819d0ae105be299855f1b7a331413d916a82c3179c3a3875f0c162ba4147844f005a13720a3c22b04320402079cb4f0b0e28d2073c5530a822d72051c5751459024e4f3857b0b0a2d4201ac035171502065ba8581146900d65c38b8115de2c4c3ee80348043247c4dc400d804200343b1870306461d3c12793df24ca043c4cc8282804b1d1c5d785a512890036010925b00420c843978025001e093c9ef814b010a5404006808115e61b3c4d8857713bd02061908021049e))) (q (ReplayFast.packedGroup 6 0x1ccc44094f123be073a09dc753092e000c10f813b051e1d3c12782fb0f7a159c949817d1f5212948e491e7097d0bee3a984ff0d1a1474467845f1ba61a9a147c00305f61d4c10f8b97027644c444188450bb24a4c89089930ace13fc24b816507da46ec1ea83470442084c147434783ee299c8a34337870e49f406c870682f305e405143318e5a1e2a158c733098e26cc2a089bc82df2b2c0f7816f1e7e0ac495b81ac808f1a3410c92650e5e3dec183855724de10fc023936111da2faa130c2610ed10c9e104858704610c8e3a883211472193218dc12b1025055e0f2815686330d741aa8b02862300a400b8238861f1a340068b970e6a17643a992bb00060c3c0848549076e450c3ab430f860e0214937430582924f7a17ec355127d0bee16b821e85ef49f499a42e79126243a16fc26d01890b5e2be810885ab00343a984ff070a0e0416183830ff50b4e44188450bf90b463a787610bce28fc8f987250d6d070e41f81c282d305a4a78888e839f1a9c399874f2176073a075cb970bb21d4c95d8555000603aa166cf7726410af6732834f28a50ade497857512550ab61dd92c90866208a0cbc197077610cc1568468856b00341aa86f083230d540c842a786aa27b2125c647069e064210fc35b043d00b6016832b04960a0a152c5db085104460508f17022206b214dc68508ce19dc75e809b06d10a56109822113861a92136c0a104da39a2147c16511650a2e3d48f1a850f534c63141118222395a136c1eb03ca0bfc87b828901ba10c47be8045117e4b249984115806211fa058c713016100c6018937081db04540764267a7ee44c2131c57b1639024e4f683530125097e12c8a08814727942c080a284bb3d440e383232731096e5fd8659108502ce059909884830af48df415d8ec20c843a8872f02b908c61ad835d1631089641d9130843f0d5461542158aaa4aea0cfc3850e96067c3bd85a9144108261ad8a24840f1af41ac83e683f3161c31141f38bce23920f4c84717f5035e34080d705a611c20f3c3551929078e4228f2683bf0d543c041db8aae189a0e5d1df2691070e27786b708ea13b20d7c00d2515066e017863e832f17b40e5416589aa05920b1d31b02c5063e1e0826683131d8416a4181844e0ada0bec729100d05be15a816f035905d6764937c82df06c40888bb882db1cb40d140a9a236099407480a882d71a7483a41618fc6446c05486fb03d244fa0adc5831325055e3a8814909b653120aac4470bba4e2430883990ad6109a0a8c7530c46161c4c9414d929e508a09dcd25069e5212073d48506a6039a09ac721117a13ca08fc3c5077e235a08dc36f022f03b41bc8115977223249be40ef91c228ea076c1ef2231025e04b87f481d317442ea8557175903866f68df326661aea068d09d0ab6134c2ab814508b204e2062c36f139d02f632984e326b2055205cd11d2262271a04bc3530de102562a68454811b0bfc01d407b8d6627aa036c6d10075018e39988b8807f0d5462c4035891212542e640258ea6001c006835b06ba2caa011c76107e5001e1c080250046018c0118035000e1d2c3af803f24ca017e09583210e5e086406888f307523df201fc023000e1d2c190872f00be24dc01f9265026203440ed82510c31017e0128023006a1f441bd80070e960c843af800d0e5e017c095813502620a442b181db02361c4490c83a9046e0f5c347826f08c6356c046405f86f6008c012800d00be2fc41c280ee80bf008c012803506f624b400687d10626001c3a583210ebe1cbc49194a7043a158c299928b00be00bc08f91e3035e51ac8e18b8301ae0584152829510c6054400180d302de2f1a02fc68f12460c8439780ef1082017c6ad83a908c500d60128023006a018e1bd900e806b008c003803500c61cbc19089370079018e01a8025000e1d2c190875f001a1cbc031913b08360e1406285b10ac608ac7d580cf0922121c46a815b1df603b2031c035004a008c006806d002e00ac0608545045a018c47e8fab012d01b601a802500461d2c190875f0e5e08b410c806d0ac649941e7807b01a102360a68a0d017101ee397875f074a003408b406d95e6008a01fc0070e960c843af801909b601b201ac023006a00946e34035801a04d44918bf101c100961c0803500461cbc91882b30ebe2ec481f8e53004a001c1618383070a0c8400687fb137e009c01580c10a8a51bc03d88fd007e056c074882d0666077c04a8c76807f1d2c3af84dd07ae1c9c05e861b226e171c2534035804a001c1618383070a008c006803517e249cc1209255046e00a406e40358e5e48c43a5875f001a055c0a78bf102761a545f784dd177209041134025800e0b0c011872f24621d2c190875f001a08c449194a70bbe1a44188810d0dc6087430180e1004a26340608fab105a130c4ab8509066600fa012c6910ebe529c16183830aca2ee40fc887729ba2092003c3810ebe1cbc00391e7022a4994011812b001a0dec1c29273004a03d49a681ac804b02340119265026200343d58115000e1f441bd8025026a00d44d084aa822b49940118131026a04ac04680070fa20094190875f001a1cbc729816b0f560f5a046c10d000f49940118135011a00946e3800d0706001c190875f0e5e40fc7cc8bf101c204c411b84cd0052280a046c02324ca04d40468dc681df) (q (ReplayFast.packedGroup 6 0x5a20c6c15302fb000c1454169802232040acc4070105039e001911d11061d4c073828a82a70d54a2d415186aa44ca09dc24f27bd028e051835328a5041e08380dd096a0c52002c35b000a00341ae813b04c6082209dc005001a2bcc1ad835d0ae62c6a08ac4bd0d16026c78541098ea2156c84e8139065a05241a4824f01a104063a98623092e161c2c289930212155c2ad909d01a2059409c8893137500161ad8753000a188c2bd870481fb4f7c0878282800b0014072c10906b603f2002c005012f155494940058ea60394002861708be1ccc4ba83af0006025a002c35b000a042407ec5770e0900163a9821509be00541ad87c1032603942dd80030ea604041c0811513260d546138c150e6e386c4418845031a0ba400286a7012e176c13d9293076219a4332847b01fa109a080c35b00060b3444181010ea6117c3808f1a820321143a98497000604045fd87170e4a135c5cb824f050504562bc87048203211417a94270bf903f62b78362800b0e0400a8003000a1a140cf8b97097206e493640e7908a0bd42fe8123075e4ac47a240e5843e02fe1ad85750e0902ae9718774812f0b4c3ab409598e215ec52540318d8a3d82012c57f0b8637fa00ac015001e1d4c00a800708de00540078031002a0864932804d06421cbc0018025035e1fcc04a87df0bae17dc4248889091a447204ac7530aca06840df4031802a1cbc00181af0fe6479c00a800f15e600c2045c00d0b0e0822041c76103e5018e10c8197020100c60068326802b000c04182c5002a00c418c80631596245484b852f06f60de444d88c1263a4d6435380f70d0e1d3c2454063854e020c16280310632000c0b686a706f6426444d884500c500c60418015058a0e24001825705fe0dec4c18213159600c43498687277a0314045813d012a04a40f08733136623aa04ad0cd218e000407287e11ec62c2c861826f0682054c856408b802a020c17f8acb00621a4c34382c506f6000c2f981db02d2022c15882fc8117000c041801500621a1c34982ff159617cc0ed81690a5e088410981c28063020c17f839100620fc44324031802a020c17f8acb000600c409e837b058a022c368803b0ed23c1404b81e08117005404182ff1596000c018813d06f60b1404a808b012f04a47528268812b04f400181e101173c140d1403185fe0e4439687690fe62fcc4a540158106022c17f80ab002a1a4c04b40158106022c17f85f30622020c04582ff0156025401882c506320b7400a874f00060dec44d80971c72447405086a71112122c3c488c10dd6079424c811108d502ae0188083058a022c17f8319002a02ac3b286930d0e1a9c48d872d00060dec44d8733263a22e429780e7108a27e47a284d3224a383c09983af23e902ae041808b05fe4e4444d82c506320b74001875302da1a9c2ed869b1c724d5420981e310e500c604582b30322020c162808b05fe0c6400a85f306f6226c05584d30e5a0b743a78003006221e43d182a91e8a1fcc29784cb1c7208e4353817b017d02ae04182c501160bfc18c82dd002a1d3c00180e7223a38e444486a70f12179c9aa8697093628dc312408b81060b1400185f3011603f418c834b06f6226c0558095012e43dc98e82450062080c3538f1100660a2402881c0815703f41a58015000617cc05584d30e5a1d3c122928b0fe6132c08a823900a213ca055c0fd0156020a07ec08301160054432879b10ca010c12780030ea634dc0a883f10ace1fbc98781588117064400a8083058a000c045831906f6226c39980fd0d0e26cc35340fd81060054045837b113603f426987330e5a1d3c00185f3006221e47a2928b0a5e1fcca7884cb0d4e08e4245817b08724cac24d40fd8106005404580ab86f6000c07387530f5216bc2b391ce811721941c88379149d005604182c501160bfc00a408b863203dc1bd8ea51135005600a80830be6084c055869321ee022c0d382de814b1cb4349837b058a0292055c08306f60de400185f3056a1cb407e87650d0e04ec3a884d302fa13b4a62833d015505f629780b903a6220c37f89e88277076409d40fd81060ad439680fc802b020c162817d05fe00540c841cf89b61afa045c08b010e0ae200ac01501060b140be81a78e5a1a4c07ec37b058a000c052c2710ed1005604182c502fa088410985f3014a0ad43b287670d0e0e441bc81f5018203f441f827506860cec39381a700360e8400a417d800617cc18c887901ee099c29780e71e8a025207bc35d06cd029615a8083072208840528a99057228cc93740a581ee029209dd2ff03a502fe2f3848b04d5020e3a9849709fe020c0be813b01061d4c24b8003172e4a4c18787bd017e04242a483b7044902fe39a87530c2e25d422f83af0d3a4d6431680bf10860fec42784768277020c3a984ff092e04ec0bec22102a3093c2c88893060a1a9209dc21f05ae1d4c9498b97043e153c9358883108a1dac4c986930e6a176427f849700060af4a78817d0bf103ae34f833681071d4c24b80030be603ac12792930aaa020c0848565076e46ac110933115b217a4880408380064a4c2aa8753092e13fc0a8813b13261a4c198845f0e6653c4041817d8d4e0ebc0cb829482771d4c24b813b01d60544949855505aa11b4399845e82a3000c94985550ea6125c075824f02a21a4c198845f059a) (ReplayFast.packedGroup 6 0x32401d808f0e422562047c74f0e5a0034047810f028a11fa074c1f101d10326127874f071e27742e840b3849e10dc53b84950ba20e3c69b40af90ae34da034cc131d662b5c65880b319dd015e1bd93a915960de41b782ff05f20b249be870b0106229c5f98a3b0b3e124402b83db001602bc8c18a8b1b79015e3a7824f0c5e1c84929844d08c213ca00ac01b06f626a402d801b000a032499c801505fe43dc10980c4802b0054185868b06f20ddc0d486fc802b4ce400a811b09a63c643a8872d0be6015c36883db00163ec40c040578be6015c12782d91a6d015e12784d31e321cb4006830905f2484403484cb00ae04ca034c71b00d248f40a1405789a63c6439684cb00ae0aec22688e507ca0eb40a1d3532725015e2698f190ea21cf417380568237159c69082ef0b5e3e94099802d0e9e0dd436881fa819300146f8405b80360dec00d800500b653bc4d480c8822f16e46eb86ac822b0b6408d40c9a2b202941fb40c78016437a052c68515960de492982f90e16229c218829b1475016e00d805b03a2001418b80a481570de41bb88a70ba203a405540a587d6026e0b6836f062e020a02dc005003626a402d872d0ec217cc04d80a50f9a5092052c72d03321d4426980c7001637c478c80c9049a02942698f190d0a1cb40cc87510ec20454017814906de383c09686c1064a14b414981cd0d5e19ea08ac249075606da064c6850e5a1d4426980c7001a08ec0cb82e70e7d031e3b092288137016c39685f30332002c2b382ef0b5e00dc8e7405b80b61d8439687cd02da0dbc92d83eb01070b6408b405b849e1d843a785e723e61c9492d809b018e1cb402d80831e324ce202dc5e707ca10cc02d40c7a4b637c204dc24f0ec21d3c2f391f30656159c16881651be102162ab891501a1016e1dd83ac803726a4002800d0036011610a81c28037076400680050be61cb402d8751213a25d404d8277289e031c042804504121d8c19483ab17ba006c20f89f6808b003430b845f000a078c3518975075e4aec06886350e624dfc760899304f6108425b804503a50216183909d09a61d44396824f021e1644042847e818f0014006805b03b2026ca2782770c2e117c4ba83af060e156c84e85570f6a031c0f181bf0fe24434421856b0395031e002800d0f6a1a6c2ed84d30e5a043c95d8139150e264c09980850995026e396819903b2016c4ba83af001a185c22f80050f6a026c0f181c10fe1026e002800d00b607642ad84d30aae1cb40418165104d016e02d8005001a1cb4a27857b0af2188c20f899280b7001400681f303b2050c3a58385005a026c0f180c700b60e0c48680dd289e15ec2bc86231326045440f405b84ee078c3af82090e5a1ed4a2785791326479c95d805b03a5031e0068005018e13ec3da40c7833e03240638385001a0014a27857b0af21344311899302661a14453852f24da240495d83af0b161fc44159266813700141c282c307060374006944f0af615e4311899310ee026c0d881ad021e2ee20a1c005001a07cc0ec845f0286078c11c82770d460894a2785950af250244c98895096e1a2c95d86350cc50896002800d03c6117c0f982250f6908e600680050e5a08e40cc87b48473003422f8005044b513c2ca839507aa4aea0a1c00d000a17cc3a7802d0286513c2bd85790c46264c25b861f0d1651643e94143800a003411282770bb61d3c016824f03e6117c39d87b50d3608e44c9944f0b2a15ec268876d0c46225409987090a5e0c740a14239801a2a1c95d42258e9e00b4127872d001a1d842f391f30a561c94a27857b0af2188c4c98f19010606dc1dd84331ef908562bb944e841319bc65b41f398f20d3469641e383c635420f2c575289d078e1a68ca4837f1ed40df863106fd04ce0b288b3078604cc27a41db8cba35120ecc005001a4da4002834d1a8a15d469d41d3973a0d345da41c3913a347a087c32d021e04ea0e0d269108506fe6578631194906e6438943c82f728dc241846882b31a2c0d480dd095e1dd204cc0991d2628f46e0408f8e5a05ec0c040159d2a15d47444005802a001404785f3002e00a411b408f811e001400681098ea613fc84b80e786aa228c2bd892a811f00140068355056d0016002800f0212023c07380050a5e24541534109811e039c00280150212069c1534109811e0a9c047800501ce00543a98acb122a0b641b782f906f203740768095914e28ec2d18564811f00542f9823501ce0014047852f122a04241aa85410129023e00a808f000a039c0d3835506ba288c2bd8158834f000c565837b06ee0de444d810701dd023e00280e706f600541aa808f034e000c0dc8dd3002106e618b8780834f0d549ff408f86f6000c565891505b20dbc16e82f90aae0de406e932101da4df42588883062e023c51d87d50022162c78d878d0546307a073c005001e039c0c8c355050d039e002837b01ce06361aa945281cf039c1aa85532929039e073835502b215d40b4c35d15f505661ae8af881cf0054073835517322e6a073c00506de039a0a9cc811bb63212073c15102a6039c001911d11060ba4002872d031a134c78c81690aea30640ac81911921056600a8003263a4d640088159191905a62698f190006447444182e9000a1cb460b8169190a0646185819906ea0044492803a82d30054001931d26b2)))) (q (q (ReplayFast.packedGroup 6 0x9bc007804f00c61d8c1e5888524fa313c9ec80c280c708ac93283211472003c00e869f1042267c3a7872f02060bdc1b682af2279011e9328321000e17ac962800f008e0f2a02fc023001202040648321001617cc25d874f064242742f584d30ab6057c2ab92c5029e1eac8b18a4313aa4f2a011c0090e9e020406483211352002c00285f300462bcc9328131021e086407e826f22b20c6c02f84b70795008e00480c9064226a4003800b000a068c031926501fa094c13780a714722a340118763102e313c9634023800a26a406c80c91ca6008a053c0c900c60c84004926501fa09bc12981a313520014040872f001617cc0a3854707960fac1dd84b70b32239c2178a9d05e247fa031c0c90642002c2f984bb00120324190800b0be6499407e81370f55002604080c91352001c397800b000a003c0318af324ca04c400480a7035a05dc085903f0fe6241403c40a7819226a4003872f001600142f980b7035a036406b876317ee4b3c93191ff1f56029a06bc7bb0047160c0e040098192018c93281310256002c004800f0ea20c844d480070e5e00142f98199004606ec0ea84d90416047401e820106264b1463b4063801603240048063064502de0ea80d680c7018c00580c90102002400789a9000e00142f980b7008e075408540b78102018c00483070aae156c269909d0016032400787511352001c2f9818b029e089c3d59163258a4b3ca208a4280c700243a8808101920c8400585f300c612ec397909d025e134c2ad802280c71a1c191822b00c60572004c9a90192001c397800b000a17cc0d180b715e6046c389800901ea07540bb87bb17bd03d608587bb17be07042c180d986ae347a004c5f30016032405b811b0e2a1c5c93281310256068c4d480070e5e00140cc81bb03aa047406c86870432046407a8f03038e0df400440f58d0e056463b80f5050a20d44df4159a65a0a7a06cc72f033204c43d58313035d02de0d189a9001617cc0d880b7099226a400280c9000e0c8400580d90432036c3898815021706ec1ed811d037a4b6c0ac8d5c81b326a400280c9000e0c84397800b0be6035c0268bf1029e4b143d592d905061c4c3dd80f3037a31dc78e8ed30876042a06bc0d3062606a205bc9a9001606fc3b081b10346032419089a9000e1cbc00580050be6072c343822b0432036c38a8a1d039a1eec937801d04ba4b3c06b8fab070e036421c80b70cee3e2434b8c77171e096c5c041cd8192002c4d48007000a06ec08e83571aba3a946a841cb8362068c06489a9000e1cbc00580050be606640dd81cb023b2e3c08e8b8083971cbc0cc8313009a1eac0d7c1af18ed07061ab8d0e82ef18dc0bb41bf8be61322040c1a3010106f61ab8d5482ef0d5c6a8408193520324005800501022bcc0bb8357261902064d4800b000a02041ab9432837735641ab8b8a80fb04bc03e41a98da206a20acc1591aa106c693280c881fb1d3c07e41a987b6466a0d1c00f0191029e05385a082331d8434381fd143903561a8893c818f031c63640c98192002c4d48497058a0352064c1a30232032400289a90016125c48a8a590af6321a0d1c005135204640058b0526a2060208cc3510192002c4d48497000a046448a8175946a15ec5b540c9801626a424b80050be606a40d1819d0c9203240d88c6d01aa065c1db806b03762b2c1bc830306de01e41e58ed502e906ee09e812721a247b47eb40c9834600144d4819d0c92002c24b81a90aae06c463c80c906f605b4658886d002106c61a881a3801626a400281a3035b2d6c2bb8b6a834726a4005800517162c1424b81a90e5a155c5af80d506f60dbc0d18b8f16262e1c39d831f0bb622e438484d116d506a64d48005023206042ba819f86a2321a0cec351195d065e1a88c4883030d4464941199352002c002811882370c8408d92650432036a0bfc37915964df4050819c82870d440a14145828a2bda0acc6490d3a07a443a825f0dcd05161a68b1a82870d5c612412586f21ca405086930f86252c386411d83822fea08dc32117e2045e9468282821f0c84932813102561eac14140e981d20d5c1a88c2a81d32bec1a68b1e81b743f499b828281ab002c064c5f30469006e1bc839103d60ddc00d400b800a17cc006800b003e26a449e84ff06de254c06a9097118a049406482ff0f320a9450a40d5800a002c4d490d88193005c014823a818f161452c4095811a1f0a047c32d121d01d61bc81f51eb20884352889309b6052406a4073934a15a4063405b86164c7c7a4404386161cb43a782c510ca06cc021818080770ae410180c480371a0406e817f264e084200ac5af006e12fc04c82ef0ace471a005c01b001626a400294ef22b20fdc565891506f20be404a870a8017016c00d801503a20e2412b80050be6015c1f5806900160a7417f81bb130611041c88379005a1ab401d8beb263601d40628495091e2fcc039880110d6229448b883110fa276c0de824080d30034042909d0ab6043c09c400b8be6015c1f5837b011e002c185868b061a0de40ac80db022d002e04785f300ae0fac1b7837b001a0f6c005811d00d20dcc1bb83790ede229c44a8897113203a417488530f121b9c16e8d37047e11947538c0512ce338a047c5f300ae0fac04780b38616187a047c74f049e17cc02b83eb06f60ddc1bc88a70166) (q (ReplayFast.packedGroup 6 0x1c2c2d180ed114e28ea041c837000a2b1403480c880af006c041830b06f2015c04dc3d1096a12f405740838036015c4d480d9014e0dec041915906f626a439580a504e61f62041c36f1352026c04140a780ae26a405383f6816b159409381a1027a02d2053c9a907d60dbc1bd80d913521a3c1e0847d007e085c3d283db0da20a6405c8a8115a22b3452f8aa9014e290205cc57b1c9215ec1ed86d108fa1e9474082791cf636740538cd680af006c05c891500ae2aaa05cc01b017202fa064c5851c5902fe00287fe817300140e8827c816f02449e58000816b0f6c36890e08107020c1ed80b50dc1029e1ea80a6807f1a3c10b836f06f6178401f405783a2026c02b406fa63a1a9a032c0e915dd017e0c08b74804702e45bd401b8046006c02f805b86ba294a011c02300be006c1aa8c3e8047008c1bd806e80470324032802300b601ba011c0c900ca006c4d4802300e225da011c05f069e26a406480650046006c038894680df006c4d492ba80cb017c00d806f0192019402f8003003602dc6238c430d3a154c6ed85bd178502de1aa805e80df0d54625405f803626a402f8da480cb006c4d480d92575017e00d89a912f500fe1bb82968037050c00d803f00ab0d540b4403f8036050c01f821e80871a2410b872b0ec2178402f8064807f26a401f804306f6016c011c37b0262008a021c01b000a52340a1403f8036050c02a83551921006e0a180bf06f6050c01f801b020626a403880a3028500fe0a180550632006e01f8043135201c400d82bd0285019610b8a5b1a2223c42b8401b807e006c021805b828e014e11481508087050c02a857506aa321201fc143000a0d542ba8c7e804b1604281401b8286009401f89a900e2006c051403f8036040c0a1401b804a050c4d4801b026201c4011824b1352009400d81310046050c03880f50299008e10b830b06de48b41e88489004604dc36c913f059d008e038822906160f44029836f0d124eac9168217025e047402d85e100c9006e0128143000a006c011803f049e1d3c18588651a6e00b4037823a8047009400d81430a9e000c4d480050c1e010c2b38fa88037006c011403f8afa043a010c0b7193d006e0a18005003615d4085401b8b5e050c012854f000626a4002830b06de008400d87a90ace3e941ba80e0804b01540a183190286000c2a780551cba1d5c44091df007e1d3c127814f0bbe519406c845d0d2e1404a058024829f00143d7403f80aa050c0a789a90afe159c01f80d72539053e001854f1cba1d5c4408829000a3a8474b8e4f1c0639c20a1c1431352053c1bd81da82a3093c2c88893137602ea0a3c7510e561a24185836f245a0f442448147277e13642f182c10312016a0a3c0bb14b63722098c74f286204c40a3414f828626a402a8e93000a3a2c0389338828f1d3ca18845d00a23d6a0a2c73b28124a649f3404980924fc20a1c14313520dec0f24143800a26a402a87f71d9601c4a15407b80f60e0457441378bc20bb2098c24f08b904be3d3867107fa4c2a08ec3c103fd015602a835d00aa26a40c080550aea26a40cf40e986a22e7205cc351193901564d480e900aa2dd41aa8afa80ab03a402a821f06f601540c8805502a203a402a812f023a1b6c06c81e702621a740c681930e66134c26f800301ae0f047a78f190a5e085c09a812d0172376c5e183ab036e220c444849d0d4e0ba442a878902a904be02a812f032104c61aa8c8c825f04bc02a89a90ace035c0a8412f80aa03a408ec0052919015607489a903b603a44d480051d16047402a86db01b20dbc7478cdb09a62fd499c8df11e323d3c10b8123025a06dc3df8e910fda2174107411d81d226a40028e8b0ace015406b8df081b30dec06c4103800a027a074c9a901d215d45b5835515f103a60748575020604661ad8704821f319468b410ba6da5152081c9a903c903d62b380d681d7101c05d40e986f6032425286db135203642ba80e926a2153c64486db02a503a64d483550aea3a242ba86db01b203a473d84a50c761a7437288730fd615fc2ba80551d9637947a783c1026a048c1d5834519ad03a62ba84a506e600dc0318e7a81b3093c2ef874f0e5651942a5852b2202124c05d839b0ae229da06bc1650cae4572064c00528aa26a41aa80c3800a50aa05bc3551d45029e13d917681030b2c722860480c71a743d0404fa9be31fa023c047009d00be074857d0286051200cc019005e052426d80ea80c3013c3a6857d29cd017e194860500a21f7a027cc8b069a34fa023c58114a216041a68a6c807b1da409e8811016a0784094869b02c5008e00288c2803b072403081aa80170014010400999160d445b740058be6001400589a901920024014801711f208dc00e8401142a008c1ab896e8047007c84c884510e6001c50f8087211a286c34d86e705ba0ee45f58e531339007606485f3001200a400b800b000a26a411b8007143e282c2378ea5211a286a004c081019226a4003872f001617cc004874f004600749328291008e00f426c83e5274a13f40b7838704a60b6c3174047a4ca0a44098812b0642001c397814f25b208dc3d593df0296003c0238763070e0b6c0eb404782961d3c23f91e50a3614647f382db1d063b1a00ec0230012020406483211352001c00580050be6017c932822b008e28e400e93df0d3e) (ReplayFast.packedGroup 6 0x9600287530c2a0dec010873300060094353869b0ea6006c48e844b094a0f7a012c001000a1d4c30a8025062e09b2012c0050ea6009400d401d8002088c002801d0c2a002c106800500c10076002801d00b2002c002875d0ab21bda01dc751011d0076000800b003a001474594fd000a0bfc2c08ac521ee084c18b80c4803b1a4c17f803b0142007201dc2ff07220de43ae855924b61a4c1bd813d03ea02741ff803b259201d201ad247096a3bd2005c001044600d4002800b0c1d00fe89c801a8017002c1628000806b0004111802d001626a400080050c2a0c044d48005159609f2016c02d04460002016c9a90185007655d803a802316044db400b8002088c002800b13521852005c00b0002001417f8acb00960014000800b06f60074008898306ee0bfc1bc80dd114e00b41278d36805b1a4c17f802d006a023436e8441034100b617f856527fa05b40368768803b0bfc565800503a2496c2cb86d1012a29fa005c0010446002a00dcc8b06aa3a2a008c7af1d3d002e00289a905de18541bd8021001605f402c400b800a26a4000861505fe159c00590f7040604cc16f400b8002088c0058005008d002e000822300160014a10400b8016000417f829d044653b4299813d0ac60e2412b800522a201cc8658607049e43041bc82bf048e3d8c3f082eb244a037c91a400b8016249c06b40018002006c3a98011132615e408c40118002006c002860f021a004200dc37b0023006c00080110ea600143078071000200443a9801d1326117c0018097223a22243c487bd252600143078753092e000c0b59075085a2e5a00ec0010022039400080050022183c00d83c1026a0f8a00dc01100021d4c311857b02310046000801b0022007448a852f034d007600081df003600140008011013e00740408092803b006c00280010022027c0498049031d004600d801127520c2c1bc802d01360072016c01b0166004600d8011022a000400881de803b001402540118036000400180110e561a3c89e803f03de2b2c05283790ed20074058871f005a04ec1a482430fe500fe00d8001007e010e03482a6807f006c008800101b20a9c34783c1007e11f49c280fb119a02aa008c0010036000c3a980050042004448a8acb06f214bc17c88a701dd0046002835514a215ec63f400180020044018c9a9092d0006008801b000207bc565837906de0ddc08385d10062168c9be80f901b900c6008801b00022b2c1bc8377020e0dec4d4804303de1744565837900e20b1c2dc400186f6014c02289a90086004400d807b024e04f4000943124fe014403183c88003006c0088043008a014c03d813d1352049c0008791058e08142ef872b0d1e44f4031927f0efa3e242358469097200c47d140638d1e1cac8f693b480030e4400d801100a601ec09e89a9024e01940f88079012209940008063033a065c170806b1f910246021872b00a6006c008807b027a26a409381f100f220443ec407ba13a156c5c4813880a7006c00889a900a6010c022804913520faa024c36f0d1e0f0423e874f06f202ac024846b02f64e1445386c70305011600d8045010a26a4093801100861e44042813d0e561a3c94593b480c728d40488b4e80af0cb40e74045802226a40228053951a0d4406340458022010c39580530d121da4058871f0089014e029801b002226a4021837706f2063c05480f3033a065c32a8391058e041c6ee83ef05560ccc071835f02ce05ca029c01b00861cac00881f100a61a2403c8057015229ec344872b12061da202bc1f10e5612dc1e081870332510407d4053803607c4021836f135200440328175033a0b842c9819d0e5601e40cb887d0caa1da434181a8809f0d4462c40459712045a021c2350023013c00880530022006c02789a900ae010c30b81c3021a056a021c04f008a0044021801b1352015c03880d10f5a01ea022c01b009e26a402b80110f6a078c95d845f0e7201144c984a100c6162c05385830385029e2ab897509a621fc88b4045808a02062ab80ac80f7264c0e98623027a049c05b401180ae26a4022804f00ae006c0e8801102621a241d1808103e64aec0e981e313260f5403d80710c4605840488eeb1f3101ee0e982170e960e14486807b07060e0411e8277065e082413d91748023006c0e8804f0e56015c0578c49173a32bc61a82e3014e1d3c12794650bbe11741f181b328ba1a5c2b88c5b274a004425082090dd2281415040af80ae006c0e8804f0e56029c3a7824f28ca177c22e83e30366517434b822900ce15c41b893a5063a048c10483350f6a074c13b87ed04f61f1c42e91d9036a199a053c0a70036013c0e88057021a209a053c01b03a2015c0f992bb08be1ed40e981e326021a7431d81b900ae006c0e881e3009e4aec3da845f03e64c0405380af1a1e15e4a2740af832618ec0e884df0b76110c1e08135042e08a41b8883f025a02ec1c982ad1aaa4f9c0a288510b361654174842721f1029e311857b289d013e02b80a7000a02bc2bb804e815f539c68b40a7800a015c00d81d10c19015e00d8057014e0dec057830b00a6010c344837907a20c345c684b50d6102be052883701b203448ac80a501b2034409e8837024e0dec395868f015e0f6c3688f070ed102be395868f227a296c07540a78036015c04180a595960b641bc836f05f2))) (q (q (ReplayFast.packedGroup 6 0x10440d84c311fe16e42e685d1007201fa002c0170182484406680cf0196452c2b380128007000400280070006258a003c34d06ae24c400688e28007003c0028001126200040028355135227fa000c001001a0c840038751001600243b1875f067200541168759043a003c0088019000650c43288be724c6187a001c001000e00243a8832106720054026800f0eb208b400680230626000a00cc1a50aae0e72008c001000e00243a88321067201343ac800d0046221c0008007001600243a883210672013400a821d001e1d64116800d00462bcc0d29431062621f40bc80d28013002c00380010012177c0f64009800a000400680090016001c190801b00fa004441b88c280170054000800d045a001c932800b06421d443b18761047a003c0268023003a26a410e875f003219444cf81a5073a155c0fb881903ba4a341a4881d029623b412c887c803b0c4c00e4023920a3eaa00ec7610ebe1b44418887d142e00741c58819119a168200ec75f0ec21d8c3778bb30d3a354a005c001002a001c00692fb043a00dc0f64007800200340058009003a496c0038023045a50c4012876324c60f445738140804b002c011800106420074a1894a70f920ce2011c00b00020014006800924b6004200ec001003a00869078006803b000400d8009001a00541168313258a26a400e80038fe621f400180d2803b002c3a780150bbe0004190872f003603f4128804d003a26a400692c504a60024a538113101a1e143e492f50ae20a043ad841d004217341ad83cc803b000400580150642006c07e8251135215940d284e700cd00560028001001a00244d4801080170004190800d002a499409581170e961d1400e800900e2002a00ec01d0002003400a832124ca04ac08b874515e6002400588b700460d6c0c2402386422bcc932800d0256045c3a5800b058202f200ec001001a005419092650256045c3a2874b0012002c0388001001a005419092650256045c3a28af30342000400680150642499409581170e8a00243a5800b045a2bcc06983130aca4a2c0129025232e39145d58405231100560008023001a003c00a8207002a008c00e8790802b000400780150046006c10e801d001a06940168231001e022a016c00d043a0c8406d8713001e001c11688e9004b0c4c06981bb0ae206a44178baa8047000400a801b043a1a3c190800d0162036a010c7771a05007600a80010e8a0c840069265043a036a00dd26500010056000800900170034002800b00230bcc5bd83571a95002e00687450235002600780018012002c0008005004220dc00884970e561a4400d80050016002401088370022000400a822f092e0b14945821b0e560dec2ef836f003a04f402184d907ca16440b882530046445c224841d067e0172011c13d000a20dc00886910e561da401188110006049a00ec22f213a007401d8138804704f441b800500221a44395852f0ed21d844088129024e01bc0f040218012002c00089a9092e0dbc0bf8005001600244d48011002a1d3c00086910bbe181422e849706de4a2c3958261003b094c348822f0bbe1814395821b02da1da49d58453005a303438f931b00660d04011812107220b9415540158012002c00080150e561a4400e8837092e0dec042928b058a4a341bc803b06de49cc01081ef29850086042803c803b000400a86910e56002c94589a9092e0dec162801d251626a40d08565111900760b68769008a1b4450b401ba27a05fa00ac00b000a26a400840098002002410d800b003a125c162837b002a1a443958021251600942ef8605005e12fc00d88a51c1e047c023402f8d22177c3028453058204442b48157007d0096005800900024a2c10d801d092e0b1400a822f006a15a44d2819b00660b0425f801b051a2eac8e4401b804a026400d805a803b0054106800b005e0054010820d000204946e3401b894a127c02780fe802b00540058030802b00244d48015001600046e385330abe08bc03b88df1e5500560048021135200041bd8071001600941778567003a16bc00d84bf002a471c18c84a500b5006e10d81328013002c00280090aea006a023c569134a1d4400086910e56002c8f6924511be08bc77d80331e8e0f942c8833f0a5101161ed831901ee1a7444d4043912600cc3ef931b00ad00de39587210e36178c01b4023871e008a01fc21b045e00ca01bc751112622bc01940358d22086c9d5822f0066052401d869f04a900b6117883e8043002c4d48020804b015402f40238c721eda010c0a3267100763d48036803731fc1a88b628023027c011400b800a002c4d4801100364ea43288614803700044d480050446185400d8003001600440008223135200141bd83791306008448e86ad0aaa00d200dc0011352088c002827c8023002c4d480110ca226a40028615005a000c4d4800506f6006c010844b1e36163c1aa8c7e802300041118005003a00b400892aa803b00b40018001001626a4002837b1e12071401081f50896041477a9246801700041118001003a0094320800b106e00fa012c01d001600940808043004a002c00e8837132620dc0fc404380860094005801d106e020431185850385010e005801d106e009401fc0050c29009600e800104460094021800a804b002c041801d8002088c00e80050f5e00140128753007d) (ReplayFast.packedGroup 3 0x26a41bd8005000e021484b82a707ed001e0008003004e005c0048007027d00261bd8003135200040678041019a1b649168041019e033436c8007134a15a4a3780cb0182021c04481f5115a065425490e0800f206c48d40058002000c0138017001a00040018041019e033436c922d1352001484b800b000e1c9400440078002000c013801706f6001c006c13f0272206c84b891a800f00040018041019e033436c922d1352001484b80070017039c05a4007800e1c5c004c0030e5613cc3018768800f000406680cf0006010436c922d005609fc4d4836f000a425c00381090169001e84b80170182484406780cb0446)) (q (ReplayFast.packedGroup 2 0x1d7c3b183870ec2007c06780031352001c00486d9245a09c2002c00500160004010846e8017001400089a909fd00160008005135200240078006801300040018041019e0334060824f28ca34dc18588fa800b003c0024007800e0d7406a40058002005c0028003005203c4119400791a60d5447c40058002) (ReplayFast.packedGroup 0 0x406580cd000a1d8c3af8387001e000406580cd000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42124 : (runProg 6 (evenMask 217) (s42124,get4 s42124 0) p42124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h95 h100 h109 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s42124 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z6789,(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4695,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1826,Z5303,Z1826,Z1826⟩,⟨(R u82 Z2596 82),Z5752,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,Z6940,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5000 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5392 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),(R Z5833 u109 109),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4221 u109 109),Z7267,(R u71 Z367 71)⟩,⟨Z1221,Z5084,Z1221,Z1221⟩,⟨Z2210,(R Z5595 u100 100),Z2210,Z2210⟩,⟨(R u57 Z2941 57),Z6146,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,(R Z4492 u100 100),(R Z7683 u116 116),Z625⟩,⟨(R u95 (R u91 Z1592 91) 95),Z5185,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5670 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3322,Z6532,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,Z6833,(R u65 Z25 65)⟩,⟨(R u82 Z902 82),Z4904,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1871,(R Z5340 u100 100),Z1871,Z1871⟩,⟨Z2658,Z5768,Z2658,Z2658⟩⟩,⟨⟨Z293,Z4056,Z7030,Z293⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5019,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2042,Z5408,Z2042,Z2042⟩,⟨Z2834,Z5861,Z2834,Z2834⟩⟩,⟨⟨Z436,Z4272,Z7337,Z436⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5121,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2235,Z5616,Z2235,Z2235⟩,⟨(R u121 Z2961 121),Z6244,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z679,(R Z4560 u109 109),(R Z7801 u116 116),Z679⟩,⟨(R u65 Z1695 65),(R Z5227 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2427,(R Z5687 u100 100),Z2427,Z2427⟩,⟨Z3384,(R Z6684 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z6870,(R u65 Z63 65)⟩,⟨(R Z938 u27 27),Z4935,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1923 u109 109),(R Z5357 u100 100),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2675,Z5787,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z318 71),Z4112,Z7103,(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z5040,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),(R Z5528 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2860,Z5980,Z2860,Z2860⟩⟩,⟨⟨(R Z492 u76 76),Z4372,(R Z7477 u116 116),(R Z492 u76 76)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5137 u100 100),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u12 Z2252 12),Z5633,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3046 121),Z6328,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4612,(R Z7832 u116 116),(R u71 Z733 71)⟩,⟨Z1755,(R Z5253 u100 100),Z1755,Z1755⟩,⟨Z2463,(R Z5705 u100 100),Z2463,Z2463⟩,⟨Z3500,(R Z6729 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,Z6893,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z979 28),(R Z4979 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1969,(R Z5374 u109 109),Z1969,Z1969⟩,⟨Z2735,(R Z5817 u109 109),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4162,Z7169,(R u7 Z335 7)⟩,⟨Z1195,Z5064,Z1195,Z1195⟩,⟨Z2151,Z5578,Z2151,Z2151⟩,⟨Z2888,Z6040,Z2888,Z2888⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4442,Z7626,(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5165 u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5654 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6452,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4646 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1802,Z5284,Z1802,Z1802⟩,⟨(R u121 Z2538 121),(R Z5728 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,Z6757,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z6807,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z5307,Z1830,Z1830⟩,⟨Z2619,Z5756,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,Z6976,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,Z5006,Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R Z5396 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2809 126),(R Z5837 u109 109),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,Z4236,Z7278,Z387⟩,⟨Z1225,(R Z5103 u100 100),Z1225,Z1225⟩,⟨Z2219,(R Z5600 u109 109),Z2219,Z2219⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6172,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z646,(R Z4500 u100 100),Z7714,Z646⟩,⟨Z1606,Z5189,Z1606,Z1606⟩,⟨(R u46 Z2370 46),(R Z5674 u100 100),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3335,Z6632,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z6856,(R u65 Z29 65)⟩,⟨(R u82 Z906 82),Z4910,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1894,(R Z5344 u109 109),Z1894,Z1894⟩,⟨(R Z2662 u116 116),Z5773,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z297,(R Z4076 u100 100),Z7048,Z297⟩,⟨(R u82 Z1103 82),Z5027,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2052,Z5412,Z2052,Z2052⟩,⟨Z2848,Z5865,Z2848,Z2848⟩⟩,⟨⟨(R u12 Z456 12),(R Z4282 u109 109),(R Z7381 u116 116),(R u12 Z456 12)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5125,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2239,Z5621,Z2239,Z2239⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6268,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4571,(R Z7810 u116 116),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5235 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2435,(R Z5693 u100 100),Z2435,Z2435⟩,⟨Z3390,(R Z6696 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3780,Z6874,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z943 u27 27),Z4942,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1928,(R Z5361 u100 100),Z1928,Z1928⟩,⟨Z2679,(R Z5794 u109 109),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z322 71),Z4121,Z7122,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5047,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),Z5538,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2865,Z6004,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z535 91),Z4405,(R Z7488 u116 116),(R u91 Z535 91)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5143,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2256,Z5640,Z2256,Z2256⟩,⟨(R u121 Z3056 121),(R Z6344 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4622 u109 109),(R Z7844 u116 116),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),(R Z5260 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2489,Z5710,Z2489,Z2489⟩,⟨Z3506,Z6737,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3821,Z6897,Z160⟩,⟨Z989,(R Z4983 u109 109),Z989,Z989⟩,⟨(R Z1975 u110 110),Z5378,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5821 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4173,Z7195,(R u7 Z339 7)⟩,⟨Z1202,Z5068,Z1202,Z1202⟩,⟨Z2171,Z5583,Z2171,Z2171⟩,⟨(R (R Z2902 u54 54) u64 64),Z6060,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4456,Z7637,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u95 Z1485 95),(R Z5169 u109 109),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5658 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6476,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z794,Z4655,Z794,Z794⟩,⟨(R Z1813 u100 100),(R Z5288 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2547 121),Z5732,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z6761,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,Z6817,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4712,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z5311,Z1834,Z1834⟩,⟨Z2634,Z5760,Z2634,Z2634⟩⟩,⟨⟨Z267,Z3880,Z7011,Z267⟩,⟨Z1067,Z5010,Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z5400,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),Z5848,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,Z7287,(R u65 Z418 65)⟩,⟨Z1229,Z5112,Z1229,Z1229⟩,⟨Z2223,Z5608,Z2223,Z2223⟩,⟨(R u121 Z2953 121),Z6208,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4512 u100 100),Z7723,(R Z651 u109 109)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5195,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2407,(R Z5679 u100 100),Z2407,Z2407⟩,⟨Z3357,(R Z6648 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z6861 u116 116),(R u65 Z33 65)⟩,⟨(R u82 Z910 82),Z4916,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1900,Z5348,Z1900,Z1900⟩,⟨Z2667,Z5779,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z305 7),Z4096,Z7061,(R u7 Z305 7)⟩,⟨(R u82 Z1114 82),(R Z5032 u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2058,Z5417,Z2058,Z2058⟩,⟨Z2852,Z5869,Z2852,Z2852⟩⟩,⟨⟨Z483,Z4292,Z7438,Z483⟩,⟨(R u121 Z1280 121),(R Z5129 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5625 u109 109),Z2243,Z2243⟩,⟨Z3018,Z6280,Z3018,Z3018⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4584,(R Z7821 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨Z1715,Z5241,Z1715,Z1715⟩,⟨(R Z2449 u109 109),(R Z5697 u100 100),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3443,(R Z6712 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3786,(R Z6879 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z958 91),Z4946,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,(R Z5365 u109 109),Z1937,Z1937⟩,⟨Z2683,Z5805,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z327 71),Z4126,(R Z7150 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5551 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2873,Z6016,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z548 12),Z4414,Z7582,(R u12 Z548 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5149 u109 109),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u12 Z2260 12),Z5645,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6424,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4632 u109 109),Z7850,(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),Z5272,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5715,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3524,Z6743,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3826,Z6909,(R Z188 u76 76)⟩,⟨Z1002,Z4990,Z1002,Z1002⟩,⟨(R u7 Z1984 7),(R Z5382 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,(R Z5825 u109 109),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),Z4178,Z7199,(R u7 Z343 7)⟩,⟨Z1206,Z5072,Z1206,Z1206⟩,⟨Z2186,(R Z5587 u100 100),Z2186,Z2186⟩,⟨Z2914,Z6092,Z2914,Z2914⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4466,Z7667,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u95 Z1581 95),Z5174,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2310,(R Z5662 u100 100),Z2310,Z2310⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6492,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z804,Z4668,Z804,Z804⟩,⟨Z1817,Z5292,Z1817,Z1817⟩,⟨Z2556,Z5736,Z2556,Z2556⟩,⟨Z3589,Z6771,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z6825,(R u65 Z21 65)⟩,⟨(R u82 Z895 82),Z4722,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1838,Z5333,Z1838,Z1838⟩,⟨Z2652,(R Z5764 u109 109),Z2652,Z2652⟩⟩,⟨⟨Z287,Z3884,Z7022,Z287⟩,⟨Z1074,Z5015,Z1074,Z1074⟩,⟨Z2030,Z5404,Z2030,Z2030⟩,⟨Z2826,Z5855,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),Z4262,Z7301,(R u65 Z427 65)⟩,⟨Z1233,Z5116,Z1233,Z1233⟩,⟨Z2228,Z5612,Z2228,Z2228⟩,⟨(R u121 Z2957 121),Z6224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4535,Z7729,Z657⟩,⟨(R u1 Z1672 1),(R Z5200 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2417,(R (R Z5683 u100 100) u109 109),Z2417,Z2417⟩,⟨Z3375,Z6664,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,Z6866,(R u1 Z39 1)⟩,⟨(R u82 Z914 82),Z4926,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1919 u109 109),(R Z5352 u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2671,Z5783,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z314 7),Z4103,Z7070,(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),Z5036,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2071,Z5520,Z2071,Z2071⟩,⟨Z2856,Z5960,Z2856,Z2856⟩⟩,⟨⟨(R Z487 u76 76),Z4304,(R Z7472 u116 116),(R Z487 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5133 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2248,(R Z5629 u109 109),Z2248,Z2248⟩,⟨(R u57 Z3029 57),Z6300,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4596,Z7827,(R u7 Z714 7)⟩,⟨Z1729,(R Z5247 u100 100),Z1729,Z1729⟩,⟨(R Z2453 u109 109),(R Z5701 u100 100),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3470,Z6723,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,Z6886,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z4950,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1957,Z5370,Z1957,Z1957⟩,⟨Z2689,Z5812,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z331 71),(R Z4144 u100 100),Z7160,(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5059,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z5565 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2877,Z6028,Z2877,Z2877⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4430,Z7619,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1412 28),Z5154,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2271,Z5650,Z2271,Z2271⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6436,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z769 12),(R Z4640 u109 109),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1788,(R Z5277 u109 109),Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z5723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z6748,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3830,Z6920,(R (R Z192 u76 76) u100 100)⟩,⟨Z1025,(R (R Z4994 u100 100) u109 109),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z5388,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2767,(R Z5829 u109 109),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z363 71),Z4184,Z7242,(R u71 Z363 71)⟩,⟨Z1213,(R Z5080 u109 109),Z1213,Z1213⟩,⟨Z2194,(R Z5591 u100 100),Z2194,Z2194⟩,⟨(R Z2928 u128 128),Z6108,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z609,(R Z4480 u100 100),Z7674,Z609⟩,⟨(R u95 (R u91 Z1585 91) 95),Z5180,(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5666 u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u95 Z3257 95),Z6516,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z809 u76 76),Z4682,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1822,Z5299,Z1822,Z1822⟩,⟨(R (R Z2584 u18 18) u58 58),Z5743,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3615,Z6785,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z6790,(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4698,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1827,Z5304,Z1827,Z1827⟩,⟨(R u82 Z2605 82),(R Z5753 u109 109),(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,Z6942,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5003,Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z5393 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2803 126),(R Z5834 u109 109),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4222 u109 109),(R Z7270 u116 116),(R u71 Z368 71)⟩,⟨Z1222,Z5085,Z1222,Z1222⟩,⟨Z2212,(R Z5596 u100 100),Z2212,Z2212⟩,⟨(R u57 Z2945 57),Z6148,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z626,(R Z4494 u100 100),(R Z7687 u116 116),Z626⟩,⟨(R u95 (R u91 Z1597 91) 95),Z5186,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5671 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3324,Z6612,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,Z6834,(R u65 Z26 65)⟩,⟨(R u82 Z903 82),Z4905,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1879,Z5341,Z1879,Z1879⟩,⟨Z2659,Z5769,Z2659,Z2659⟩⟩,⟨⟨Z294,Z4060,(R Z7036 u116 116),Z294⟩,⟨(R (R Z1100 u30 30) u54 54),Z5020,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2044,Z5409,Z2044,Z2044⟩,⟨Z2836,Z5862,Z2836,Z2836⟩⟩,⟨⟨Z440,Z4274,Z7342,Z440⟩,⟨(R u121 Z1268 121),Z5122,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,(R Z5617 u109 109),Z2236,Z2236⟩,⟨(R u121 Z2962 121),Z6248,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,Z4562,Z7803,Z680⟩,⟨(R u65 Z1698 65),Z5230,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,(R Z5690 u100 100),Z2432,Z2432⟩,⟨Z3385,Z6688,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3775,Z6871,(R u82 (R u65 Z64 65) 82)⟩,⟨Z940,Z4939,Z940,Z940⟩,⟨Z1924,(R Z5358 u100 100),Z1924,Z1924⟩,⟨Z2676,Z5788,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z319 71),Z4114,(R Z7105 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z5041,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),(R Z5529 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2862,Z5984,Z2862,Z2862⟩⟩,⟨⟨Z493,(R Z4376 u100 100),Z7478,Z493⟩,⟨(R u95 (R u91 Z1385 91) 95),Z5138,(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2253,Z5634,Z2253,Z2253⟩,⟨(R u121 Z3047 121),Z6332,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4614,Z7833,(R u71 Z736 71)⟩,⟨Z1756,(R Z5254 u100 100),Z1756,Z1756⟩,⟨Z2472,(R Z5706 u100 100),Z2472,Z2472⟩,⟨Z3501,Z6731,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3806,Z6894,Z141⟩,⟨Z980,Z4980,Z980,Z980⟩,⟨(R Z1971 u110 110),Z5375,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5818 u109 109),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4168,Z7173,(R u7 Z336 7)⟩,⟨Z1197,(R Z5065 u109 109),Z1197,Z1197⟩,⟨(R Z2160 u58 58),Z5579,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2897,Z6044,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z557 12),Z4448,Z7627,(R u12 Z557 12)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5166 u109 109),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2291 u76 76),(R (R Z5655 u100 100) u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6464,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z782,(R Z4648 u109 109),Z782,Z782⟩,⟨Z1803,(R Z5285 u109 109),Z1803,Z1803⟩,⟨(R u121 Z2541 121),(R Z5729 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,Z6758,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,Z6812,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5308,Z1831,Z1831⟩,⟨Z2620,Z5757,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,Z6981,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z5007,Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z5397,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2812 126),Z5841,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,Z7279,(R u1 Z392 1)⟩,⟨Z1226,(R Z5107 u109 109),Z1226,Z1226⟩,⟨Z2220,Z5601,Z2220,Z2220⟩,⟨(R u121 Z2949 121),Z6176,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4504 u100 100),Z7719,(R Z647 u109 109)⟩,⟨(R u28 Z1623 28),Z5190,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2401,(R Z5676 u100 100),Z2401,Z2401⟩,⟨Z3341,Z6636,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z6857,(R u65 Z30 65)⟩,⟨(R u82 Z907 82),Z4911,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1895,Z5345,Z1895,Z1895⟩,⟨(R Z2663 u116 116),Z5776,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z298,Z4080,Z7049,Z298⟩,⟨Z1105,(R Z5029 u109 109),Z1105,Z1105⟩,⟨Z2053,Z5413,Z2053,Z2053⟩,⟨Z2849,Z5866,Z2849,Z2849⟩⟩,⟨⟨Z472,(R Z4284 u109 109),Z7384,Z472⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5126,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2240,Z5622,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6270,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4578,(R Z7813 u116 116),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5237,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2437,(R Z5694 u100 100),Z2437,Z2437⟩,⟨Z3425,Z6700,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R Z6876 u116 116),(R u65 Z68 65)⟩,⟨(R u91 Z945 91),Z4943,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u46 Z1929 46),(R Z5362 u100 100),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2680,(R Z5795 u109 109),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),Z4122,Z7124,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5048,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨Z2866,Z6006,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z538 91),Z4407,Z7572,(R u91 Z538 91)⟩,⟨(R u28 Z1405 28),Z5144,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u12 Z2257 12),Z5641,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6348,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4624 u109 109),Z7845,(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1761 u100 100),Z5268,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2498,Z5711,Z2498,Z2498⟩,⟨Z3517,Z6740,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3823,Z6898,(R u12 Z161 12)⟩,⟨(R u28 Z990 28),Z4984,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1976 u110 110),Z5379,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2746,(R Z5822 u109 109),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z340 7),Z4174,Z7196,(R u7 Z340 7)⟩,⟨Z1203,Z5069,Z1203,Z1203⟩,⟨Z2177,Z5584,Z2177,Z2177⟩,⟨(R (R Z2904 u54 54) u64 64),Z6076,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4460,Z7639,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u95 Z1487 95),(R Z5170 u109 109),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u46 Z2297 46),(R Z5659 u100 100),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3211,Z6480,Z3211,Z3211⟩⟩,⟨⟨Z798,Z4662,Z798,Z798⟩,⟨(R Z1814 u100 100),(R Z5289 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2548 121),Z5733,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z6762 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,Z6818,(R u1 Z17 1)⟩,⟨(R u82 Z891 82),Z4714,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1835,Z5312,Z1835,Z1835⟩,⟨Z2635,(R Z5761 u109 109),Z2635,Z2635⟩⟩,⟨⟨Z268,Z3881,(R Z7014 u116 116),Z268⟩,⟨Z1070,Z5011,Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z5401,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2818 126),Z5850,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4249,(R Z7288 u116 116),(R u65 Z421 65)⟩,⟨Z1230,Z5113,Z1230,Z1230⟩,⟨Z2224,(R Z5609 u109 109),Z2224,Z2224⟩,⟨(R u121 Z2954 121),Z6212,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z652,Z4516,(R Z7725 u116 116),Z652⟩,⟨Z1659,(R Z5196 u100 100),Z1659,Z1659⟩,⟨Z2411,(R (R Z5680 u100 100) u109 109),Z2411,Z2411⟩,⟨Z3359,Z6652,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z6863,(R u65 Z34 65)⟩,⟨(R u82 Z911 82),Z4918,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1903,Z5349,Z1903,Z1903⟩,⟨Z2668,Z5780,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),Z4098,Z7062,(R u7 Z306 7)⟩,⟨(R u82 Z1115 82),(R Z5033 u109 109),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2059,(R Z5509 u100 100),Z2059,Z2059⟩,⟨Z2853,Z5871,Z2853,Z2853⟩⟩,⟨⟨Z484,Z4295,Z7463,Z484⟩,⟨Z1288,(R (R Z5130 u100 100) u109 109),Z1288,Z1288⟩,⟨Z2244,(R Z5626 u109 109),Z2244,Z2244⟩,⟨(R u57 Z3019 57),Z6284,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z705,Z4586,Z7822,Z705⟩,⟨Z1723,Z5242,Z1723,Z1723⟩,⟨(R Z2450 u109 109),(R Z5698 u100 100),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3446,Z6713,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R Z6883 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),Z4947,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1951,Z5366,Z1951,Z1951⟩,⟨Z2684,Z5808,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z328 71),Z4128,(R Z7156 u116 116),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5053,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2112 121),(R Z5559 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2874,Z6020,Z2874,Z2874⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4416,(R Z7586 u116 116),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1409 28),Z5150,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2261 12),Z5647,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3071,Z6426,Z3071,Z3071⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4633 u109 109),(R Z7851 u116 116),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1765,Z5273,Z1765,Z1765⟩,⟨(R Z2505 u128 128),Z5716,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3527,Z6744,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3827,Z6911,(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1008 82),(R Z4991 u100 100),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u7 Z1986 7),Z5383,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,(R Z5826 u109 109),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z4179,(R Z7200 u116 116),(R u7 Z344 7)⟩,⟨Z1207,Z5075,Z1207,Z1207⟩,⟨(R Z2187 u110 110),(R Z5588 u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2920,(R Z6096 u116 116),Z2920,Z2920⟩⟩,⟨⟨Z599,(R Z4472 u100 100),Z7669,Z599⟩,⟨(R u95 Z1582 95),Z5175,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2321 u61 61),(R Z5663 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6508,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z805 u76 76),Z4670,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,Z5293,Z1819,Z1819⟩,⟨Z2560,Z5737,Z2560,Z2560⟩,⟨Z3591,Z6772,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,Z6826,(R u65 Z22 65)⟩,⟨(R u82 Z897 82),Z4724,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1839,Z5336,Z1839,Z1839⟩,⟨Z2655,(R Z5765 u109 109),Z2655,Z2655⟩⟩,⟨⟨Z288,Z3885,Z7023,Z288⟩,⟨Z1075,Z5016,Z1075,Z1075⟩,⟨Z2031,Z5405,Z2031,Z2031⟩,⟨Z2827,Z5857,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z428 65),Z4264,Z7303,(R u65 Z428 65)⟩,⟨Z1234,Z5117,Z1234,Z1234⟩,⟨Z2230,Z5613,Z2230,Z2230⟩,⟨(R u121 Z2958 121),(R Z6228 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u46 Z661 46),Z4546,(R Z7732 u116 116),(R u46 Z661 46)⟩,⟨(R u65 Z1689 65),Z5201,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,(R (R Z5684 u100 100) u109 109),Z2418,Z2418⟩,⟨Z3378,(R Z6668 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R Z6867 u116 116),(R u1 Z40 1)⟩,⟨(R u82 Z915 82),Z4928,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1920,(R Z5353 u100 100),Z1920,Z1920⟩,⟨Z2672,Z5784,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z315 7),Z4104,Z7076,(R u7 Z315 7)⟩,⟨Z1129,Z5037,Z1129,Z1129⟩,⟨Z2072,(R Z5521 u100 100),Z2072,Z2072⟩,⟨Z2857,Z5964,Z2857,Z2857⟩⟩,⟨⟨(R Z488 u76 76),Z4306,Z7474,(R Z488 u76 76)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5134 u100 100),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R u12 Z2249 12),(R Z5630 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u57 Z3030 57),Z6304,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4603,(R Z7828 u116 116),(R u7 Z716 7)⟩,⟨Z1743,(R Z5248 u100 100),Z1743,Z1743⟩,⟨Z2454,(R Z5702 u100 100),Z2454,Z2454⟩,⟨Z3472,Z6725,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,Z6888,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4951,Z976,Z976⟩,⟨Z1962,Z5371,Z1962,Z1962⟩,⟨Z2691,Z5814,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z332 71),Z4148,(R Z7165 u116 116),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5060,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2125 121),Z5570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,Z6030,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z553 12),Z4434,(R Z7621 u116 116),(R u12 Z553 12)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5155,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2274,Z5651,Z2274,Z2274⟩,⟨(R (R Z3120 u92 92) u128 128),Z6440,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4641 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1789,Z5278,Z1789,Z1789⟩,⟨(R u57 Z2512 57),(R Z5725 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z6749,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3833,Z6926,(R (R Z193 u76 76) u100 100)⟩,⟨Z1032,(R Z4995 u100 100),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5389,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2769,(R Z5830 u109 109),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z364 71),Z4186,Z7244,(R u71 Z364 71)⟩,⟨Z1215,Z5081,Z1215,Z1215⟩,⟨Z2196,(R Z5592 u100 100),Z2196,Z2196⟩,⟨(R (R Z2929 u116 116) u128 128),Z6112,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4482 u100 100) u109 109),Z7675,Z615⟩,⟨(R u95 (R u91 Z1586 91) 95),Z5181,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5667 u100 100),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R Z3258 u128 128),Z6520,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z810 u76 76),Z4684,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1823,Z5300,Z1823,Z1823⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5745,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3616,Z6786,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z6791 u116 116),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4699,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1828,Z5305,Z1828,Z1828⟩,⟨(R Z2607 u116 116),Z5754,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R Z6944 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R Z5004 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2010 71),(R Z5394 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2806 126),(R Z5835 u109 109),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4224 u109 109),Z7273,(R u71 Z369 71)⟩,⟨Z1223,Z5086,Z1223,Z1223⟩,⟨Z2216,(R Z5597 u100 100),Z2216,Z2216⟩,⟨(R u57 Z2946 57),(R Z6162 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,(R Z4495 u100 100),Z7708,Z628⟩,⟨(R u95 (R u91 Z1598 91) 95),Z5187,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5672 u100 100) u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3326,Z6620,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z6835,(R u65 Z27 65)⟩,⟨(R u82 Z904 82),Z4908,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1885,Z5342,Z1885,Z1885⟩,⟨(R Z2660 u116 116),Z5771,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z295,Z4068,Z7038,Z295⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5021 u109 109),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2047,Z5410,Z2047,Z2047⟩,⟨Z2839,Z5863,Z2839,Z2839⟩⟩,⟨⟨(R u12 Z452 12),Z4276,Z7347,(R u12 Z452 12)⟩,⟨(R u121 Z1270 121),Z5123,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,Z5618,Z2237,Z2237⟩,⟨(R u121 Z2963 121),Z6252,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4564,(R Z7806 u116 116),Z683⟩,⟨(R u65 Z1700 65),Z5233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2433,(R Z5691 u100 100),Z2433,Z2433⟩,⟨Z3386,Z6692,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R Z6872 u116 116),(R u65 Z65 65)⟩,⟨(R Z941 u27 27),(R Z4940 u100 100),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1925,(R Z5359 u100 100),Z1925,Z1925⟩,⟨Z2677,(R Z5792 u109 109),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z320 71),Z4116,Z7112,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5045,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R Z5530 u100 100),Z2080,Z2080⟩,⟨Z2863,Z5988,Z2863,Z2863⟩⟩,⟨⟨(R Z519 u27 27),(R Z4392 u109 109),Z7483,(R Z519 u27 27)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z5141,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2254,Z5636,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6336,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4616,(R Z7838 u116 116),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1758,(R Z5255 u100 100),Z1758,Z1758⟩,⟨Z2485,(R Z5707 u100 100),Z2485,Z2485⟩,⟨Z3503,Z6732,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3809,Z6895,(R u12 Z158 12)⟩,⟨(R u28 Z987 28),Z4981,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1972 u110 110),Z5376,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5819 u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4170,Z7182,(R u7 Z337 7)⟩,⟨Z1198,Z5066,Z1198,Z1198⟩,⟨Z2164,Z5580,Z2164,Z2164⟩,⟨(R (R Z2899 u54 54) u64 64),Z6052,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4450,(R Z7628 u116 116),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5167 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5656 u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u126 Z3197 126),Z6468,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z787,Z4650,Z787,Z787⟩,⟨Z1805,(R Z5286 u109 109),Z1805,Z1805⟩,⟨(R u121 Z2542 121),(R Z5730 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z6759,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,Z6815,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4707,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,Z5309,Z1832,Z1832⟩,⟨Z2623,Z5758,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,Z6986,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z5008,Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z5398,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2813 126),Z5844,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4244,Z7280,(R u1 Z398 1)⟩,⟨Z1227,Z5110,Z1227,Z1227⟩,⟨Z2221,Z5604,Z2221,Z2221⟩,⟨(R u121 Z2950 121),Z6188,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4506 u100 100),Z7720,(R Z649 u109 109)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5191,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2402,(R Z5677 u100 100),Z2402,Z2402⟩,⟨Z3351,Z6640,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z6858,(R u65 Z31 65)⟩,⟨(R u82 Z908 82),(R Z4913 u109 109),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1897,Z5346,Z1897,Z1897⟩,⟨(R Z2664 u116 116),Z5777,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4084,(R Z7051 u116 116),(R u7 Z302 7)⟩,⟨(R u82 Z1108 82),(R Z5030 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2054,Z5414,Z2054,Z2054⟩,⟨Z2850,Z5867,Z2850,Z2850⟩⟩,⟨⟨Z473,Z4286,Z7417,Z473⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5127 u100 100),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2241,Z5623,Z2241,Z2241⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6272,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4580,(R Z7815 u116 116),(R (R Z702 u94 94) u110 110)⟩,⟨Z1706,Z5238,Z1706,Z1706⟩,⟨Z2444,(R Z5695 u100 100),Z2444,Z2444⟩,⟨Z3427,(R Z6704 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3783,Z6877,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z948 91),(R Z4944 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1931,Z5363,Z1931,Z1931⟩,⟨Z2681,Z5800,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z325 71),Z4123,(R Z7126 u116 116),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5049,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u57 Z2086 57),Z5542,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2868,Z6008,Z2868,Z2868⟩⟩,⟨⟨(R Z541 u76 76),Z4408,(R Z7576 u116 116),(R Z541 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5145,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2258 12),Z5643,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 Z3058 121),Z6404,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4628 u109 109),(R Z7848 u116 116),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),(R Z5269 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5712,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3519,Z6741,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z164,Z3824,(R Z6899 u116 116),Z164⟩,⟨(R u82 Z997 82),Z4985,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1977,Z5380,Z1977,Z1977⟩,⟨Z2751,(R Z5823 u109 109),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z341 7),Z4175,Z7197,(R u7 Z341 7)⟩,⟨Z1204,Z5070,Z1204,Z1204⟩,⟨(R Z2183 u110 110),Z5585,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2907,Z6080,Z2907,Z2907⟩⟩,⟨⟨(R u12 Z564 12),Z4462,Z7663,(R u12 Z564 12)⟩,⟨(R Z1498 u94 94),(R Z5171 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2299 46),(R Z5660 u100 100),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6484,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z799,Z4664,Z799,Z799⟩,⟨(R Z1815 u100 100),(R Z5290 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2550 121),Z5734,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,Z6766,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,Z6822,(R u65 Z19 65)⟩,⟨(R u82 Z892 82),Z4716,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1836,Z5327,Z1836,Z1836⟩,⟨Z2637,(R Z5762 u109 109),Z2637,Z2637⟩⟩,⟨⟨Z269,Z3882,Z7015,Z269⟩,⟨Z1072,(R Z5013 u109 109),Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z5402,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2821,Z5852,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z422 65),Z4250,(R Z7292 u116 116),(R u65 Z422 65)⟩,⟨Z1231,Z5114,Z1231,Z1231⟩,⟨Z2225,Z5610,Z2225,Z2225⟩,⟨(R u121 Z2955 121),Z6216,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,(R Z4524 u109 109),Z7727,Z653⟩,⟨(R u1 Z1663 1),Z5198,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,(R (R Z5681 u100 100) u109 109),Z2413,Z2413⟩,⟨Z3372,Z6656,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z6864,Z35⟩,⟨(R u82 Z912 82),Z4919,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1909,Z5350,Z1909,Z1909⟩,⟨Z2669,Z5781,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z308 7),Z4100,Z7064,(R u7 Z308 7)⟩,⟨Z1118,(R Z5034 u109 109),Z1118,Z1118⟩,⟨Z2064,Z5516,Z2064,Z2064⟩,⟨Z2854,Z5872,Z2854,Z2854⟩⟩,⟨⟨Z485,Z4298,(R Z7466 u116 116),Z485⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R Z5131 u100 100),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2245,(R Z5627 u109 109),Z2245,Z2245⟩,⟨(R u57 Z3020 57),(R Z6288 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4590 u109 109),Z7823,(R u7 Z707 7)⟩,⟨Z1724,Z5245,Z1724,Z1724⟩,⟨(R Z2451 u109 109),(R Z5699 u100 100),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3449,Z6714,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,Z6884,(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4948,Z966,Z966⟩,⟨Z1954,Z5367,Z1954,Z1954⟩,⟨Z2685,Z5809,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z329 71),Z4138,Z7158,(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5054,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z5561 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2875,(R Z6022 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u12 Z550 12),(R Z4422 u100 100),Z7612,(R u12 Z550 12)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5151,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u12 Z2262 12),Z5648,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u28 Z3091 28),Z6428,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z758,(R Z4636 u109 109),(R Z7852 u116 116),Z758⟩,⟨Z1773,Z5275,Z1773,Z1773⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5717 u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3528,Z6745,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3828,Z6912,(R Z190 u100 100)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4992 u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z5386,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,(R Z5827 u109 109),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z361 71),Z4180,Z7221,(R u71 Z361 71)⟩,⟨Z1208,(R Z5076 u100 100),Z1208,Z1208⟩,⟨(R Z2188 u110 110),(R Z5589 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6100,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z602,(R Z4474 u100 100),(R Z7671 u116 116),Z602⟩,⟨(R u95 Z1583 95),Z5176,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5664 u100 100) u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3254,Z6510,Z3254,Z3254⟩⟩,⟨⟨(R Z806 u76 76),Z4674,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,Z5296,Z1820,Z1820⟩,⟨(R (R Z2581 u54 54) u58 58),Z5738,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3596,Z6773,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z6827 u116 116),(R u65 Z23 65)⟩,⟨(R u82 Z899 82),Z4730,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1843,Z5338,Z1843,Z1843⟩,⟨Z2656,(R Z5766 u109 109),Z2656,Z2656⟩⟩,⟨⟨Z289,Z3886,Z7024,Z289⟩,⟨Z1076,Z5017,Z1076,Z1076⟩,⟨Z2036,Z5406,Z2036,Z2036⟩,⟨Z2830,Z5858,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u100 100),Z7326,(R u65 Z430 65)⟩,⟨Z1235,(R Z5119 u109 109),Z1235,Z1235⟩,⟨Z2233,Z5614,Z2233,Z2233⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z663,Z4548,Z7798,Z663⟩,⟨(R u65 Z1692 65),Z5206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,(R (R Z5685 u100 100) u109 109),Z2423,Z2423⟩,⟨Z3380,Z6672,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z6868,(R u1 Z42 1)⟩,⟨(R u82 Z916 82),(R Z4929 u109 109),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1921 u109 109),(R (R Z5355 u100 100) u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2673,Z5785,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z316 7),Z4108,Z7078,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5038,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,(R Z5522 u100 100),Z2076,Z2076⟩,⟨Z2858,Z5968,Z2858,Z2858⟩⟩,⟨⟨(R Z489 u76 76),Z4308,Z7475,(R Z489 u76 76)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5135 u100 100),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2250,(R Z5631 u109 109),Z2250,Z2250⟩,⟨(R u57 Z3032 57),Z6308,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4608,(R Z7830 u116 116),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5250 u100 100) u109 109),Z1744,Z1744⟩,⟨(R u46 Z2456 46),(R Z5703 u100 100),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3475,Z6726,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,Z6889,(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4975,Z977,Z977⟩,⟨Z1963,Z5372,Z1963,Z1963⟩,⟨Z2692,Z5815,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z333 71),Z4152,Z7167,(R u71 Z333 71)⟩,⟨Z1182,(R Z5061 u100 100),Z1182,Z1182⟩,⟨(R Z2131 u109 109),Z5575,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2884,Z6032,Z2884,Z2884⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4438 u109 109),Z7622,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5158,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2280,Z5652,Z2280,Z2280⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z6444 u116 116),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4642 u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1790,Z5280,Z1790,Z1790⟩,⟨(R u57 Z2518 57),(R Z5726 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z6752,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z6928,Z194⟩,⟨Z1038,(R Z4997 u100 100),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z5390 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2770,(R Z5831 u109 109),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z365 71),Z4204,Z7265,(R u71 Z365 71)⟩,⟨Z1217,Z5082,Z1217,Z1217⟩,⟨Z2198,(R Z5593 u100 100),Z2198,Z2198⟩,⟨(R (R Z2930 u116 116) u128 128),Z6124,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4484 u100 100) u109 109),(R Z7676 u116 116),Z620⟩,⟨(R u95 (R u91 Z1590 91) 95),Z5183,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5668 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨Z811,Z4686,Z811,Z811⟩,⟨Z1824,Z5301,Z1824,Z1824⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z5750,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3619,Z6787,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3649,Z6806,(R u1 Z10 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4702,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1829,Z5306,Z1829,Z1829⟩,⟨Z2613,Z5755,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,Z6965,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5005,Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5395 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2807 126),(R Z5836 u109 109),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4235,Z7274,(R u71 Z370 71)⟩,⟨Z1224,Z5087,Z1224,Z1224⟩,⟨Z2217,Z5598,Z2217,Z2217⟩,⟨(R u57 Z2947 57),Z6168,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,(R Z4496 u100 100),Z7712,Z631⟩,⟨(R u95 Z1603 95),Z5188,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5673 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3328,Z6628,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z6837 u116 116),(R u65 Z28 65)⟩,⟨(R u82 Z905 82),(R Z4909 u100 100),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1893,Z5343,Z1893,Z1893⟩,⟨(R Z2661 u116 116),Z5772,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z296,Z4072,Z7047,Z296⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5026,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2051,Z5411,Z2051,Z2051⟩,⟨Z2847,Z5864,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z453 12),Z4278,Z7349,(R u12 Z453 12)⟩,⟨(R u121 Z1271 121),Z5124,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,Z5620,Z2238,Z2238⟩,⟨(R u121 Z2964 121),Z6264,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z689,Z4568,Z7808,Z689⟩,⟨(R u65 Z1701 65),Z5234,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,(R Z5692 u100 100),Z2434,Z2434⟩,⟨Z3388,(R Z6694 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z6873,(R u65 Z66 65)⟩,⟨(R Z942 u27 27),Z4941,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u46 Z1926 46),(R Z5360 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2678,(R Z5793 u109 109),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z321 71),Z4120,(R Z7116 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5046,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u100 100),Z5537,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2864,Z6000,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z531 91),Z4403,(R Z7484 u116 116),(R u91 Z531 91)⟩,⟨(R u91 Z1387 91),Z5142,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u12 Z2255 12),Z5638,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 Z3055 121),Z6340,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4618,Z7843,(R u71 Z740 71)⟩,⟨(R Z1759 u100 100),(R Z5256 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2487,(R Z5709 u109 109),Z2487,Z2487⟩,⟨Z3505,Z6733,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3818,Z6896,(R u12 Z159 12)⟩,⟨(R u28 Z988 28),Z4982,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1974 u110 110),Z5377,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5820 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4171,Z7194,(R u7 Z338 7)⟩,⟨Z1200,Z5067,Z1200,Z1200⟩,⟨Z2166,Z5581,Z2166,Z2166⟩,⟨(R (R Z2900 u54 54) u64 64),Z6056,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4454,(R Z7632 u116 116),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u95 Z1484 95),(R Z5168 u109 109),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5657 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u126 Z3204 126),Z6472,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z788,Z4654,Z788,Z788⟩,⟨Z1808,(R Z5287 u109 109),Z1808,Z1808⟩,⟨(R u121 Z2544 121),(R Z5731 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3551,Z6760,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z6816 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4709,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z5310,Z1833,Z1833⟩,⟨Z2632,Z5759,Z2632,Z2632⟩⟩,⟨⟨Z247,Z3875,Z6987,Z247⟩,⟨Z1062,Z5009,Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z5399,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),Z5845,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R Z7285 u116 116),(R u65 Z415 65)⟩,⟨Z1228,Z5111,Z1228,Z1228⟩,⟨Z2222,Z5606,Z2222,Z2222⟩,⟨(R u121 Z2951 121),Z6192,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4508 u100 100),(R Z7721 u116 116),(R Z650 u109 109)⟩,⟨(R u95 Z1640 95),Z5192,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2404,(R Z5678 u100 100),Z2404,Z2404⟩,⟨Z3353,Z6644,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,Z6859,(R u65 Z32 65)⟩,⟨(R u82 Z909 82),Z4914,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1898,Z5347,Z1898,Z1898⟩,⟨Z2665,Z5778,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z4092 u109 109),Z7056,(R u7 Z304 7)⟩,⟨(R u82 Z1109 82),(R Z5031 u109 109),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2055,Z5415,Z2055,Z2055⟩,⟨Z2851,Z5868,Z2851,Z2851⟩⟩,⟨⟨Z476,Z4288,Z7428,Z476⟩,⟨(R u121 Z1279 121),(R Z5128 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5624,Z2242,Z2242⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6276,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4582,(R Z7817 u116 116),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,(R Z5239 u109 109),Z1712,Z1712⟩,⟨(R Z2448 u109 109),(R Z5696 u100 100),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3430,Z6708,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,Z6878,(R u65 Z70 65)⟩,⟨(R u91 Z952 91),Z4945,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u46 Z1933 46),Z5364,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2682,Z5804,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z326 71),Z4124,Z7146,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5051,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5549,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2869,Z6012,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z547 12),Z4412,Z7577,(R u12 Z547 12)⟩,⟨(R u28 Z1407 28),Z5146,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2259,Z5644,Z2259,Z2259⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6408,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4631 u109 109),(R Z7849 u116 116),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1763,Z5271,Z1763,Z1763⟩,⟨(R (R Z2503 u110 110) u128 128),Z5714,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3521,Z6742,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z179,Z3825,Z6900,Z179⟩,⟨(R u82 Z999 82),Z4989,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u7 Z1981 7),Z5381,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,(R Z5824 u109 109),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z4176,Z7198,(R u7 Z342 7)⟩,⟨Z1205,Z5071,Z1205,Z1205⟩,⟨(R Z2185 u110 110),Z5586,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2908,Z6084,Z2908,Z2908⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4464,(R Z7665 u116 116),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5172,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u46 Z2304 46),(R Z5661 u100 100),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6488 u116 116),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z800,Z4666,Z800,Z800⟩,⟨(R Z1816 u100 100),(R Z5291 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2551 121),Z5735,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,Z6767,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z6823,(R u65 Z20 65)⟩,⟨(R u82 Z894 82),Z4720,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1837,(R Z5332 u109 109),Z1837,Z1837⟩,⟨Z2651,(R Z5763 u109 109),Z2651,Z2651⟩⟩,⟨⟨Z270,Z3883,Z7016,Z270⟩,⟨Z1073,Z5014,Z1073,Z1073⟩,⟨Z2024,Z5403,Z2024,Z2024⟩,⟨Z2825,Z5854,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4252,Z7295,(R u65 Z424 65)⟩,⟨Z1232,(R Z5115 u100 100),Z1232,Z1232⟩,⟨Z2226,Z5611,Z2226,Z2226⟩,⟨(R u121 Z2956 121),Z6220,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,Z4528,(R Z7728 u116 116),Z654⟩,⟨(R u1 Z1666 1),Z5199,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2415,(R (R Z5682 u100 100) u109 109),Z2415,Z2415⟩,⟨Z3373,Z6660,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z6865,(R u1 Z36 1)⟩,⟨(R u82 Z913 82),Z4924,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1918 u109 109),Z5351,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2670,Z5782,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z311 7),Z4102,(R Z7066 u116 116),(R u7 Z311 7)⟩,⟨(R u82 Z1121 82),(R Z5035 u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2070,Z5519,Z2070,Z2070⟩,⟨Z2855,Z5956,Z2855,Z2855⟩⟩,⟨⟨Z486,Z4300,Z7468,Z486⟩,⟨(R u82 Z1322 82),(R Z5132 u100 100),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u12 Z2246 12),(R Z5628 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u57 Z3021 57),Z6292,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4594,(R Z7825 u116 116),(R u7 Z710 7)⟩,⟨Z1726,Z5246,Z1726,Z1726⟩,⟨Z2452,(R Z5700 u100 100),Z2452,Z2452⟩,⟨Z3469,Z6715,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,Z6885,(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z4949,Z970,Z970⟩,⟨Z1956,Z5369,Z1956,Z1956⟩,⟨Z2686,Z5810,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z330 71),(R Z4142 u100 100),Z7159,(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5056,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2119 121),(R Z5564 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2876,(R Z6024 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z551 12),Z4428,Z7618,(R u12 Z551 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5153,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2269,Z5649,Z2269,Z2269⟩,⟨(R (R Z3092 u58 58) u64 64),Z6432,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z762,(R Z4638 u109 109),Z762,Z762⟩,⟨Z1787,Z5276,Z1787,Z1787⟩,⟨Z2507,Z5722,Z2507,Z2507⟩,⟨Z3530,(R Z6746 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3829,(R Z6915 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨Z1023,(R Z4993 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5387,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2766,(R Z5828 u109 109),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z362 71),Z4182,Z7232,(R u71 Z362 71)⟩,⟨Z1210,Z5078,Z1210,Z1210⟩,⟨Z2189,(R (R Z5590 u100 100) u109 109),Z2189,Z2189⟩,⟨(R (R Z2926 u116 116) u128 128),Z6104,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z603,(R Z4478 u100 100),Z7672,Z603⟩,⟨(R u95 (R u91 Z1584 91) 95),Z5178,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5665 u100 100),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u95 Z3255 95),Z6512,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z807 u76 76),Z4675,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1821,Z5298,Z1821,Z1821⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z5741,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3613,Z6776,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,Z6828,(R u65 Z24 65)⟩,⟨(R u82 Z901 82),Z4732,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1844,Z5339,Z1844,Z1844⟩,⟨Z2657,(R Z5767 u109 109),Z2657,Z2657⟩⟩,⟨⟨Z291,Z4052,(R Z7029 u116 116),Z291⟩,⟨Z1079,Z5018,Z1079,Z1079⟩,⟨Z2041,Z5407,Z2041,Z2041⟩,⟨Z2833,Z5860,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z431 65),(R Z4268 u100 100),Z7332,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5120,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,Z5615,Z2234,Z2234⟩,⟨(R u121 Z2960 121),Z6236,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u46 Z667 46),Z4556,Z7799,(R u46 Z667 46)⟩,⟨(R u65 Z1694 65),Z5207,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2426,(R (R Z5686 u100 100) u109 109),Z2426,Z2426⟩,⟨Z3382,Z6680,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,Z6869,(R u65 Z62 65)⟩,⟨Z917,Z4932,Z917,Z917⟩,⟨(R Z1922 u109 109),(R Z5356 u100 100),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2674,Z5786,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),Z4110,Z7101,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5039,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),(R (R Z5524 u100 100) u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2859,Z5972,Z2859,Z2859⟩⟩,⟨⟨(R Z490 u76 76),Z4312,Z7476,(R Z490 u76 76)⟩,⟨(R u91 Z1381 91),(R Z5136 u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u12 Z2251 12),Z5632,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u121 Z3045 121),Z6324,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4610,Z7831,(R u7 Z723 7)⟩,⟨Z1746,(R Z5252 u100 100),Z1746,Z1746⟩,⟨Z2459,(R Z5704 u100 100),Z2459,Z2459⟩,⟨Z3498,Z6728,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,Z6890,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),Z4977,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1966,Z5373,Z1966,Z1966⟩,⟨Z2719,Z5816,Z2719,Z2719⟩⟩,⟨⟨Z334,(R Z4160 u109 109),(R Z7168 u116 116),Z334⟩,⟨Z1193,Z5063,Z1193,Z1193⟩,⟨Z2136,Z5577,Z2136,Z2136⟩,⟨Z2885,Z6036,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z555 12),(R Z4440 u109 109),(R Z7625 u116 116),(R u12 Z555 12)⟩,⟨Z1447,Z5163,Z1447,Z1447⟩,⟨(R Z2289 u100 100),(R Z5653 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6448,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u12 Z776 12),(R Z4644 u109 109),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1791,Z5283,Z1791,Z1791⟩,⟨(R u121 Z2535 121),(R Z5727 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,Z6756,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,Z6934,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R Z4998 u100 100),Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R Z5391 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2771,(R Z5832 u109 109),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z366 71),(R Z4208 u100 100),Z7266,(R u71 Z366 71)⟩,⟨Z1219,Z5083,Z1219,Z1219⟩,⟨Z2207,(R Z5594 u100 100),Z2207,Z2207⟩,⟨(R u57 Z2939 57),Z6128,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R Z4488 u100 100),(R Z7680 u116 116),Z621⟩,⟨(R u95 (R u91 Z1591 91) 95),Z5184,(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5669 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3320,(R Z6528 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z5302,Z1825,Z1825⟩,⟨(R u82 Z2593 82),Z5751,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3620,Z6788,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42124 ok42124)
