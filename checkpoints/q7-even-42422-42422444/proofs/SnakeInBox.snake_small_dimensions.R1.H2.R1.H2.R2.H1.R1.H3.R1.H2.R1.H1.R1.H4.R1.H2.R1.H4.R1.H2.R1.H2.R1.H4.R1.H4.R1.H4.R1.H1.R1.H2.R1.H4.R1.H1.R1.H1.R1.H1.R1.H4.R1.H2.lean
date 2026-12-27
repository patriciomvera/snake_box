import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s16745 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9150539922645040398388) (lf 155659) (lf 155659)) (node (lf 8120606745) (lf 738672804677025814) (lf 8120606745) (lf 8120606745)) (lf 61029942616135) (lf 3285391)) (node (node (lf 10182836931263069331474) (lf 9150593969139103825978) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 15637995657) (lf 16175177957) (lf 13690830859)) (node (node (lf 10671579287) (lf 128657893703776) (lf 10671579287) (lf 10671579287)) (lf 16174948559) (lf 7986798679) (lf 136349643374616)) (node (node (lf 90673421238057828838834188) (lf 7453232278088559411208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14161633435) (lf 3375405) (lf 7822239236948668891180))) (node (node (node (lf 882795696851353736) (lf 9150620987438333214772) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 4094009373) (lf 738675003700281370) (lf 4094009373) (lf 4094009373)) (lf 9076870068535266164902) (lf 3219847)) (node (node (lf 118209782161559) (lf 8265105227498765598796) (lf 118209782161559) (lf 118209782161559)) (lf 1663051) (lf 131407344877774) (lf 15301640203)) (node (node (lf 55528894341157) (lf 136355146301546) (lf 55528894341157) (lf 55528894341157)) (lf 102762974726248130400632852) (lf 1007723) (lf 8486313007608072929308)) (node (node (lf 4228243499) (lf 6051198665889813790732) (lf 4228243499) (lf 4228243499)) (lf 15101305045) (lf 3277119) (lf 8412670155297269645356))) (node (node (node (lf 112711552868493) (lf 8634031089679745056822) (lf 112711552868493) (lf 112711552868493)) (node (lf 4765294659) (lf 7674611236765148987428) (lf 4765294659) (lf 4765294659)) (lf 136905372803301) (lf 10200743947)) (node (node (lf 119307280507029) (lf 8412724220483030745172) (lf 119307280507029) (lf 119307280507029)) (lf 8707854109071898132676) (lf 974965) (lf 6715425574329711493144)) (node (node (lf 319525) (lf 5682227753418909384712) (lf 319525) (lf 319525)) (lf 122609976533143) (lf 17249018097) (lf 9150503880653881835548)) (node (node (lf 1482805) (lf 7010456379322219577356) (lf 1482805) (lf 1482805)) (lf 123710025179345) (lf 3539277) (lf 8855491092258906521644))) (node (node (node (lf 2214731785) (lf 8265060181606887161914) (lf 2214731785) (lf 2214731785)) (lf 12027736546106338197510) (lf 1062978719843958954) (lf 1080958476085461003)) (node (node (lf 51129505521677) (lf 136353669906516) (lf 51129505521677) (lf 51129505521677)) (lf 14966989007) (lf 1859795) (lf 8634031073187070640152)) (node (node (lf 860209) (lf 6125012661583527231496) (lf 860209) (lf 860209)) (lf 119311441764505) (lf 3244303) (lf 8855473069064303984668)) (node (node (lf 100617327796375) (lf 8560199054298754662412) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3375461) (lf 8633913994989921583156)))) (node (node (node (node (lf 548883) (lf 8486466143189543338036) (lf 548883) (lf 548883)) (node (lf 94905178124558541550665770) (lf 6272640665065582018582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 61029808136231) (lf 3457393)) (node (node (lf 12147957909) (lf 126456320278586) (lf 12147957909) (lf 12147957909)) (lf 15638143173) (lf 15906676909) (lf 1080980466318344203)) (node (node (lf 14966579351) (lf 8855473108646722584676) (lf 14966579351) (lf 14966579351)) (lf 16175079633) (lf 16712130775) (lf 8412490002516081475612)) (node (node (lf 130303739125901) (lf 8781397851398063046664) (lf 130303739125901) (lf 130303739125901)) (lf 120960373571738) (lf 3506477) (lf 8264979109117012951084))) (node (node (node (lf 581639) (lf 9150666023434607001652) (lf 581639) (lf 581639)) (node (lf 11732412989545260630046) (lf 8560036932408750424090) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7047274597) (lf 3441021)) (node (node (lf 117659959279767) (lf 8855446073854818779212) (lf 117659959279767) (lf 117659959279767)) (lf 13893214411) (lf 13577312605488510992464) (lf 15704342539)) (node (node (lf 15369412773) (lf 909804098797781004) (lf 15369412773) (lf 15369412773)) (lf 9003002018649834406036) (lf 1007677) (lf 98966515908636)) (node (node (lf 7449600047) (lf 7010429357724455305228) (lf 7449600047) (lf 7449600047)) (lf 14832803997) (lf 3227973) (lf 9150539918246993887276))) (node (node (node (lf 112711552966797) (lf 8412724203990356328502) (lf 112711552966797) (lf 112711552966797)) (node (lf 55531042086981) (lf 8560054953404329705510) (lf 55531042086981) (lf 55531042086981)) (lf 1117024664621465828) (lf 1008892084880637963)) (node (node (lf 118757524684936) (lf 9150593983432754987092) (lf 118757524684936) (lf 118757524684936)) (lf 8707854107422429315212) (lf 1007715) (lf 8855247886883911794712)) (node (node (lf 3288653833) (lf 8559919828922833928200) (lf 3288653833) (lf 3288653833)) (lf 9076798002144061472918) (lf 2105585) (lf 8486457122796149047324)) (node (node (lf 33538661720085) (lf 6272631652368769122316) (lf 33538661720085) (lf 33538661720085)) (lf 1153045214564942032) (lf 3260753) (lf 7527091336166825705524))) (node (node (node (lf 14026940557) (lf 8486457139288823463994) (lf 14026940557) (lf 14026940557)) (lf 15503843527) (lf 7315742797) (lf 1080962874132037643)) (node (node (lf 120956816408724) (lf 125358687682646) (lf 120956816408724) (lf 120956816408724)) (lf 16040714443) (lf 991349) (lf 117657945423896)) (node (node (lf 1400875) (lf 999873890375434248) (lf 1400875) (lf 1400875)) (lf 15101272277) (lf 3227927) (lf 9150666010240467468316)) (node (node (lf 1107989974220161190) (lf 6051225691885624573972) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 59930162274341) (lf 3506533) (lf 7822338320538517733428)))) (node (node (node (node (lf 1351817) (lf 8855446060660679245876) (lf 1351817) (lf 1351817)) (node (lf 104466155454634) (lf 8191102048734865047574) (lf 104466155454634) (lf 104466155454634)) (lf 128108608413863) (lf 3424627)) (node (node (lf 14295670933) (lf 136351925076026) (lf 14295670933) (lf 14295670933)) (lf 15638077577) (lf 13503516619794991923246) (lf 1026943867054456843)) (node (node (lf 10625473221738958618640) (lf 9150666049822886068324) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5839167571) (lf 16577650871) (lf 94568469331996)) (node (node (lf 1062946280693907620) (lf 7674737322161552801800) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510321693) (lf 3473717) (lf 7822338316140471222316))) (node (node (node (lf 10268844169) (lf 8264979114614571089974) (lf 10268844169) (lf 10268844169)) (node (lf 105015911309471) (lf 1044926379994693664) (lf 105015911309471) (lf 105015911309471)) (lf 7584161893) (lf 3383707)) (node (node (lf 2214797335) (lf 126457528238156) (lf 2214797335) (lf 2214797335)) (lf 128656686547147) (lf 132507192074417) (lf 16643981323)) (node (node (lf 6912598055) (lf 909817292937314340) (lf 6912598055) (lf 6912598055)) (lf 1761367) (lf 892989) (lf 8264979100320919928860)) (node (node (lf 16174686381) (lf 7674512144379207122956) (lf 16174686381) (lf 16174686381)) (lf 15101321423) (lf 3293511) (lf 8486511174787770613804))) (node (node (node (lf 1302673) (lf 8486529194683838267446) (lf 1302673) (lf 1302673)) (node (lf 15369609413) (lf 8191210143922015158310) (lf 15369609413) (lf 15369609413)) (lf 109412288176133265261609002) (lf 10469212171)) (node (node (lf 12550643867) (lf 8855473099850629562452) (lf 12550643867) (lf 12550643867)) (lf 5436465223) (lf 811059) (lf 102264782405656)) (node (node (lf 7046750217) (lf 6051198663690790535176) (lf 7046750217) (lf 7046750217)) (lf 66526426882133) (lf 3178761) (lf 8412724189696705167388)) (node (node (lf 1098977826827436180) (lf 8560036924712169029644) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6913040483) (lf 3424597) (lf 9150404814656219037748))) (node (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 14564253893) (lf 7584194605) (lf 1053944574500093963)) (node (node (lf 2214846491) (lf 9150666042126304673878) (lf 2214846491) (lf 2214846491)) (lf 1712209) (lf 2040053) (lf 123155503644696)) (node (node (lf 12483657899) (lf 7231862342004387381256) (lf 12483657899) (lf 12483657899)) (lf 136903762026649) (lf 3178785) (lf 7822230229749414133804)) (node (node (lf 450613) (lf 747678904554356756) (lf 450613) (lf 450613)) (lf 107598678076771388835266596) (lf 3424615) (lf 8855355988668131672116)))) (node (node (node (node (lf 1613965) (lf 8855464075059188760628) (lf 1613965) (lf 1613965)) (node (lf 4094124077) (lf 7969849206241004863510) (lf 4094124077) (lf 4094124077)) (lf 9076870068535266394310) (lf 3424633)) (node (node (lf 84023517546408279848181766) (lf 8634031101774372962380) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1044949476048404616) (lf 131957436268774) (lf 15033171979)) (node (node (lf 1351717) (lf 9150666050922397696102) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 1153058410315284712) (lf 7822230220953321111580)) (node (node (lf 3288719399) (lf 8781695088973470040072) (lf 3288719399) (lf 3288719399)) (lf 1843421) (lf 3473723) (lf 8855355984270085161004))) (node (node (node (lf 614411) (lf 9150503894947532996662) (lf 614411) (lf 614411)) (node (lf 17181425840) (lf 8191102056431446442020) (lf 17181425840) (lf 17181425840)) (lf 15638257893) (lf 1008889885857349643)) (node (node (lf 1677893641) (lf 136353133035596) (lf 1677893641) (lf 1677893641)) (lf 42336231399437) (lf 9445818464107210014896) (lf 85772107743256)) (node (node (lf 1884327) (lf 1044926381270302758) (lf 1884327) (lf 1884327)) (lf 52232641372183) (lf 2105565) (lf 9150422815860589019164)) (node (node (lf 3959873587) (lf 8781316788803793485836) (lf 3959873587) (lf 3959873587)) (lf 1843297) (lf 3375437) (lf 123156845821996))) (node (node (node (lf 1187857) (lf 128655075131446) (lf 1187857) (lf 1187857)) (node (lf 1876165) (lf 8560289140584953397286) (lf 1876165) (lf 1876165)) (lf 131407411765419) (lf 963864884028997643)) (node (node (lf 18143888236557) (lf 9150639019429028773972) (lf 18143888236557) (lf 18143888236557)) (lf 6375989319) (lf 2007251) (lf 8855355973274968883224)) (node (node (lf 303113) (lf 6124994647185017716744) (lf 303113) (lf 303113)) (lf 66526963769429) (lf 3244301) (lf 123155772080156)) (node (node (lf 4228309031) (lf 8560054939110678544396) (lf 4228309031) (lf 4228309031)) (lf 6913024035) (lf 3277151) (lf 7896044232040197341236))) (node (node (node (lf 29139004497941) (lf 8412724206189379584058) (lf 29139004497941) (lf 29139004497941)) (lf 15638077639) (lf 16175177963) (lf 1026932871938015243)) (node (node (lf 2080595991) (lf 9150621011627589025888) (lf 2080595991) (lf 2080595991)) (lf 12396716473473078771728) (lf 2023543) (lf 125354526933016)) (node (node (lf 1417261) (lf 8781388844198808289288) (lf 1417261) (lf 1417261)) (lf 16711884953) (lf 3227943) (lf 8486313016404165951532)) (node (node (lf 991287) (lf 8191093040436098662420) (lf 991287) (lf 991287)) (lf 9003056068993060733092) (lf 3441003) (lf 8265096207105371308084))))) (node (node (node (node (node (lf 286731) (lf 116560312827956) (lf 286731) (lf 286731)) (node (lf 991257) (lf 999881586956828694) (lf 991257) (lf 991257)) (lf 61029942616103) (lf 3309935)) (node (node (lf 10537345173) (lf 123157785346106) (lf 10537345173) (lf 10537345173)) (lf 14564335813) (lf 16175177933) (lf 1008922871206674443)) (node (node (lf 12819095707) (lf 9150666047623862812768) (lf 12819095707) (lf 12819095707)) (lf 15101206733) (lf 7986798647) (lf 6641602571436743295004)) (node (node (lf 90673421238059478307602444) (lf 7674593206973476683784) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 122060556353738) (lf 3391789) (lf 8264961094718503436332))) (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (node (lf 1564735) (lf 747682203089240090) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 3375485)) (node (node (lf 100066162573463) (lf 8412724216084984234060) (lf 100066162573463) (lf 100066162573463)) (lf 12175202411205714526218) (lf 1974385) (lf 15435874315)) (node (node (lf 12148121765) (lf 136355548954736) (lf 12148121765) (lf 12148121765)) (lf 102762974726246480931749908) (lf 1007675) (lf 8633886960198017777692)) (node (node (lf 7449468971) (lf 6124985642184786214924) (lf 7449468971) (lf 7449468971)) (lf 15101305037) (lf 3350935) (lf 8486457131592242069548))) (node (node (node (lf 11611119757) (lf 8855392018564662329398) (lf 11611119757) (lf 11611119757)) (node (lf 5033730115) (lf 8191120070829955956772) (lf 5033730115) (lf 5033730115)) (lf 16175145189) (lf 774704900767711243)) (node (node (lf 119307280507017) (lf 8486511196778003169364) (lf 119307280507017) (lf 119307280507017)) (lf 8117504253868195217548) (lf 1007735) (lf 7896017195049270280216)) (node (node (lf 2617548809) (lf 630578716770140168) (lf 2617548809) (lf 2617548809)) (lf 9076798002144061571270) (lf 17249018081) (lf 112160655638556)) (node (node (lf 3557187605) (lf 738667307118886924) (lf 3557187605) (lf 3557187605)) (lf 9445746397716005191888) (lf 3178833) (lf 9150638997438796218412))) (node (node (node (lf 5435957257) (lf 112162668904506) (lf 5435957257) (lf 5435957257)) (lf 12027736550504854511622) (lf 1941613) (lf 1116987273641295883)) (node (node (lf 85837127663781805736280076) (lf 8412724221582542372950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16040730831) (lf 1859763) (lf 8855392002071987912728)) (node (node (lf 7046832137) (lf 8559982879317617229832) (lf 7046832137) (lf 7046832137)) (lf 16711885015) (lf 3260687) (lf 9150620974244193681436)) (node (node (lf 105015642742935) (lf 8781695091172493295628) (lf 105015642742935) (lf 105015642742935)) (lf 59930430971973) (lf 3391845) (lf 8855274923874838855732)))) (node (node (node (node (lf 9518817198302440800262) (lf 117659824472116) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 94905178124558541550600218) (lf 7010510428015306260502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 108203214782563847118798886) (lf 3482023)) (node (node (lf 14295441557) (lf 128655343566906) (lf 14295441557) (lf 14295441557)) (lf 14564237449) (lf 15906480301) (lf 1117009263874179083)) (node (node (lf 14966841503) (lf 9150621013826612281444) (lf 14966841503) (lf 14966841503)) (lf 15101206673) (lf 16712130743) (lf 8486276978811053899804)) (node (node (lf 97318390243469) (lf 8560054936911655288840) (lf 97318390243469) (lf 97318390243469)) (lf 1810525) (lf 3522861) (lf 8486340038001930223660))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (node (lf 12819325111) (lf 7231889373497756303386) (lf 12819325111) (lf 12819325111)) (lf 7584161895) (lf 3473789)) (node (node (lf 1253401) (lf 9150593979034708475980) (lf 1253401) (lf 1253401)) (lf 129206509478091) (lf 13577312605488510992432) (lf 1117024657037197323)) (node (node (lf 125356406571173) (lf 747680009770287126) (lf 125356406571173) (lf 125356406571173)) (lf 9002984002601856041108) (lf 958557) (lf 7822239228152575868956)) (node (node (lf 1450033) (lf 7231790286609372577804) (lf 1450033) (lf 1450033)) (lf 14832738461) (lf 3162439) (lf 116559775957036))) (node (node (node (lf 918828892453732493) (lf 8634085132875273601078) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1459212463857246274) (lf 8560081975002093977638) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1925227) (lf 1026906483658555403)) (node (node (lf 118757524668552) (lf 123159530176596) (lf 118757524668552) (lf 118757524668552)) (lf 8707854109071898083468) (lf 1007699) (lf 98966247473176)) (node (node (lf 7046832167) (lf 5534689829625983565832) (lf 7046832167) (lf 7046832167)) (lf 9076798001593970114710) (lf 2105569) (lf 9150539909450900865052)) (node (node (lf 93091568025196665124454420) (lf 6272640659568023879692) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1153045214564909264) (lf 3342673) (lf 7822239241346715402292))) (node (node (node (lf 11879456905) (lf 8634031091878768312378) (lf 11879456905) (lf 11879456905)) (lf 15503909063) (lf 7315742765) (lf 12080021515)) (node (node (lf 120956816408716) (lf 8855473100950141190230) (lf 120956816408716) (lf 120956816408716)) (lf 14966972615) (lf 958565) (lf 8412724187497681911832)) (node (node (lf 58827831877675) (lf 1044909887320227848) (lf 58827831877675) (lf 58827831877675)) (lf 123709622493337) (lf 3277079) (lf 136349911810076)) (node (node (lf 1107989974220161174) (lf 6125012668180596998164) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 107598678076773038304280644) (lf 3539301) (lf 8265060178308352278580)))) (node (node (node (node (lf 1613961) (lf 9150593965840568942644) (lf 1613961) (lf 1613961)) (node (lf 104466155454618) (lf 8560036930209727168534) (lf 104466155454618) (lf 104466155454618)) (lf 131407143526567) (lf 3473779)) (node (node (lf 954862087519273109) (lf 8265096220299510841420) (lf 954862087519273109) (lf 954862087519273109)) (lf 15638143113) (lf 132507192090855) (lf 1053965465221333003)) (node (node (lf 10625756950164884619280) (lf 131956697071716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14430150867) (lf 2039929) (lf 6715425576528734748700)) (node (node (lf 1062946280693907596) (lf 8560199052099731406856) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6241820749) (lf 3522869) (lf 8265060173910305767468))) (node (node (node (lf 106507) (lf 102266795671606) (lf 106507) (lf 106507)) (node (lf 105015844192414) (lf 909820588183601184) (lf 105015844192414) (lf 105015844192414)) (lf 8121032805) (lf 774702701744422923)) (node (node (lf 48930482233367) (lf 8855491109851092566092) (lf 48930482233367) (lf 48930482233367)) (lf 1679437) (lf 132507191877809) (lf 6346382606463792283672)) (node (node (lf 6912663591) (lf 1103509463061299236) (lf 6912663591) (lf 6912663591)) (lf 52232775721031) (lf 761917) (lf 8412553052910864777244)) (node (node (lf 16174686353) (lf 7969660049559096819724) (lf 16174686353) (lf 16174686353)) (lf 15101321375) (lf 3162443) (lf 8634085127377715462188))) (node (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (node (lf 1679557) (lf 8560145025396877279270) (lf 1679557) (lf 1679557)) (lf 109412288176133265261412394) (lf 837764092583575563)) (node (node (lf 102265185861787) (lf 9150621005030519259220) (lf 102265185861787) (lf 102265185861787)) (lf 6376005711) (lf 679987) (lf 7822338305145354944536)) (node (node (lf 401445) (lf 8559955857719852957704) (lf 401445) (lf 401445)) (lf 48934106603545) (lf 3227913) (lf 8486511165991677591580)) (node (node (lf 134152566636692) (lf 8781397853597086302220) (lf 134152566636692) (lf 134152566636692)) (lf 7181475939) (lf 3473749) (lf 100067638165556))) (node (node (node (lf 1812127763) (lf 8412679170193105797178) (lf 1812127763) (lf 1812127763)) (lf 15637995717) (lf 7315693645) (lf 1080966172666970123)) (node (node (lf 2214846487) (lf 136353804124246) (lf 2214846487) (lf 2214846487)) (lf 62128917192781) (lf 2007269) (lf 8486529178191163850776)) (node (node (lf 15704883371) (lf 7674584199774221926408) (lf 15704883371) (lf 15704883371)) (lf 16711950553) (lf 3211553) (lf 7896017206044386557996)) (node (node (lf 3691421721) (lf 855765297221861396) (lf 3691421721) (lf 3691421721)) (lf 107598678076773038304034852) (lf 3457383) (lf 9150503893848021368884)))) (node (node (node (node (lf 1351829) (lf 9150611980239078457396) (lf 1351829) (lf 1351829)) (node (lf 4094124061) (lf 8191210135125922136086) (lf 4094124061) (lf 4094124061)) (lf 9076870068535266394278) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 8855392030659290234956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1044953874094915720) (lf 1080995317913796814) (lf 1053967664244621323)) (node (node (lf 3557138469) (lf 131956831289446) (lf 3557138469) (lf 3557138469)) (lf 51132995625029) (lf 1153058410315284696) (lf 7896017197248293535772)) (node (node (lf 4228259887) (lf 5534689831825006821388) (lf 4228259887) (lf 4228259887)) (lf 1810645) (lf 3506491) (lf 9150503889449974857772))) (node (node (node (lf 42334217805837) (lf 112162400469046) (lf 42334217805837) (lf 42334217805837)) (node (lf 2097342) (lf 8560036937906308562980) (lf 2097342) (lf 2097342)) (lf 136905372803303) (lf 1026904284635267083)) (node (node (lf 2214797321) (lf 8412679184486756958292) (lf 2214797321) (lf 2214797321)) (lf 44535388872717) (lf 8892402629997261095088) (lf 6641602569237720039448)) (node (node (lf 15436529831) (lf 909820591472197674) (lf 15436529831) (lf 15436529831)) (lf 119311441748119) (lf 2007277) (lf 102265050841116)) (node (node (lf 12282405043) (lf 6124994649384040972300) (lf 12282405043) (lf 12282405043)) (lf 53332690018385) (lf 3440973) (lf 8855464070661142249516))) (node (node (node (lf 1140957193) (lf 131953610063926) (lf 1140957193) (lf 1140957193)) (node (lf 125908377247941) (lf 8781695105466144456742) (lf 125908377247941) (lf 125908377247941)) (lf 1071986469458690250) (lf 1008900880973791243)) (node (node (lf 15944730714125) (lf 128657088397396) (lf 15944730714125) (lf 15944730714125)) (lf 7449731143) (lf 2023651) (lf 112160387203096)) (node (node (lf 860197) (lf 8191029983444245594120) (lf 860197) (lf 860197)) (lf 66526963769369) (lf 3260685) (lf 8634103132980131954716)) (node (node (lf 4228309015) (lf 7453376395475658784780) (lf 4228309015) (lf 4228309015)) (lf 15504023779) (lf 3318163) (lf 8264979113515059462196))) (node (node (node (lf 46731190542357) (lf 8486511182484352008250) (lf 46731190542357) (lf 46731190542357)) (lf 14027382921) (lf 15906726117) (lf 1053954470104891403)) (node (node (lf 4228112411) (lf 126458870415456) (lf 4228112411) (lf 4228112411)) (lf 14027448525) (lf 8121147495) (lf 8855473066865280729112)) (node (node (lf 24741897609229) (lf 6272640657369000624136) (lf 24741897609229) (lf 24741897609229)) (lf 9150593986187843240088) (lf 3260711) (lf 8633886968994110799916)) (node (node (lf 8120623129) (lf 8560036929110215540756) (lf 8120623129) (lf 8120623129)) (lf 9003074083391570215076) (lf 3457387) (lf 8412670159695316156468))))) (node (node (node (node (node (lf 548875) (lf 8265105214304626065460) (lf 548875) (lf 548875)) (node (lf 1531963) (lf 6125057705276382412822) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 3408241)) (node (node (lf 99516339658901) (lf 9150611983537613340730) (lf 99516339658901) (lf 99516339658901)) (lf 15638077637) (lf 16175177901) (lf 1026937269984591883)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (lf 16174948557) (lf 7986667575) (lf 7822194192156302082076)) (node (node (lf 97318390292645) (lf 8191102041038283653128) (lf 97318390292645) (lf 97318390292645)) (lf 122060556353690) (lf 3440941) (lf 100067101294636))) (node (node (node (lf 188423) (lf 8855491096656953032756) (lf 188423) (lf 188423)) (node (lf 11732412989545260630046) (lf 855768595756744730) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1908841) (lf 3391869)) (node (node (lf 117658348617879) (lf 8486511192379956658252) (lf 117658348617879) (lf 117658348617879)) (lf 99740291179273090748661770) (lf 62129856913489) (lf 1080992560946429963)) (node (node (lf 125906229502117) (lf 1103463281961631756) (lf 125906229502117) (lf 125906229502117)) (lf 102762974726248130400518164) (lf 1007725) (lf 8855247889082935050268)) (node (node (lf 4228243495) (lf 6272559594774731063308) (lf 4228243495) (lf 4228243495)) (lf 15101304989) (lf 3547567) (lf 8634031084182186917932))) (node (node (node (lf 13758603405) (lf 116560447045686) (lf 13758603405) (lf 13758603405)) (node (lf 5033746499) (lf 8560081973902582349860) (lf 5033746499) (lf 5033746499)) (lf 16712016101) (lf 810733698323546123)) (node (node (lf 84122707067016) (lf 8634085149367948017748) (lf 84122707067016) (lf 84122707067016)) (lf 8707800064226900869260) (lf 974947) (lf 8264952076524132401176)) (node (node (lf 7046750245) (lf 6051162634893771505672) (lf 7046750245) (lf 7046750245)) (lf 8191327264458147414166) (lf 2105593) (lf 8265096193911231774748)) (node (node (lf 4094074917) (lf 747674506507845644) (lf 4094074917) (lf 4094074917)) (lf 1013431976714764496) (lf 3211601) (lf 9150666019036560490540))) (node (node (node (lf 5436088337) (lf 8265096210403906191418) (lf 5436088337) (lf 5436088337)) (lf 98531217821735768159698950) (lf 7584194667) (lf 11543085067)) (node (node (lf 85837127663780156267462668) (lf 8855446079352376918102) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 13893198023) (lf 1728691) (lf 116558433779736)) (node (node (lf 860169) (lf 738665108095631368) (lf 860169) (lf 860169)) (lf 14564384921) (lf 3195157) (lf 126454307012636)) (node (node (lf 135801968320663) (lf 675621310113693716) (lf 135801968320663) (lf 135801968320663)) (lf 59930430971941) (lf 3424613) (lf 9150422829054728552500)))) (node (node (node (node (lf 1155209) (lf 8412724202890844700724) (lf 1155209) (lf 1155209)) (node (lf 94905178115550791936065562) (lf 7305658333195195957270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 128108608643239) (lf 3359091)) (node (node (lf 117110136316053) (lf 9150666026733141884986) (lf 117110136316053) (lf 117110136316053)) (lf 15637979273) (lf 1957999) (lf 14227767307)) (node (node (lf 53328528793629) (lf 126459138850916) (lf 53328528793629) (lf 53328528793629)) (lf 16174948497) (lf 16577781975) (lf 8633850931400998748188)) (node (node (lf 130304007577765) (lf 8560081958509419560968) (lf 130304007577765) (lf 130304007577765)) (lf 6510321749) (lf 3391797) (lf 9150422824656682041388))) (node (node (node (lf 1188963496839159814) (lf 136351522422836) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12819325087) (lf 747687700647411744) (lf 12819325087) (lf 12819325087)) (lf 8121032807) (lf 3506557)) (node (node (lf 1677910037) (lf 123158993305676) (lf 1677910037) (lf 1677910037)) (lf 15772262603) (lf 13577312604388730732592) (lf 16107044875)) (node (node (lf 1368103) (lf 765696607303057434) (lf 1368103) (lf 1368103)) (lf 9003002017000365523092) (lf 958525) (lf 8264961085922410414108)) (node (node (lf 7583703085) (lf 7305577262904345001996) (lf 7583703085) (lf 7583703085)) (lf 12913153249393488019486) (lf 3227975) (lf 9150548925446248644652))) (node (node (node (lf 385035) (lf 8855446061760190873654) (lf 385035) (lf 385035)) (node (lf 1459221259950268482) (lf 7305766428382346068006) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 61030076604459) (lf 1053928081825431563)) (node (node (lf 1269787) (lf 9150611997831264501844) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 1007667) (lf 7822239225953552613400)) (node (node (lf 319497) (lf 5682263782215928414216) (lf 319497) (lf 319497)) (lf 1777753) (lf 3162371) (lf 116558702215196)) (node (node (lf 134152566751396) (lf 7305658327697637818380) (lf 134152566751396) (lf 134152566751396)) (lf 1153045214430691536) (lf 3375445) (lf 7896026217641687826484))) (node (node (node (lf 14027202705) (lf 8855392020763685584954) (lf 14027202705) (lf 14027202705)) (lf 126458200178887) (lf 7584194661) (lf 12214255627)) (node (node (lf 120956816359564) (lf 126458199326806) (lf 120956816359564) (lf 120956816359564)) (lf 16040714439) (lf 958549) (lf 8634085116382599184408)) (node (node (lf 90068884532267570048622602) (lf 6125057697579801018376) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 16711885013) (lf 3326231) (lf 6862999537914772619308)) (node (node (lf 1107986125593821334) (lf 7010456383720266088468) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 107598678076773038304280612) (lf 3359079) (lf 8412634130898297126964)))) (node (node (node (node (lf 1220749) (lf 123157382692916) (lf 1220749) (lf 1220749)) (node (lf 102816283967642) (lf 8781397859094644441110) (lf 102816283967642) (lf 102816283967642)) (lf 135805726941351) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 8412670172889455689804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1044953874766020804) (lf 132507192090831) (lf 1080987063388209163)) (node (node (lf 10625756950164750401552) (lf 136354743648356) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1745107) (lf 13872496543863466164312) (lf 6862999529118679597084)) (node (node (lf 1062944631225090188) (lf 8560226073697495678984) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6241820701) (lf 3359035) (lf 8412634126500250615852))) (node (node (node (lf 221195) (lf 7822338321638029361206) (lf 221195) (lf 221195)) (node (lf 17248542897) (lf 6494001601647080685604) (lf 17248542897) (lf 17248542897)) (lf 8121098345) (lf 918817891967762443)) (node (node (lf 1677910025) (lf 9150639015030982262860) (lf 1677910025) (lf 1677910025)) (lf 44535388921925) (lf 132506789224625) (lf 6715317487938654404632)) (node (node (lf 88859811120685952352403462) (lf 1044925281758674980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232775720983) (lf 14020074998952721350716) (lf 8633913981795782049820)) (node (node (lf 131953275011216) (lf 8191020978444014092300) (lf 131953275011216) (lf 131953275011216)) (lf 14967038111) (lf 3195211) (lf 8855446056262632734764))) (node (node (node (lf 1695903) (lf 8855473083357955145782) (lf 1695903) (lf 1695903)) (node (lf 15369674949) (lf 8560199068592405823526) (lf 15369674949) (lf 15369674949)) (lf 109412288167125515646877738) (lf 918828887084204043)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 7449747535) (lf 111830139851395718072385586) (lf 8265060162915189489688)) (node (node (lf 3288637449) (lf 675614713043927048) (lf 3288637449) (lf 3288637449)) (lf 66526963769431) (lf 3260681) (lf 8855446047466539712540)) (node (node (lf 1499191) (lf 7305676342096147333132) (lf 1499191) (lf 1499191)) (lf 7181492323) (lf 3490133) (lf 7527109350565335220276))) (node (node (node (lf 1220629) (lf 9150548933142830039098) (lf 1220629) (lf 1220629)) (lf 13356277897) (lf 7315693613) (lf 12482723851)) (node (node (lf 4228128799) (lf 9150612004428334268512) (lf 4228128799) (lf 4228128799)) (lf 12396644407632502292496) (lf 2007253) (lf 8855464059666025971736)) (node (node (lf 128655344107691) (lf 8191093033839028895752) (lf 128655344107691) (lf 128655344107691)) (lf 15101272217) (lf 3244321) (lf 8264952087519248678956)) (node (node (lf 8120623157) (lf 7305649324896429572116) (lf 8120623157) (lf 8120623157)) (lf 9003074085041039229124) (lf 3359083) (lf 112162266251316)))) (node (node (node (node (lf 1613973) (lf 125356405981236) (lf 1613973) (lf 1613973)) (node (lf 4094074925) (lf 8560145016600784257046) (lf 4094074925) (lf 4094074925)) (lf 8781695141208057757862) (lf 3473785)) (node (node (lf 100615985504407) (lf 9150539935839179931724) (lf 100615985504407) (lf 100615985504407)) (lf 1044953874766020744) (lf 131957436268750) (lf 1080989262411497483)) (node (node (lf 6778363941) (lf 136354877866086) (lf 6778363941) (lf 6778363941)) (lf 46734814781461) (lf 1121531563521933528) (lf 8264952078723155656732)) (node (node (lf 7449485359) (lf 5682263784414951669772) (lf 7449485359) (lf 7449485359)) (lf 1810637) (lf 3522875) (lf 112161729380396))) (node (node (node (lf 9887652997286160605194) (lf 8265096208204882935862) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 17181425840) (lf 8781397866791225835556) (lf 17181425840) (lf 17181425840)) (lf 16175145191) (lf 1053925882802143243)) (node (node (lf 48930482233353) (lf 8855401042256591503444) (lf 48930482233353) (lf 48930482233353)) (lf 100344827939109294114947084) (lf 9445818464106941382832) (lf 7822194189957278826520)) (node (node (lf 15436529831) (lf 1044953869060997208) (lf 15436529831) (lf 15436529831)) (lf 122610110881943) (lf 1941725) (lf 7822338307344378200092)) (node (node (lf 12550840499) (lf 6051225687487578062860) (lf 12550840499) (lf 12550840499)) (lf 53332689952801) (lf 3457357) (lf 9150611975841031946284))) (node (node (node (lf 2214731789) (lf 136351656640566) (lf 2214731789) (lf 2214731789)) (node (lf 15369609413) (lf 7674755355251759988778) (lf 15369609413) (lf 15369609413)) (lf 1071986469458690218) (lf 1026915279751708683)) (node (node (lf 18143888187405) (lf 9150666041026793046100) (lf 18143888187405) (lf 18143888187405)) (lf 14027448523) (lf 2023635) (lf 8265096191712208519192)) (node (node (lf 7046733833) (lf 8559964864919107715080) (lf 7046733833) (lf 7046733833)) (lf 14564384981) (lf 3162383) (lf 9150611967044938924060)) (node (node (lf 3691307031) (lf 8560181039900245147660) (lf 3691307031) (lf 3691307031)) (lf 15772459235) (lf 3342687) (lf 8412553066105004310580))) (node (node (node (lf 46732801155093) (lf 8634085135074296856634) (lf 46732801155093) (lf 46732801155093)) (lf 15638143175) (lf 15906726093) (lf 1080976068271767563)) (node (node (lf 4228112407) (lf 8855491120846208843872) (lf 4228112407) (lf 4228112407)) (lf 132505178595533) (lf 8121147479) (lf 126454038577176)) (node (node (lf 90673421238059478307651620) (lf 6494001586253917896712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14967087259) (lf 3408169) (lf 9150395803058917769260)) (node (node (lf 434201) (lf 7453250299084138692628) (lf 434201) (lf 434201)) (lf 9003074085041038983332) (lf 3506539) (lf 8486457135990288580660))))) (node (node (node (node (node (lf 286739) (lf 8412679166894570913844) (lf 286739) (lf 286739)) (node (lf 34638576050203) (lf 8560027923010472411158) (lf 34638576050203) (lf 34638576050203)) (lf 61029808365639) (lf 3441009)) (node (node (lf 117108525703317) (lf 125356808634426) (lf 117108525703317) (lf 117108525703317)) (lf 14027366537) (lf 15906676941) (lf 1053958868151468043)) (node (node (lf 12819095703) (lf 136354475212896) (lf 12819095703) (lf 12819095703)) (lf 14027432081) (lf 16712130791) (lf 8264916049926136627228)) (node (node (lf 95119232770189) (lf 8560036922513145774088) (lf 95119232770189) (lf 95119232770189)) (lf 122060556288154) (lf 3457325) (lf 7822257251347178405932))) (node (node (node (lf 319495) (lf 128654940913716) (lf 319495) (lf 319495)) (node (lf 1432179319744348190) (lf 6272631660065350516762) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 62129454243941) (lf 3416479)) (node (node (lf 117659959230615) (lf 8634085144969901506636) (lf 117659959230615) (lf 117659959230615)) (lf 12175328513094792527882) (lf 62129856716849) (lf 1117021358502264843)) (node (node (lf 15369347237) (lf 765688910721662988) (lf 15369347237) (lf 15369347237)) (lf 9003002018649834406084) (lf 1007709) (lf 9150395794262824747036)) (node (node (lf 7449468967) (lf 6493920523659648335884) (lf 7449468967) (lf 7449468967)) (lf 14832804045) (lf 3178821) (lf 8855392013067104190508))) (node (node (node (lf 13758734477) (lf 117659958689846) (lf 13758734477) (lf 13758734477)) (node (lf 1613893) (lf 8781695104366632828964) (lf 1613893) (lf 1613893)) (lf 16712081641) (lf 918820090991050763)) (node (node (lf 118757524684948) (lf 8855446078252865290324) (lf 118757524684948) (lf 118757524684948)) (lf 8707854109071898132620) (lf 974931) (lf 8412526029114077249560)) (node (node (lf 401447) (lf 6124949611188743929864) (lf 401447) (lf 401447)) (lf 9076770979996205891734) (lf 17248952545) (lf 8412670146501176623132)) (node (node (lf 3557072917) (lf 855760899175350284) (lf 3557072917) (lf 3557072917)) (lf 1153045214564942040) (lf 3244369) (lf 136350985551916))) (node (node (node (lf 11879456909) (lf 8412670162993851039802) (lf 11879456909) (lf 11879456909)) (lf 14430101703) (lf 7315742821) (lf 1026919677798285323)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 14966972619) (lf 1108019663920054450) (lf 8412679151501408124952)) (node (node (lf 10920940892388130586632) (lf 747672307484590088) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 136903762043033) (lf 3162391) (lf 9150638988642703196188)) (node (node (lf 855784546461073558) (lf 6051207677487115059220) (lf 855784546461073558) (lf 855784546461073558)) (lf 57731139018789) (lf 3457381) (lf 102266661453876)))) (node (node (node (node (lf 1220745) (lf 8486511179185817124916) (lf 1220745) (lf 1220745)) (node (lf 105015911211163) (lf 7969741119849947774998) (lf 105015911211163) (lf 105015911211163)) (lf 131407277777063) (lf 3391859)) (node (node (lf 14295474325) (lf 131953878499386) (lf 14295474325) (lf 14295474325)) (lf 15638143185) (lf 62129856929895) (lf 1080981565829988363)) (node (node (lf 53328528777241) (lf 9150639028225121796196) (lf 53328528777241) (lf 53328528777241)) (lf 8855446076609906966672) (lf 16577781943) (lf 9150359765465805717532)) (node (node (lf 130303739076749) (lf 8560145008904202862600) (lf 130303739076749) (lf 130303739076749)) (lf 6510321741) (lf 3424565) (lf 102266124582956))) (node (node (node (lf 1253513) (lf 7822257256844736544822) (lf 1253513) (lf 1253513)) (node (lf 12819292319) (lf 765702099425329184) (lf 12819292319) (lf 12819292319)) (lf 66528037642341) (lf 3539325)) (node (node (lf 18143619768329) (lf 8855464088253328293964) (lf 18143619768329) (lf 18143619768329)) (lf 15772278987) (lf 132507192074449) (lf 16643981319)) (node (node (lf 3691372583) (lf 909811795379175450) (lf 3691372583) (lf 3691372583)) (lf 9003002018649834291348) (lf 893021) (lf 100066027552796)) (node (node (lf 11879686289) (lf 7453151215494289850380) (lf 11879686289) (lf 11879686289)) (lf 12913153249393488019486) (lf 3260743) (lf 8412724198492798189612))) (node (node (node (lf 81605370723245044590002182) (lf 123157516910646) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 14295867589) (lf 7969849215037097885734) (lf 14295867589) (lf 14295867589)) (lf 109412288176133265261609034) (lf 1080949679992307723)) (node (node (lf 10671595675) (lf 125358553464916) (lf 10671595675) (lf 10671595675)) (lf 5436465227) (lf 811091) (lf 100065759117336)) (node (node (lf 860199) (lf 666607513789169672) (lf 860199) (lf 860199)) (lf 53332287348821) (lf 3482023) (lf 117658213859356)) (node (node (lf 134152566751380) (lf 7453232280287582666764) (lf 134152566751380) (lf 134152566751380)) (lf 1859683) (lf 3391829) (lf 8855256909476329340980))) (node (node (node (lf 1543675923) (lf 9150539925943575281722) (lf 1543675923) (lf 1543675923)) (lf 14027382981) (lf 7584194637) (lf 1026922976333217803)) (node (node (lf 1302559) (lf 9150639020528540401750) (lf 1302559) (lf 1302559)) (lf 16040845519) (lf 958517) (lf 8855446045267516456984)) (node (node (lf 129205167038635) (lf 6493992579054663139336) (lf 129205167038635) (lf 129205167038635)) (lf 14564368537) (lf 3490077) (lf 7527082324569524437036)) (node (node (lf 1107989974220062870) (lf 738671705165398036) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 107598678058756990325784612) (lf 3408231) (lf 8633995059783214399540)))) (node (node (node (node (lf 1351821) (lf 8634103146174271488052) (lf 1351821) (lf 1351821)) (node (lf 4094124085) (lf 7305766419586253045782) (lf 4094124085) (lf 4094124085)) (lf 131407143297191) (lf 3408249)) (node (node (lf 84023517438318590189256710) (lf 8486457149184428113996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 972891882010476680) (lf 132507192058063) (lf 1117015860944044043)) (node (node (lf 2886000675) (lf 128658296356966) (lf 2886000675) (lf 2886000675)) (lf 1761491) (lf 9445854497302812360920) (lf 7527082315773431414812)) (node (node (lf 1062946280693858444) (lf 8560289124092278980616) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6241755165) (lf 3440955) (lf 8633995055385167888428))) (node (node (node (lf 352267) (lf 8265060179407863906358) (lf 352267) (lf 352267)) (node (lf 1556656) (lf 7674593222366639472676) (lf 1556656) (lf 1556656)) (lf 132506789404901) (lf 954846689523597323)) (node (node (lf 2214797333) (lf 9150666036628746534988) (lf 2214797333) (lf 2214797333)) (lf 44535388921869) (lf 9445818464107210014928) (lf 8412417942723020161048)) (node (node (lf 1491111) (lf 1044926380867649574) (lf 1491111) (lf 1491111)) (lf 48934106488855) (lf 2105581) (lf 8855274910680699322396)) (node (node (lf 3959857203) (lf 8559955859918876213260) (lf 3959857203) (lf 3959857203)) (lf 1008928926440472734) (lf 3244363) (lf 9150593961442522431532))) (node (node (node (lf 13825720464) (lf 126456051843126) (lf 13825720464) (lf 13825720464)) (node (lf 1745093) (lf 8560226090190170095654) (lf 1745093) (lf 1745093)) (lf 130307900137643) (lf 954857684640038923)) (node (node (lf 18143888236565) (lf 8855491114249139077204) (lf 18143888236565) (lf 18143888236565)) (lf 5302214727) (lf 2023669) (lf 8412634115505134338072)) (node (node (lf 7046832165) (lf 6051207670890045292552) (lf 7046832165) (lf 7046832165)) (lf 66526426882073) (lf 3326217) (lf 9150593952646429409308)) (node (node (lf 4228309043) (lf 7453250294686092181516) (lf 4228309043) (lf 4228309043)) (lf 6913024067) (lf 3539285) (lf 7822257255745224917044))) (node (node (node (lf 46732801122323) (lf 117660227125306) (lf 46732801122323) (lf 46732801122323)) (lf 14564335815) (lf 7315497005) (lf 954875276826345483)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 12396716465226540220432) (lf 2007221) (lf 9150611964845915668504)) (node (node (lf 15704998059) (lf 8560027915313891016712) (lf 15704998059) (lf 15704998059)) (lf 136904298930329) (lf 3277089) (lf 8412526040109193527340)) (node (node (lf 450585) (lf 7674584206371291693076) (lf 450585) (lf 450585)) (lf 9003074085041039229092) (lf 3391851) (lf 7896161325630509187124)))) (node (node (node (node (lf 1613989) (lf 8855473082258443518004) (lf 1613989) (lf 1613989)) (node (lf 4094074909) (lf 8781505945485701529622) (lf 4094074909) (lf 4094074909)) (lf 9076843046387410583718) (lf 3187075)) (node (node (lf 118208171548823) (lf 116561923440716) (lf 118208171548823) (lf 118208171548823)) (lf 1044953874766004360) (lf 131957436235982) (lf 1117018059967332363)) (node (node (lf 6778429477) (lf 9150666053121420951658) (lf 6778429477) (lf 6778429477)) (lf 102762974726248130400632900) (lf 1153058410180968664) (lf 8412526031313100505116)) (node (node (lf 3154468903) (lf 666609712812425228) (lf 3154468903) (lf 3154468903)) (lf 1810589) (lf 3162431) (lf 8265096202707324796972))) (node (node (node (lf 9887797112474236461066) (lf 8412670160794827784246) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 2097328) (lf 7453250307880231714852) (lf 2097328) (lf 2097328)) (lf 16712016103) (lf 1080947480969019403)) (node (node (lf 5972959257) (lf 117661971955796) (lf 5972959257) (lf 5972959257)) (lf 100344827939107644646129676) (lf 9445818463007429755056) (lf 94568200896536)) (node (node (lf 3288653861) (lf 5460866824533992112136) (lf 3288653861) (lf 3288653861)) (lf 119311441649815) (lf 140753864851676) (lf 8265060165114212745244)) (node (node (lf 12550856883) (lf 6125012663782550487052) (lf 12550856883) (lf 12550856883)) (lf 53332287299617) (lf 3490125) (lf 125355869110316))) (node (node (node (lf 5435957261) (lf 7822338323837052616762) (lf 5435957261) (lf 5435957261)) (node (lf 12027664488512300269574) (lf 8191264189316566958122) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1071986469458493610) (lf 1053936877918584843)) (node (node (lf 33537319477261) (lf 131955623329876) (lf 33537319477261) (lf 33537319477261)) (lf 14027448519) (lf 2023603) (lf 8412670144302153367576)) (node (node (lf 401417) (lf 693629111553441800) (lf 401417) (lf 401417)) (lf 136903762043093) (lf 3211535) (lf 125354795368476)) (node (node (lf 34638307581975) (lf 8781541968785162420236) (lf 34638307581975) (lf 34638307581975)) (lf 15772475619) (lf 3514795) (lf 8486340042399976734772))) (node (node (node (lf 46732801187861) (lf 8855446063959214129210) (lf 46732801187861) (lf 46732801187861)) (lf 14564253833) (lf 15906726061) (lf 1117004865827602443)) (node (node (lf 6375596055) (lf 9150639026026098540640) (lf 6375596055) (lf 6375596055)) (lf 15101206735) (lf 8121147447) (lf 131951596797976)) (node (node (lf 90673421238059478307651596) (lf 7010510420318724866056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14966939803) (lf 3195179) (lf 98967589650476)) (node (node (lf 991285) (lf 7674755343157132083220) (lf 991285) (lf 991285)) (lf 1892455) (lf 3539307) (lf 8855392017465150701620))))))
set_option maxRecDepth 524288 in
private def p16745 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137c599821b16722cb43b24b39842e208a59bc377166b0e941e34b338a0e2222598c545047608cc0838379018d2cbe1e5829101912cb604281ce965702340e74b2987420c9a593c50b08822c962a0851896470c5c1c24b21864e13841fa4b1f862a2a3a58ec315064d2c6e2a2853e96330f341e3823f157608ea58bc5410a7d2c56309854f09592c4e27183fa962317543144b0f8a12146a586c39b062a0ca2585c4670be52c2606881bd04292c1e2e785e307d6133c18f4b05862a0cb2581c44307e92c060de81ce88a711ac31185ed08a52ab612a832e8a8f151c5564aff8c2617d422a4afd8bda160257dc25b07f52be628880a103d52bde2a58af589ee14fa579c54b04752bc61ce82ad070529ee12a8a7a95df17441904aed88d61152575c5490a7d2ba62f6862281cb01fc0724ae78b160602572c36907852b8e0d8823e95c305bc22e4adf8c4606dc2ca820c95572aac28a4add837a084256dc1b704192b6601c803315b117ce01c80370be52b6617982bc8be70f4c22a44d5873a0e22114c40b0be613520cdc19b04512b5e1308a9995322ad256ac10101a50f2e1ba83c5879614e41e24ad3814602a419e80ca94d711ec5354ad183760732567c1b5159b152411d4acb820e015a557c2bb156a00fe557803e95930f741fa45758526031a088c1110aea154c55a4abf80b62ad22adc1a30ac108b61168056807b156c01e4abb82162b0a532c48314c929c60858a7095730d741898a8e95670efc17a4a938482097a24ac49500ad2a0e177849e94d70f7423049e1836e08224edc2bb007d18c64ed840513c1063e0c7853e8c5f0ce404d462d8a6e08fa315c40504820982313c2df04d9156e2ad8577022118962a08a688c3f16fc31441ef815e2a4a0f3c1e709be07ba30dc2d3156518462a48a828c1703cc55d460385a22afa300c4f114d5114e290845288ab148422a44518a421142227c521089d0fbe27583ee87e313ac1f842618052098201ec03300790a9601c82a484bf00a412f426580520992131c02904c504d601381348137009404d4097804a025a04cc025013102560128094854700e4151403f806600fa0e5c4ef03950c962768324864713b4191432189da0c82153c039054d08262918208841b148c106420b8a46082a18fc4ed063d0fce27583f287d713ac1f543ed89d60fb22b1c4f10ac517ee30d86108be3186c2f845e58c3617922efc6270c49160e31385828b67187c55c400b8c3e002a2d2c61f0b6516762d2859c8b2716942c9458b8b4a162a2eac5df0ba916fe2ef85be8adf177c2b745f58c1617ea2f9c60b0be516f630585bc8bcf182c2f3454d8c6215322f6c6310be9177631885ec8b47168c2ee45cb8b46172a2edc5db0c05176630085d88aef18042bb45358c5e14d2314c62d0a69189631285348c47188c29a46138c5614d2306c6290a69135630984d48a9b183426a400b8a9a002a07dc20701f606841124a9380e600945494a818a822a0228fc4f10a3d29b62788a6c94df13c453743f789e60fda0e8c4f703a1145e2788516865313d419443f589e60fd21fec4f307f90fe627983f887f713cc1fd432f89ea0cba195c4f506550c9e27a8326865b13d419641cf89ee073a0e9c4f703a5146627885188a3b13c428e4a7789ee29da558c4870a7d161e30585868ac70d8c284851684532ac4114455f84d60d1a0b6c55f02d9108e1758422809f158c0274ac786ea0f32562c06d05be015a561c06d05c2015a556c30907992a662d585508c432ab408945b58c4216d22aec04f1532025a016c04f0aba187c2a8802c860f0c1c02b4ac1891e1d9254fc2cf00462a7a55fc02304c12af613b80c89577008c057809686930ef41a44ab98aba013a55bc1ab04792ac6558804e8c1f189c30784d4956b008c0164ab3877a0be2558c5630b4318042d0456b809e15ac089461582120cf405245a98c2a16a21a4c04f05f20d242ae4aaf8aa61562556c5690ae92aae29a86170c4e189230cc61b0c31173e31385ce8aff0b8c02b455f809e157c2bf45798c2a15e2554c5750aa718542a94aa7815e0442552c025009e2a6404d45958c621652551c0550465298e26a853514c61832550c3ed152b135454a85e08ac3158402745ad8c2a16b254fc24504c12a7616e805695372a640274a97952e013a2b4c6150ad12a662b486150ac12a5e2b18a790129159e30f8566952703e404a45ab8c3e16aa2afc6210abd15ee0888573809e15ae54985708acb15ac300857a8103044404085730c42159254ac6310c1917de31385f69527187c2ae460980a208ca2a7c54f0c112a4603581b4951f13d412783a7064d1636313858c951b0214545c4f70376073a544c50b15092a1e2848363150b151428dc4f10a35184630884d48ba3186c2e84a8389e210ec2838518950313c422385168b1f186c2c74a7f8366015a53ec47d073a0ab41604a7b89e60fd429e8326839b13dc0e6451f8a86147a2cfc61f0b3d29e6300856a94ef06f40e64a7589d60fcc539c5350bca186c3144a7185de015a537c5450a3d29b6283851c94d70dcc28f4a6989e2147a1a4c61f0b850d161a484dd0689299e26c8a65875614fa531c6310c45298630b85e38c4e178a472c17d061714d42c3860b0c550bfe17f830b00ad22f645e88c706a2239245ec35506b222f228ac4e90a29) (q (ReplayFast.packedGroup 6 0x1966354847b006600dc332863b0d4118f601980370cde18ec32941c98cd614f429b81c9078d18ee0908180839305fc1b4863d039216ec23d837306ea17e22ddc37306ea1a7c100863a83930d342b184ef08c600e40198249057e16ec2de85e50ba20c9418f84cb16de0724309463d8ac614f429b8463007200cc01b868708fe11ec32b8685043a04840c085890b7e0af417883c88bf31a9c100863c88a7158c29e8463007200cc01b869308fe11ec32d8691043a04840c085890b7e0afc12382490d060c54193845306de1a5c100863882ff118c2b1817f0cca12242fc85f30d4117e62b1846302fe19942448039006617e42fe85e50b7e2b6415f82bd05e2118c32c869107a62d2a32cc53d0a6e1964124868d0cff0da41e646598cca1224350445386e61a44124836d0d0505fe29084ef007200dc10e8453007200cc01b830b02fe129c30985bd0579158e2b184870d01158e3508463006600dc2b186590caa120c23e86a50cc219ee2f98121043a17fe57385fe8cab19642318033006e19f432a84790242087433d818115fa17ca32cc485091619f22b1c4630cb2158c23f848b0cf617cc1e985f90bca2d2a32cc4ef08c600cc01b8121043a06042c58ba908c600dc0198121043a06042c085ed0be616142f2853707da1094213842f0d462944353847d0cfd158e277853708c6195423e865f0a4217cc1e985f90bea17942e885630cc610bc5d54563951e195c5d685630cb22ebc319837914d12ebe03e8b489697047c5a54bad884a047c1f64a8f862a2a3a5d5c613038a0fb25d4c4c90a690d761ae8326974f0d941a24ba58852047423a875e974700b40028b2e974311b41f54b9f87ba11ec1fb4b9d837a084a25ec0690095126e17484590935045e08b84bc9737087c110877c9733140427e891c972f143c1ed8418972b0efc17c4b93862a0e125c8c6cf0d9607d438042a384860ad41514b2388b22c8a1f3c3e704992e3e5c78703023e1c225c7c11b023a1c7a5c6c47307d52e2e1d580ec97130e9c1964b8781ba00f602e803c970b0ce404b4b8389c20cb24afc5af0b5a29e42b08001012d25361e9846707d910861ed83f6827f04fc4c3441d8842136c20e4943855a116a07cc48b00920b2a039c0f900e525064a0894f127e03644a649419282250c06d895e9283037406b89409703120c23c82b095af0e7457a49e5891214fa4aac509143d252e1208ad68acb02c44a540ad92aa02b44a740b9817602e405a89e4813704d42b2809a931b142c50f413f827e2632589c489024a2c4c0e64b7f89120ff25bec55515692dee0bb81bf04252de61cf80ec84970b3c15a82a3049616a42db4b77882204e2363c053094115ee07a857a897b067c09a44bb897614dc25e46b78d8e2ddc35b807d0e8d2dde03c807f0dbd1b1e363871f00f61fea5bac4fb0a29189e14d8627053d2a3e1b68a8e96e70e941e44b718a6e08f25b7c4cf063a0fc25b6c0eb002a03a2164c2ad05912d961ed8b64889f123c1ea844e96d701d40e94b698bca181a5b3c507143f151428c4a15943e076450a4b6588720fd25b1c4470a31294628385189437286c0ee8a5096c3151411d4b5f86c62c3a5aec3730a352d6e119823a96b3175418f4b5787560b1a5aac36f06512d4e27181cc96a3179c2c84b4f93de03644d04b4d87a60fb25a5c43107d92d2618883530641175e2c985d6968717d42cc4b4195d21142512c52304322d024f9c5230bbd271e29c823a938327045a189f301b6271a4e0c9c114492d1e2a7861295df2bbc3064b1196220c7a5a2c4e90a2a185c542c5e30bbe13241f649ed8a120d9c54249c193da03744e04b4381ae03644d44b4188d605ac311859504112cfe036830e967b1024131407380e61572591c2b1073a2c8a59dc1230112074a59cc3bb075d2cde0c2817096672ccc4c6814d14952cce0b0814702be261a598c46d0ebd0ade15b82b513552cbe54c825e957711f422e406f80de01cc4ce455d804a1572550c053093901060d7848b0082064a54dc1010151223e0798a9b013121de11581bf042121ce1d5804901d91e3e3c784350862206a3c7c829086620621bbc3770a162cc228fc51f047d0dde1bb875586f229ba26bc7e7043a1e3a1bbc7550a8a08ec285823302162cdc04384d706ee2ccc03a8509088e111443b888310e21f9c443811f111d1d5626b8755043e1cea3aac4d706ee1f9a26bc3770436085c26b80870e5114b61d08b188a3f2aec1e644d786ee085c10d872916660ddc2a2821700ea142c11d823302162cdc3e9821704321dfc0dc85450a12202c27c88030a3e0f5426b882708fe14a61cf853e8a3f14cc2968529062215342e6870710290dde28f822104361e3c2848b33011a137c0e685450a3e086c1bb88710232049411f80750a6206c4447887308521d543af488f8a6614c4383888f110e174c21885e70ebd283e0ed8a0e8ebf0f441f647558a6617a42ea88770e0f0c441a7832086ef142c28f821b0a8a08ec119810b020e0ddc441451f8a8a137c0e68119011a2cb459980750a16142427c823b047e08cc085810706ee1cec10c874f0a3e1d143968707062206e409281b10ea21d542158aa08a3f1d3410c85330a5a14a4188834f0e221cbc1908125037217343af83d10a990dde1bb8b2f0a3d2a86298852d0a520f445504b338a0e) (ReplayFast.packedGroup 6 0x163c26881ca947f08743e34a33843a1c3a108c17304211c2610f821d0e11289e2748aaa87e3163c2f281cb144e0fc2517c48107b610dc1fa4a2b88ce11ac3844a27848e01d419649fd93fa1d041c7875693fb0e5c1c888aa93b7276c3f583970e39276e1c783910e2d275e2238b2493932d642f441f583ea214a49dc4730492224a498c075039524be1248b06925b070c531492980f61b2a1e5c3090795249e28581e88e5b0e34396480f86b2203a471c25d07f90e061c084e6912713b4588469b8d36072a447ca7f047d0d0e286826b068520960b98876902f17941f68425143d1f8e1a8835911c51d1623584690edd1cfe0df822b04251cf622183f689a7134c39f873d071e1d1239fc391072e224a269c393071a0e5439f43c38bd217ac2c985d509a6072a16ec2dd0785134e26983228fc30f6c21b83f68fbb09641fa47358a82111c53442958a1a1062009c29500260a72398c52107a6119c392ca7307d907ee36581fb0fa51c8e10186ca8e0f13cc575464b84361f9a2dfc64b0b7d1ae60a0840a8d570c8c353c5d50bd11a7e1288b648d37134c1904697885e12aa345c21f0ed51a1e10f8764846308c40f5468580fe01f435c468389e22c5a300c5490c0119fe05480c88cf7085c56d467989e22c6a338c549047119be24788d48cc7145427e880a8cbf007c16546598ed201fc46e465789d213b4400465587b610e41fb4653842e087c398464d804a223a325c217043e1cd231ec72504361f8a31bc465122118ce30b85148c3701fc3b345fd89d617f2300c1b1047117fe1478277083917f629084670bf917e610b85f88bfb0f4c57f45f98a462b7a2f9c91f08da243a2e0c7dd04361c7a2dfc7e104361c8a2ddc521104d16e62dc881708ca20622dcc46d08ce20922c4c10915a5158e1748b228a77018c5be424b8486092a22bc2d31671114e2368b4a85930e74164444f85b62cf202fc05f13b510362378ad8864f017c55742bf80ca186a151c2cf054503e61d580f8857b152457142b388ca113a11ec427166107261c68706831f150c3004189842e18ca0c0c40d027105fe01980370c9a190c159864a81c7120424184a30caa19e2034c66b09de118c01c8033006e05fc034847908fe11ec330869d043a04840c0858b01c6062449485348313038c034847902fe11ec34e866b006600e4231803708fe198410e81210302162c2778017126214d2071c06908f205fc23d869d0cd600cc231803708fe198410e81210302162c277845701c6249c29a40e380d2115c23c817f08f61a743358563006600e4231803708fe198410e8121030216242df82bf04921a24225803501c60dfc00b8a2681c700e401984630ac600dc330821d030216242df82bd05e216042ca86330ce615bc11e84530c6e00d401980370c9e038c00b83bd148501a6335817f039214842778463064e063c0c48069006600dc335817f064e120409585c11391083e16e82b0831305fc193817280d319ac0bf820f0392148427784630b720624034818f8cc208742fe4069831e01a429e8537079207240c48463007200cc01b848102e6297c52e8a33077a196c33d8690856717cc09085fe831f06242b182b30a7a118c025853b0cc208742dd85990c66063c339453b8902005c01c803702e6170451f418f81a20e1a0c4c53d0a7614dc01c8037091212140c781890d3a047c51f45b98cd605fc1078563056616e402982b08b73158c159853d08c600d401b83270032012c00b85f905620b740b986370ca616e433086730b7606dc2cc820c8c6f14f4068838509ca08522dcc5630a7a14dc2318037090216e42e08a4314820f2451783bd0d22092434145c1823e046c32e45b9806a00e40198037057e28ac2dc85c101a216542c586330c790c9e24286ac8393158c29e8463007200cc01b86a50392120410e83268c6700d401b8ada8bf30054582423d8a7a14dc572420f82fe19ac2b1853d08c600e40198037041e08f435281c909020c9e34d8121030216242df82bf048e09243438315064e0dbc1b685f8847b19ac01c8033006e18cc11e89d7002e00dc01c8a3f0066275c00a81c713f908f633584ef02fe083c11e81728c6719ac2b182b30c3f0b9c15845fd8c2616ee01980370b0e046c0c0423d8a42118c24484850d3a2ba42f9420f843e08740e4820f0c9e1214321420f8ac614f423180390066083c33084810cba17cc2fe85bf057e091c1248657062a0cb404383270c660db41008662841f158c29e8463007200cc24484850d3a17cc2fe85bf057e091c1248689062a0cb404383270c7e0db410086aa83931a94242865e82ff19ac0e4817f0d51072633581c90c6e187c337852308fe05fc2b182b30a6e00e4019803706fe19c449d89290b76012c32c8067041e08f231bc47f043a199230fc66b09de118c30f85bb88c614dc29e866b0ac611ec0198039057e05fc56c8453057a0bc433f8ac7079a16ec1b9863704021a2a33fc0390066118c2b182bd05e205fc56c84530a7a14dc33f467181a219d2337c035007200dc4978457125919662e085bd0b1619ba2ddc2490b750726335817f0392114c0bf84630ac62b642e0858b0cb211fc354465988c6199410e86588cdf118c342866f08fe19c2342c4ef0a46085c309466f8cde194e10b821d0ca519be27784630c26148c338847b0c79))) (q (q (ReplayFast.packedGroup 6 0x6740148039059e01942d985c30526019416789b3172a2aca0cec199033a268c5f789b8972b0a3415b4aa7866628d614989b294370a4c4db4a1185d227fe22c84a092fb0a444d8496f81ee267a4b6c14f136d1c160308aa68d7b04fc37246b38d661af4382807d0e051af603c807b0ee11ace35e86b300fe1aea494c39f17690ae61d582c0856b0ad44ff82b913610ad615d82b5135d0266079833701311b4e1688b948d0b141c2498bd68abb1574162800904bd052e0a58a3b02ca25b20a5c15902b6261a0a2ca11143504fe34289290e5102e60a2815112f102de09f80b9146a02dc0a54157871a1b4a0a5c13f017228d44b740b9827e055c0ae814512f902de0a5896c815b02e405b80ac969f09445fc4a2186220d4419045ed88d605845254581949605ac2f685808a3b0de4285851c93d32d3c4f449c39386288406d89ee946b05440b1815d1469271606d89c497f725ec226898891c7121c4714bf9890e0fd2341c4850d0515962b283828e971d2c1c687568e8f0e441c6874694c30aa41d883828d9b29dc00d8b008d2f11b434b46c1877a03dc08946b58d821b3403f86b48f9b298411e434783f21f32133c267068d2fde406811d0ee92aa608f811b0f5d045655a8aa902291b4e1c786d282df05bc43b4bf5801a032a5e1c30d097d08360db816b0419102e281840a960f04744a64a4b84322f0a522cb070c65055624483f6827f055409f897682ab05540a481431489055651d815514952fce189851101420d1a58ec2ef093927c61ef8b1c893712c424d49eb87520cb24dfc0dd01ae26fa1d3c3a702c2056c0a78a34874f0e9c0a0815314950e9e522814714750cbe1d3832e9217268c4f580d913e12426484890a9233046c08e881a921310b421984351211242e48c89110856242a48cc429086224625f8c0f3015e04425f7c40f02712fb611182368acb041406940b7816e02e42b24beb81e6188404a4a4d83ba2932136c2e504d92fa60958be783762f9600d81ce97c712140c84be1855a135216ec3b105ba0e0a5efc0a1019110be217846d168b13ac5a284c509861c9230fc4e1070a187c1c44bdd88fa19e25edc4df03992ade1118ab697b30e9c1654bd787be106a5eac22f046d2f4e10d85de87cf0ad41f34a9385b22a4a317c2d1066e2a4a16bc2d7048a097a07fc0ff0c5d2f4622c849c97270e6c5c94b4d87522d32526c1db149904460308110979f09542d34a1183b607645084ba986de2ea225cc4850a9206c425c4bcd86f22a225c1c48917060fea570c47f15c12ea612a895e96e709545b24b2f882e04e258ec47917512c462338b1095f7152c5b94a97890e2bea164c47d059110361c7840c92bf0e6c58e460b804a2a5a296c54b0a59066e07a819a858b00944af42c3858a14f4161453b815e14ec53c860b00122cba039c03500e52f2e135836505392a162758a84979306bc02b491f86d60f1a45acbc9123e11bc45a4bc988ca11a445b419582ee06525e3c4e309b607aa20ac41509cd2f16287841e96c72e645b14bc382d605f2445c5230a42222a5d4c49308b922ae45588c9071e2272455c38d072622aa39ec4810e7922b65d488cb072622b2170c2e1076d2bb63f38823104e1dfc1ea816b15d92f0608080a4977f0f743ee4bbd8202028a391c1ff0e452eee0ff88149773086410b877e93c3085c4f0465783da07a408380a489df13bc32b46c58d8a0e225d9cbb30f8d2ede19c8072976b033c1c245ed8bda11425d9c92102d622425a9cb5307ed2ec608480c8975b0cec2734bab894212ea073c0e701952ea61c6838f113d2e8e0248b56972302840f345f989de17e2361c6c30a292e2e0148ba296672ccc0b28161029e25f2410c821085620a25b7c39f07052d8e27d88ec8f8308743e04b5d89be146a563c1210f8d151e1ba85468a87150c5ae4a95952a08f2181c303158d2d661d4832896ab034439f41f583ea207245dc35511752d360438b54969707e43e9488f8a92223a59ec1f90f952ce61c688028b9b173419048e786a2239a598c1ff0efd1f0e23a84670f852cb628a8a6116992c8e0908b2295cb013c2ec83ac808b01145c5490595ca2412592c11d1647047c3bf4b1787562c5a1b3c3670a392a06284836315012c6e2a0850b16c52c5e241868296230f4c2284b0387aa140c247840b8266102a183c2fb060d1cc62758730861f015418741bd837a2cb257fc1ad09552ba624788b095cf09641fc48a9872622a2572c48f11f52b8e1c7838d0fd12b7e068839f16d92b6e29089208f9309642d3477b83f21f222d3c48116050936286877a8017002c2d3824c95b30f6c1fc429584d60a523f0c4810fc11fbe24083fc8ef709ac20f47458e8a1fbc3bd4ad3898e224a557c1ad02f92aae27d8822951f0aa416046c585ce0eda361c4ff09f6215a1adc4ff09fa1f321abc35b0d8a0d5c402435b86b60d5436147cf83f21f3a3f7c4770fdd0d7618983a906b929ce189835c840308045c8475b8eb611a423584650f3122ce459846b08ca1f123cdca7308d211ac3cd4a738f8611dc45a4a6d8752021c1b7832e94bf14dc11d4a2f84aa28ba34fc4870d3d08460df821094bb10fc5b34a51887e29b2521c00d053122ce48f84710f851f060908a748eb71d6c45984770f811e5e115823a8eb711bc23887968e1b1d6c23a870c9483) (ReplayFast.packedGroup 6 0x19455a40ff85aa06a42b040bf877a03dc4d682d101fe100405f40ff877a03dc4d6824105a209842d685c7057e129405fc9b705260ebc4d9406f80060b9c03580bf1372267c4d689ab127e03fc1ff840900dd03fe16880650176252a05fc2e7135a26ac178800300d60a6414b899f0962000c173806b127e0b440328a8307fe252c05580af0c2a266a05ec2ed000601aa04dc0bd156900a616d8029034600dc04cc065133e03dc2b98062812f06d416882e7009e26bc54f85b10bb601cc4d281a3089a1242039c1850b6d013e1ff804f00df04e44d1404f87fe102454189b8800f0b1412f400381fe26c403280bf1346000c16989b50212042c082899b135226744cf81df000e24fc05781ef009b29e45be400780e626b404d80bf134603fc4d8800305a626d408589a90212266c0ef899f020a01bc03283bf01662faa001c0ff136203bc4cf80031352041c081810b133601bc4da80b1000e26cc19a80970ada168c22b40078b5e24fc03985a4800703fc4d88065013216bc49f8003133e01cc4d680bf1346009c07781a5009e15dc003899b021226d41de811304fe2a4c4d94007817e268c01380ff1362019400180ef034a15842bc8073135a077c09a800704fe182c05989b2800703fc4d8806500e626b405f89a3006a01344ce8101020604144cd89a9136a000c19a809a80cb01944cf409987fe01cc4d680ff136202fc4d18055026224fc4cf828104ea09fc4db89ab1366100c1df89b9013201cc4d680bf1346009c077819904da0cc4121804f0bb20ed41d689b4848702fc4d181a5033e26a44d281030216158a0ccc0ff136202fc4d1802701de26bc15a824305ea171c2e285c30b5216d42d983e7054a067c0cc89a1089626944d38151830a05ca098c151017e04c44d1415182a22a8405f89a3004e03bc55a85510266159c2d980350002267404a81011335054603989ad017e268c13e8151136d026601b8039134a27fc4d7407381fe26c404c893f017e268c01380731336267c03282d10202267401a80ef020e26a40d285610aa629c455a409981fe26c41688073133604044ce803501de02fc4d18027133e019408389a9034a15842d68109136a01541a484a304ca26cc1998263089e0ffc24f89b880e703fc4d882d1017e268c01380ef013226cc4cf806500e60ce44da810b020a26a44ce806f034a077c01a85610c1616b4057893f04cb0a4c14589b70c5626aa039c0ff1362267c03282d104ca26a4081899d05f202c403942f98c4203fc4d8899f04ca26a408589b5077a0b44032853b127e02644d980bf134601540d3819f137226941458263135616b42e382f505f20ad42518bd08c4309944d48103133a00d408589b501fe26c44cf82d100ca02fc4d180b102622eda132c0ff1362267c16880650a7624fc04c89b3017e268c0d28003080a286a04cc99f01fe26c40778065077e02cc310809881ff02fc4d1864d12d9026605980bf1346026407f82648c9b16bc148893e84f309e44d645af817e0a9a208c061133d09960ef89a881ff03bc08381030216266c0378b85136902fe09b80bf0c9a03fc4cd80111342056c11389b6817f267c538893f0022268405f815b143626ca07fc13701fe24fc05a864c81ff04e41ff899f0b42103c20889b9135a03fc0598a3481ff0a344d581d5133e25f416d824100ca099413089a90b5e040c0858a7900de03fc4da4aa585b626e2326c64d133d2a4e05f899e875f0ccc54983af0bb216ba550c9b3017a267a538c0bb133d193649f8a710b6d099607781a905b6099419c89b5020a267403780350c150996162864d000a099454cc3ff027129c636089b7127e01845bb8139135a0ffc20789b905b61b4e4a5801f13551b060b2893e8c5f06140da45c9820e02a22d0c9b70022056c4d0422792fa0a344d5899f03c626a42bd81d502720ffc208840f135a26e41688241035209842d785a1044d16de0ac89a080c7018c05d86c08b4b09fc4d6409b84fe26ca001c0fd004a077c0018561154a15e4003813480070004001809a8af703cc07a899b03c626a21a4c2d30691129e140824513590f061ff8405093e12c44db406b80d6015a1c0c035009a26741128111056f081406a80d28547016455a41e58056032c055806d136201640f28271135a2a6454f41e580da26c402c89ab156a15442d282a28343078c4d481e103ca09dc04e80ab03aa2494174805700b2267c07d89a508b20adc5bd8413070103ee07a80370342013c2bd85a101aa03ec112899d040a034a15bc4590d8d09de01780cb005e24fc050827713620b4416782d5135a26bc4dc826d082e0a9e0a689a284ef0b34050809d04ee26b416c89b507820eda122c065048a00a41678039056e269c0ce8b950b6e171c2b080f501ee03cc4d489b513360a9c36989b301861852153c2cf0946129c4dc8a711542112c15342b780ca0914167806b051a0adc55389b50c5e172407a80f301e226a44cd899d018626cc5388ab31372171c2d682d704c20cc42048a9b03c6268a2e4c62f01560a3415b8a3500ca0b3c1df8ab30b9215dc089462f954e26d414682b713560194167829313662acc2e385ad05ae18bc198899b02120292553c28d056e019416783bd05ea171c2d68aa705ad2e562d682d706622e5407a80f301e226a44cd899d1536078c0a389a2972b)) (q (ReplayFast.packedGroup 6 0x12042218bc284c70c545a642618116095c195425b87b62c7420c4245888a2552121c4ed15dd09062a583a50463147c5794227872624ba04dc4ed013508961e8840a841b13cc4f242098742247a0f7c471155d07b61f68b51034907a648e8923091e24820f2c3b512510786110803b072e0c2c0c141df893e116a0d4c50906cd069e2158b02834b06dc10b81ca834304e40f6419f96ba07320cec22b037e2be20cdc47b04c906661aa8b2c830b05ac33d4181869e00a20b1c3a901d9045e53f86708227045c089415d85a214ea0a4c52317a5050e30684c907d504d62288b43041104c623f8678825b0d942af4117829e052a089c14b029a05044bb4109876624a2080c47d128503fe1ac8a26817302e452d8a470286266205cc0b91312057451e40fd930a0ef44c140fb92d60ef44cb40f3813a06fc11840db8a9212140d884be817f09245c640bd87b610e457340b397ce2b42057c4c709860e54577409b872a01ec57740998132280c05a8968813302ec058895a812f07fc364409589e2142c4c68a89124e07ac0c08bad178101ce0db8467043e0484106816b0c76036c0e5406f89a20f3c12d8a97171204644984065849e0cba026c255065613842d3402d89120fea014c31104920e4c18f402582160eda010c74b072a0e44464400989162e8a003c4e309b607a2002c471091e0f542c040038932127c17484608003001449f82a70002001449f8003135206a41454003800a002449f4001800e269c002893f0292268c0018000800f00040038005127e01b44d882a7004226b416a8b2f1371008600282d105b226c412189b48007001449f81390006269c0b189b716ee103c55289ac8007001c001806d004a26c44dc82d1082e26b2000c005127e000403789a30013057c0ac89a71342007c0cc89aa800300844cd800700b2001449f8023135203f44cf80af0002268c0ef802c800304dc4d480291346002400081d50042266c07e800700b2001449f899f015e0132004c1d50042266c07e800700b2001449f80230b6615842b88569001200844cd80fd000e0164002893f0046000c4d8806d133e269c0f7819b133a0adc3824009800a24fc010899b03aa00244cf402d805a001c010899b00b2001449f8001009b013404a4029804204b40f34021800a24fc4cf80bb0052019404b81d500e6167c0038021133e01b400289250272078c0f0857b135202641028225035226e420b8131081e0cec14e4099800a24fc0038021133e025c0f189a901f604244d24097812e04dc4d140978006028c0328005012e01cc2d580070042267c03689b100ca0cc402c8005127e0b4422782d704c626e44d783ff080a26dc24d89a5033e2e2c07b8274812f032c19f89ac80e701bc4d18137000e008403689b1133e019403989b3067a26d41de806f134615c402c8005127e02ec0894073800e001449f8551133e016404d40218042269a032c005127e01940af89a680cb000c0548005127e01944d481e3054d01960038065135a000c05480a504ee02ac02980731346025c20483c11371025e0038059000a24fc0a186d3134101ce003899f01ea001449f806d1362000c05480a50156075402c802302720ffc0f289af054606842a885531372167c1c080fe80cb001449f806504fa04d2032c003014a00140654007800e00860028240800f269c00389b7004201bc5bb89a2809f15e408b40218042000c02b4021935a0084014c06f1345008603281b1000e008416689b70272103c4dc80291362267c002893f00c202ec4a5804e80530194002893f012e26d401480731349019600389b7036a001449f806f134601942db406f800a0692032c139026e10dc5f4404f850a26aa010ca991346001c4db8003004212c425a89b91362069c20489ad00ae0bac17289b5135e00e40374021836a2a644d18007136e000c03289b1009e26b401089a5006e067c03789b505d6015a037c27d1366001449f896f0201008600389b704e600140c28020809f001c54c89a300ca26c4002893f05a2013c03789a5030a050c4d0406f936a001449f8023006e067c04c4065936e09844dc840904f1001e36080058b420a5c03789a7033a089c4cd82911362267c0328a3505a203cc0598337000e00142ae40078166001a037c0bd00de26e205ec2911362267c00180bd054a26b412289ae80df0a344d582911362267c14089ad017e09144da806f135d089e4be822704fe269c14682bf056a26d41a0806e857f267c25389ae856b09fc4d38003054a26e4140828d135602fc4cf42a585d201aa113c0030152089c4d181410022268214bc281135909fe00881531341001e0798337000d03ee05d806103aa008c001827f134e03ec012828b937205945f789b684ff06ac5f642758b1226d2089c57b022509961ee83fa84c326dc130840f13460a440d2426185c626dc257849e833304dc0f1899b016a09844d6813907fe000c0cc89b9004a10444a5426196ee26dc2d086c084bf01b42bf424380062b0c4d3824182be24fa0d2c14d127d0666207813582ca26da098c413082904260d781708203008c1dd82d300ca2b94198802307760194001856115ca154c19a8ab5133602ac052402585aa0b6c4d88ac51359002607e802500ca02bc08085510aa616ac2b380950002002407f89b9165e26b454c86028203) (ReplayFast.packedGroup 6 0x15e60948b528ae7040c06944d79772135a2b8c4810e0d15b657187f907261faa2b1c563106e0e4c41e456590960e344204563871e0e3441a4561909e0d6442243458216041c1a2455f8abe1d341c987428abf0e541cb889e86f70dec41e83910e5514e622f8416892f07e410186ce88432f940e6441b94561c3220bc1f9003210cc42943f98442086c3b642c58e8e0b14460426f8326064204bc09704dd0fd62438ad6879b0e5419943c989960c7a1e3c395071a1d620e5c21f03950dee1ca872c86770cec41340ed802e006c076432f865e1c641c887f88343138c0d042838dde0e34371426f8ef2086411087df15be1c820f1c417114a0e4c4614097843a085c10f878b15be1c2a00fc01f118e0e3c44d401f871a22a200cc019003e04a4568401f892e10d421682df092e025c0f1801f06ea09ba00fc019084a007c210426f8a7a14dc58c401f8032007c5b2425b95b2096c14184210a7a14dc56c8b9f079a14e41e4425b884214f429b8ad9173e0f341e3826f04b50b0e02881b483c7078c24b8435085a246a14cc30705860a6216fc1ff103d025e21a8203012d078e00c842507b6078c12a83f905be04a43918255084a0fd41b7829e83c7006412c801905be157c1ed8513084a0fe40f1837b00220a7a0f1c01903c60fd621283db00220fe20f1c019084a0f6c15184970836006421283db07ea14dc2b081e304751586212801907b60fe400d80c48abf0f6c212826b04b2157c1fc453984e2096a16fc42500320b7c24b869f0a7214dc29d42df85be0b8c5cb453b967e08fa29cc3db084a1f7224bc0b3092d14b61cd8a728a3f04e4003426786ca099a28bc22f0a59125e24b850d885a12ce0ff8822892f006422fc48104b22d9220cc8cb06aa22fa161c26d0585064e00b81928537004414d4417871a0e3c44b4333843e01fc121432986de022c5864301873214fa0f3cbc103cd0b9e5c982e70acd082e1c988c0803300640f2c433085a2432067c39f019e2db208bc31703c9036e0b8845e8033006419080db09662f5408b40db864200642b1832100320c04212850f0aba027429c40198642152418084250ada08bc4478497096e14f42a3856d06421094180822f111e125c2a484b7090614f4231822b0652088c2b280db0a1e09a4096841917d20f3c568861f019a082c2b080191485082e20b84d30a3e145c44584e90a76143418886230c1a17ec57785950666070c105882702d61dfa20bc433082d15b6566832086530c842a483290ad308bc11d4329884a0c842a483010a1e223c24b84b70a7a10941b78269065210622b3c31507360b92180c0b30e45045e2b18301022d159623c8493096d158e117855c89cf13d418a84e68a732f1c29c84188ac3020c076455f80220a622aec301061a015a2a8c1ff103914ee21988ce8a3f147c21988bb118114e613d8abc8a5b02740f3451f88661f8a28bc4fd0a1b10cc474432989c2022c19443b195960322197c395065d04b6050831702590bfe17f83cc83d706fc11581eb0e7d0c86219832082c7021c0b141e188ee078204dc31101350e0e1cc8b18856f0dd4120420f87620e0c15b8afb055e083a280c38f071a225220dc50f08362f14134849c864310d448941cb862201fc0e58320858b1d1c1ca875081d701241d580ea84830904162434b820e0d2a268c067009512d62fb85ee83d72f040f544b187a2140454a44af891619e213cc393049209e426284c713922e32253c2270c6512961d58bdc87ff25341ff85ea893701d42e64029817e1a9c014449194ee08ca1d1c31104850496092848916a50cb623e83a315ed074619681d088ff05640a68a3888c3152c11f445786e62a220a3c15f028d113e08c8b6a88970e6c582432d89ca0cb20cbc0490916065a13cc47304f1051e0a389828877076c0ec8a12875b0eb452943d7949a285c0ec8a0c80170f5c005443787a2109c1f544178e121ddc110871e882b29240a6898a88272cac27282608823111412a836d0a2e14dc29c8b20881f136c26e836d14f501361b7804c88172aa45fb40d793d2270c06e80d713790ffe2c582d687db14dc548823e87cf13ac27688cc833313f40cc43d9831a08fa1e0c813034a22021dfc21b042e1c9a1ddc52311210ece45e890311e20d3c46e43af88722e5a1d6c1dd14390e26405835110050e060288107159d0d9e01b803313a90b06163801905810d863e187bd08d6243a032c36f00c90d261b78b1e868313ac2368148867b0bcc256433586ca0cd2153c26b054d0cee23284690fe10cde09f86bd0e9a01e440143358142031c0078bde86671f9c39d807f10e10cc63a6839111950cbe1c6871c865711b43f8430b913a01fc3a043038dae11b436c42f9864a175c0d241cb8bae072a175c63d042e087c39b42e9843e086c3ec42dd8ca60b7438e42e58aca0e2216ec65304361f6a16dc50510b9089e2398226825b143409642d788d6292a168c39905b903961ca80e484c30dbc13042098a960822162c54b16690afe21d8684856f0e6453042b583622f8a153c36117e50a962898b62854711ec564429d86d614b214bc1c11645039610f80e485170e8c181419f8a8a067a13fc291051a03e213cc38f04920d6452242778752021c13ac36f155906061e88181084e1a9c05f427386f21892005c3d107b2002a132c5490366)))) (q (q (q (ReplayFast.packedGroup 6 0x20418a83b716de0a840ff85f715d900b6003801304aa00b431241558752152c1b482fe811f004c0038255005a297c1fd403183fe0d5a016c4e1011e27aa009c6d7000e004c0168031046a0832018c2ed005a08ac009870502ed00b6176801309120964314401380260bb400382b70e0a09740f2815506ca14440508bdf034200c401681b50c59055615282b515be222c3ad88ad0e16289a009c00709e612042a48528800f02f412e872317521b5c176800702aa097419a82a50356004c382822b03ca064415a84d31116145430e854f067605cc513419184b21b120aac6d705da004c0aa83350569055612e872305da001c0aa822b00261c1412e81e5042205de244817703210846269822b11161d6c1fc8a27066a0a920aac4810a92110c36284bf02720a1c05b400784ba1c8c5d4800714be1952003c6d705da004c00382d10569001e12e80070e4500b61fd828d07ed001e176870502aa001c1ed87e107961954016827116e20ebc040849c82ab0bb400984d30e0a09740f2800707b60f2c21c865502aa091c49e846304220fe418f400780260bb412d84d30e0a09740f284e9046e06ac003888b05a20a9428a86170c3a153c19d85df02e716fc16e82eb067a2ba4255400790ee04e4003856702e50b4609c8b9080271c14176854b15e608ac168825d0e460bb4009825d066a07fc1c44013802609541b4895e805b00b414481548027004c244865508c206c40d5870505da09740f28af304560ccc15284c7866a1c8a199c55f11160cec28a8a270c3a16fc175854f0956123c560821b1111004e12e801306ea1c8a12dc51f0e79004e38282ed04ba0794579822b07f2222c009875b0abe289c26384f909f6096c46a882306661d92043c08717ea058a19dc1ff06751c2e56f84d68c53147c1fd431f89d218a451385d5098e0c7c0ff88028e1307fc4ed459f845605da1fcc59f07f11c1e0ff856c8e0b09640cd425b8872096a381c3a9011e2e0a184c25507950bb60fc825d03fe1f4a009c7e1090215241848443096e128418482ed00251bbe174871a8dc71c640a487d687370e6c57546d784ba1c8a100c22313c107ee289820103f50f261e485de84bb16dc12e43cb88722b6212ecad114ee0972180c54b0601097612e80918dae02440fc86d90866125c41d8845079609e442743cb95e61b8c2d683ca8dc7152c2ed46d983f2214a36bc1cd09c609641fd85370a02176a187c051061d1b4e3da838d0f4d1b264b98975077a2592165c30705951b1622187ee8d8310c43b446bd910221bc1a788748d570e3c1c687908d4f233421888dc8d0b02140e9801716f118de4468431110912d608e863a85670acc25a81a6893704642a6849b03a5074656a8a2881230e6c04881d08be723bc47f834f11b1132e2f984670c6d084e10d85fc83cf079c10942c1860a0b0205fc5230996218c05f8870878f0bbc0ef4331878e0cc233fc28f051229f233dc38d10f119c643f838d10d9124e1c98864852b124c1ef82948cdf120c182824f17b102fe12486ab017d194e1c9893a8213042402b41d184ae0742315c62b0f8a11b43de464d976219fa2d9c64d071a24142d945fb91b217ec437464d91be19bc46d463d89d613b436f4303860611bc23986f48c7713ac392434b89be1394085834a870b1b141c246338a46221a23bc47708e211bc236879488ef18cc3dd8477115d18ce23984750f3118ae23884751221189631683fa8c3f187c0ac814d146d18864a0814d0af5187e4b981411305020602981b480e301c404042d988f212fa169c2d905a62642248cad1092105ee5028a0902f626ea22ec997029a2962001c00308b9182e2a2823e8ad72f6c50f442189be10820aec33902b9017602e856a8c07180c0ee81d91431180e5078a4e889b121411d4415882a180c0a7860a882b05940a6841514b6113452a4615829a296a305cbfb1301180e4c9898b089a26622fdc16b0f5117ae1ca85230436090a2edc23f04760b0c119420d873e0832057c0af144d176627e8355144d175e42283950e5d17363c0838d0f0510de21b8393071a229a0a1c6170c32178c0a1425d890e0734271825d07f5171e1c987928b8b0e3c42f45818b021fdc1aa87f88b871f5c1c687da8b6f0964589456784b200b2260c44311c510de44c838f118909e61ac827885b713f416d415d80c2057220cc4430831106e2368436881f111420743e789d20f9a173c5211681050e2758142815f130405740ff871a03fa0bfc41b02fd0ac62b382b100aa034c17345b5909a0e3442145b392020e3446d45b1919e0e3447b442d907e0e3442444178f5e0e343d040e9810e0ea407441e5886a07940fc8417085916be09481d28b5b042c11942d186d22c7c18a82d10562159a242c67f020e032220bc417090a04a405e45ab8a960a2a1fcc3f90e06086438a45a9873a122c02382ca8b4f169c1c683950ea5169e46183910e910e5e1cb871907261c5a1cbc395072e1fa2242c435090916960d58b708b4701fc51045a18b3e1dfc11087288b3f087c10e87108b030d641a88804885b0064216448583ca00640ff87ce885b10b442a441984aa1fba15ac41906b2239a0c9c48503260ad22bfc089160115ee48589bf138a288a29cc07d0d9d140627187c88417140410588a28a1b203c3fe41e58a7207942868481084a) (ReplayFast.packedGroup 6 0x1364084404383fe050a004c009008a0a840218162801300240968009057a0ca402380f30121011e1948009057a011c0e24009866a027415e801907c205cc07f813b054a145430b85e3017e052416f83d102ee122c1d580490272145c5e483070596002412382ab054e0faa0bbc1ff02ed052605f81ab00320a9404e81730a2a18742a7846d095a0bc40e280090272145c1548bc8817f02740b982bd00320f8411b819704561c1c11380bf041104ee04e82bd027606ac0a4819983fe20aa0a4c019054a05cc28a861d0a9e0af434b84b3091e06640b78148827703fc15e851307c2068207fc08300320a9404e81730a2a185c2f182bd023203fc16f875f054a237c0e1882a81ff006407f813a813b07ec1b7809d005e095c313413b8b4e10bc3438822813b04ec5688295013904ee09d8722830f099c02b413b813a03a62a582b4813b0af40748ad1013903a6091809d8e460f842898449025a04ec56883e10a2604ec0748349091611240798049032e03e413f80c9013a0c1c13d8bc881e7143c0c380f3060e094c2d4418780320526163817303fe0522074c13b01222a340e2836f01d104ee091829b07c2144c2248349008e006c4394047891604642878019008e21dc0798187060e0e7432f4047858e05cc1f08047054e04ea163c1ff065d0a9e0ff85b885432a340e240838086020c5bc429b8652048c0e2c01903fe0822074c16314da0a3407380e8833307fc413413b968a0b742df819905d21d3a02ac055094102fe15285150c2e178c05f81c50ebe04ea0e1c5cf08da14bc292853105360f440e183e9038e0c920e1c5cf0b1a178c27583ef0d36070c18e860e853723ac3b085a311a1007600e8872852f0f1c22d40af815e125a14ac54b09ee0f6418040af850e1a1405742118c1a290431d415582aa082410e821084f70eac15482c681f30a2414780f884f3015c1838a8e808b020c022417383fe160209dc279116102be21980ae81ff1f345ba40af82e6125c2d580af03f209ea057c287015e15fc24b40af83f20a1c24b841302e616ac397883306f6211410d852301fe0af442d846d085e113c05740ff850e125c209884502e616ac4278785027611d407f427b909e15841aa8ab9108d083e4e8840913b9080e27584750242239209dc4c5098613fc3c2884f0e5e04ec23a83910969011e0238253059105ce1078433050e05cc10181f904f6213a13cc8fb04f22352107c1f91075080e2a582b5092d05ce209849682771cbc1108784821709241914091800e042c56880910aa1042e04880070db102460488ad1021607fc3fa410b82e6024400c8ad1027614c408581ff0406168414a820f045606fc0b7882710561b2c57c880b09fa0d540cc851502a618742a7833c841f024409d8ad103fe192c0488ad103fe1ca20b9c09115a204ec15e85a08277024456881ff0fea042c0488ad10e1204ec0ff8173041e006414b85d90e460a6c153880a853700642ec8279066a1fda14bc10b01220a565688bba841f143c2918521104e0f7c00c82090fce06fc273413b81222b44003822703fe0af409d4091800e0a1c04882bd06420a1c10781f9092e20ec209827b84f22112107c10b03f2213a0b9c10b000e05cc1078ad1057a089c3848bbb03fe09ec29185bb02de1f9a13dc0190bb208240fd880a84630f442f285f10d721d7a113c1ff03e9083e14381d30112125a0b9c10b02e60a54568870903fe2b4400384770a2611244848815041e2c9449a420f839a0d541ac84e90c1a1794118880303f7095c29641cd964a2d120b9c1cd02160a5456881ff0e12205400c81fb044e0d5400c8227027613a430685e5041e05cc118c773174a2022107c50d174a083a113c13b1556089c51381fb846208220e6c1cd012207ea118c4f50b7611e41cd4211968a04840aa4209902a200c13c87f483eb0844150410b83ea152c085820906d60e8411841498cc620ac39487e70682185a085c27b03ea042c568800703fe0522113c2971689052640e8143866a152c3cb80190422050c37784fd07120e5c27485150c2e1b8c113814882870cd42a5879700320e240a1427b83ea0e642a3414389d2198c0a1882a817f289c5a284c9038e02fa0fac10b039b2b44391413b88ea11cc3b7410b800e0a6c19084970216104c143410b892e04ec00382d103ea073453b8af306ea137c2718233090a04dc08583c504f60a4420f41f583ea07fc59e877b06b6129c1a8834685a304ec14381cd14ee2bcc135834b046507960f285c0827704ec14342b586ea0e0a09dc51303a604ec14d80070892003c08941438c2e0e5c23681430dc609240a442a1903211bc3f6429b857a0a56143809194ee0242143c1ff169500c604f8030844b10a41124277887a0a52138c40f0821098621c829a81370d4c04d425b89d612c20ccc4670331064e0d8819283970e540e5417782ee1fc20a4c71702921f52108c4730655083e3ba876f04f21dc2084c3a5041e0422106c22b0c01079610f82170e65068609c8449074d05de40882790ffd05ce189826082ab1ee43ce82790f55023e0d6833c80630ed45d3402d89a212f402584bb05b21b1a009c4e90026185c28a84c315a5004e2e783c8800f02f4003801304aa1c0c0098255000e0d7413b84190e0a0bb412e81e5011e08ac11782a502aa00c428a802d0c2e)) (q (ReplayFast.packedGroup 6 0x162c0be87c480e7043c19a8072813b04b44844073801202540bb804f021e027403982bd01ce0f8426586c1077613ac1c885350c1a164c2e883290d4e047c07f4073813a002404a81770776013c08780db07c20d8456384eb004214d4306858b0b2616742e880730e1e1ce42f6876680e703fc43787a900e6236207fc07f0d36069435e40db86920ac204ec04f021e0254004809d057a036c073c4311205036e04a804f07c20024087809d057a18dc0db86c102ee0eec275839106521a9c03f80db0a6a164c0ad81a481b711b41f288f10766072a04ec177013a10c4214890302ba23e204ec09d02ba023a04ecac7077613ac1f086370c561b041c885350b26069403f83290d4d023e214891c809f0254004882d009e1524087809500120f84047823f0ad20af43cb81b314fe04ac563816304c6036c04e88ab0906299c17e82a90a52135415c8b5712660a2414680e681b711e424a82af01b5023e027810f012a002415e808e813b1cc4490408f920e079c5638549011e008404e819d10ee08ac0ef8169047206ac10187c6813b00840f38ac7077604ec04e84750f8d027639880ff0c760f4404e82770ece01fc46c413b958e04ec23a870f0f1a1eb43d481b7039904ee01081e7158e03fc31d81c307a2057404ec8d300fe1d8a047c5490f2e0eec0f38ac707c204ac0bd87c708ea027431d843d07a22472027c009012a20b40478b55012a00240a4810f009e023c1318095001204ec455804910e6047c03a81a1071a22041e081ed0b220f4c2f3817511fd068643781a103da16441e985e711b205d61f98247059104ee087804f011e098c00480950276085c448413b8012025402f811f14ea03fc03a88730275023e04a80090292023c0048095009e02ac0878175033a05bc08f868b0387008431d8731099e1d9c2f983cd11b106ee03f83a282eb0254004808f009e02ac3b58095001200840bb811f01fe01fc470408f8012025402780ab021e05240bd808e829311b449140ab877605bc56d408f812a002408f868b01fe06ec53a404f82ea05240878095011e070c004809500be2b1c1f0862b015607540e38197009d060e46c838d11fd017e5aa83ba809f2a1406a84eb0c2618ec53a858707a2248c302857d035a07bc256818300be0c9c2ac804f02cd071e04a80090f8d023e0a4810f001202540f38021158e023c0ce887703be05a40e341e7973628ca0e3cac707c218ac0e387c683bf133448388f311c21dac0e6c34f0395071e27580ff0c2619642c381ee811f008456383e10c5613ac0b183bb01fe1cc4309863b0b0e0f3c0e3865903de023c30d85fa811f0084309854f0b0e07bc0d6808f02d212ac2468abb0615071e3d4807f0e1d071604083b6837f06fc28783df09cd0526194810e811f06b404781e10ead027649a8149013a06ee03a8247089505ee1a489fc82eb025409f415d82e227c20a1c16b036e08742758a25156e080a09fc0091059043e004809501f320b40fe8700815b06fc0f5822b0a1e04e40f340958a16150c04a80ad0716071c25788ac812b2f3404a80d78376142c2a2898d16be10fc0584095838e02b406b88150a16275c06b8a89069a15145af809514ba26344018823101620ac3f38311030211b43fa80f9027e17ac39440d795120d344c684250a8a2d7c04a8a5d0a16275c0fe86e50dd21bfc36886fd062211b4291821707a2050a05ac811071a1ffa058c1390cad02b6544837907c202b45f48ad0815b263422380d7015a2a241b18545047e06d4033806d010212744c68a89052620940ba856901aa0f8409583b7014a10fc59280b10d7e04e40e2861f017605ec1de8979120a1bb2058c0b112ca02d450040d7931a111c305898d15120a4c1f0812b0a8a020416181c70126035c5af828f04fa02941db833713ce27bc4fc895113ee05744fa40d781260f842058b8f01ae04740ac810f0d66253a0e3c36d151102b64c684470159071623f8974815b2974544898d015a129414783e10a8a15a406a809502562d7c14982890c1602041db813902e206d403380a5038a02ec05880bb0c3e1afc0bd89710d92251415d86d482f72fc40a6817a817728b40a68964816302c405d8956838b0f84095840b01ae02640a081590c3e0ef44b340d7823a047c35d40ad951226341b68093052615145af80950c160b0c06980a5015a06d4033833707c204ac35f811d12a227bc06b8bf113cd070e0048a3e834320040d2886e812b06fc11580950e7d065e483838d11c1061e370838d0dd905de1df87e5043e1ce20b1c1630efa08643f24163843a085c3c64155862224b41d141438c76071c121413b9172092447041178d56171c3cf4109862a0e12043c47d15e20ab414b400981661c8c059800907c2021c084812b0b560242084c009022e04ec084808702760b1c0a14149824203fa0a1c009003216840e6413b87c20024043812b06920242043c2b70012021c08bc475166103fe2758210810f03fc1a68087021307fc40a83591005041608b8317030d03fe13180090032011c0228154808f07fc02340f3902a202c3f385230bb102fe3dc838d0f55027623a87c0808f2ce440a404388fa0ab453e82fb03be13845f08af1020a0b82004c0b30e4600240218047056e0242023c5ab0011010e004854b08c206bc15e818d053a16ac02183a50a7e) (ReplayFast.packedGroup 6 0xf4c02082d70b0a033640b85070b6502ce05f88ab090602ca05fc00b02420cc405f88ab15be11f405880cd030502fe05f8331094a000c0f88562817f002c090833115be02fc21b80ad019b25340b583ff0bc206ac2ca820116e102fe1988adf0906000c05f81f10b6a002c09081f1035a0ffc05040bf83e2159205dc33115be21ac1c6887c814b235c1c688fc814320bc1c68830813b000c143401d835a047421883fe8017000c19888ad017e002c00e85b1015e065a024c67b10cd007605d8a5d014222b42a284f10662023c20b80a50da62b7c00e84a5013a0124247842707a6149c297852b03720acc2818133034e08a42f785f10bc6181c1f584a90636092a05dc013115902ce353838d01cd02c6437838d110102b6056849310c102b61c685c48157055c36e40a58662299408b40a18f620e343d1409d8f660e343d240498006173200ec787071a1e22005c12701d6012400e80d10015026618a80aa8123000c0fb88468117018408a404f80fe013a041c0370ab501ce21d83ac80cb019448c8ac70ef9019648c87bc80bf11c457f40558a8a1e5a026c7f303e220e2023c14f02ca25fa021c2d9175501060b582d715fa2c42010c17114d500661108098802b04840db83d30432033418a818507e2165a004c2e3093d00161778422800702cc0018005001213cc24483008007000c00a808300090056026805f00130024023800915120de400a400b89120152001c005057a000c19a80030016091402640038016000c0028489024e1952001c00b000a010c0458019084a000c2cf812703350066244812707f9000e0058005091201940208019013a00840218003045613bc03981270121025e2ba80c480e7222c04e817703d222d42ef8605012e06ac0394097891209ba045c259001501ce2558922808709640394041801600142448251011608bc021839d0b3e010413c408b800a002c1288073824e01ca010c2c7004101ce244862880cb002c026805f888a263202ac19b032900660058ba90032013639180f8803309c4005c009008e2c6c00580090032011e2a88914803300244f68015903a07f437c400b8012154405d800500122a241a6836d06f20b1435b800b015a07943198013002a0e8c0fa81fd0605005640381fd0dcd004e1ce84ae800b004c074800480271c8c002854b056a03e422b800480171fec0fe86de800b002c2638004801700140058013002a011c002800b002600540b980190012013433186170bee154402a845f054a022c06d85bb0e8a209c2468a27012e0f54228816910ee135a026c1ff00090056131804d0256024403280150cdd004e0028bbb0026017c00580051752011a009c005002607fc3bf84710331004e002807300be004c38585a0802705cc00c8199166207fc07986631016200c43b86170bb2004c0b485830b76091c0f78119033501ce02f8ba90015017e00280090aa1002e3918005800a0cd407f400580e6002400280a50142002c06a82631156015447a838d00bd0286052800500e60024050850100aa02c445540a5800a01cc07f8101120e117c06d848d00aa022c3cd804d09de041456f816301490416416805508be022c3cd81e7009a022c56d88f30ed623841a781ba81b712042218549096e04e428b855c8117099422185490272145c2ae80da80ab12042218549060a1a7c12884c1096e0a8c00b805500220a62026c08b0099040603980bb80122452058ca2f179e136c058400b82f60082002c00b01fe01cc00480bb11ea204c3db8903175206b408d802111562d5434f82510086220447c800511fd02ee295853307220e3402f8ba9004222ac5aa869f04a2010c05d405f80121d7413188cc801701cc48380730016248c23887c6801701cc07f8009122a002c21c869f020213bc491882d0f8e23cc47088b9043a046c0d6834f0622017c0f088e511261dac1238b5505462eca080c69f087209541b7830916e6098429b853d04d209d429d800f053d002e004807301fe24545d484ef124620b435887c70d5e23cc48e88e1147e046c0d68b9908560d3c188800b00bf017c0ef40ff80e603e205dc19703d222cc052c9211766029448e400387ba000a055c39d055a0b92052c3d505cd028640d81fd0ded01de24680a10b65002e0aa83a311262c5403b82f3001502861ee8100813b111428e409988e22d1c57f409582320012039ca5d00e62634222812a80e7142c4eb8a8906f226342228072811f0eac55840738a8a15a4544898d001201cc1b1828f0526182c04083b7014a023c09c861f077a02ec0a0815912cd023e04c86f880e720340fe86ea801302cc004404f87860fca004c0090a960ad40874009812a04fc0398b5500e60254027810f07c2002428880a1013a152411f81b30209002608780730012025402f804f07c2023c15e863704c61a9c10b811f0862240c47883b3071a0c4432988b710e601d417c83e30745023e0048095021e013c039805f086202ac2a482630f8e2244047819702ba050c49040db88f2125425b40ab801202544914073809e043c04a800909d60f84039819d01b60834055816f0d82132c194821f00421a9c29a860d00fe047c21885930ba20ecc34d40db80e6043c02780950012079c412822b033a2b340048095158e21dc0b484eb07c2242431581bf0042077c29a843102c2))) (q (q (ReplayFast.packedGroup 6 0x163c10b8039006e0c54354868108ca2c2c22a806f0d41000600a86ad0142151427884790a520114540836d06f2111c58d80ad008600041ce82ad05810006351813d012600e4019802d001a00044e78133009d0036006804b002e06c405b402d84da0254016819308b212e204ac6a3006600dc04a809b13962734508840113a502563518095006600dc4ec8a110155026e0198403080a277c22c8366812b00e40198631139d005600a80950136028622380be81371a6433a809b01420294299838b07221a0c0bf8644814b00e401b80a50c8a209c1098666814b00d401b85f88143011401a8033164e19ac328866d031207cc2cd86410ade0dc4072868c81371aa423584690cca004c3404095802a222c01a8039006e1a5432786730d4a0e4410d85fd0d3a025433485f908d611a433080130cf902560228545150e0fd41b683790b6e1a3c344863f0eb6026a00ac6ad0a8a13c4294839f008a15c434180cf012a01a4335801501c60e3c3494095819e15140208b5a802b118c034866b0016038c1af838f0212220c34880150cb5024632380130c8502361bc8044810f01f431c407f86e6011203ec1f7014901de16d88f280eb01d4214842b0de901d637984310df5013e35a80770e5601f4389404380a60c340d98042808b1514534844701a201140278a890fa5013e043804502662a242a2804f14d2111440e846d09d62c3c0fb86cb084a146c27c807f091a123c413808d0afa01d42f380950efe02440d681670056113204ac4db15c204c41bb87e70716148c3094075808a021c2a2851b09f229a4212807f091e209c246846d07a213ac587880b09b62e9420d877f048e2b8409883770fce0e2c29181b914c60c444af8074811b13ac26d85e3174a1dfc570813106ee1f9c1c589f280ff11b411282310bde181c2f184ab02a608f2027c04501a220aa022c1f1008a1cd4544885a808b07c42a28a69088a2a24429808707a2013c123854514d210945d08b0f1512211c0e0804514a20a34142813d011a213c05286cf012a01fa046c5e30c0a17a42ea84a303922114127883b0142051c05a404f810e01142a28a69084a146c26e8b0f151207c442380bd10a60f44236811f08a617a42ea804f109e07244af8844809f0904594872f0bae21140278baf04921b3c2d5883a810f021c5288a8903e2215a043ca511046151428d84df039e021c5288a8910ae235404681f70df9021e2a28a51161e23b4059854514a229a42128045088e11140cf81190a36137426d8087017503460cf85450a36137c5f240bb8622246c48688fb08da09043b2839501a217a42ea8b4901761bf414588b081a30fcc4a68249122e0cb445840878392174c2f3891b121a11b41f9894d0492245c04388b081672944411407f8a8a29a45878a89078a0a44226407583e2200a022c04503e201fa022c07f0a8a146c26f8075039e0114059407f8a8a146c26f8075039e2a243e980d10e5e01fc586884481a3151428d84df00ea073c54487d309ba2d640228539108901162a28b0f0a8a2a24022823a819b1b3459b40c787a20c4424d825a80530f44014404f843e013a02fc427174a2da402f40bf8842287a05ec44514dd02ee1c9810a81730664414405d8066017205ac46f0679011e023898f029a294a059c1f70d9502c63aa808e815b04dc15f40ab841e278a04ac3750c99024659287bf02362072047c07b0de207dc041c07b0006213c055808f0106000c04a885316ce287c537856b150e215c26f836d023202440e7884500ea07242e985e7047a2e9442d82bd0f09023e00180ad011d001e0948006815b02ac094856a8157020c052c00303fa1f4a050c83b05e6216a041c0030d9d01ee041807b031e1c0204ac003011f2174041c003092d01ee0018497031e07dc03cc00310b901de03d80790f95016e16a80828093216c42b848f10b101162e480c680832f3406b40078082001c3f081390225001e05e88e3000e01044aa8b9f008a126409c80b8808b2e7c0f440418082004412c83fd16fe0fb2020c011032100fe049801b14ed008655f805b007d007e275846d0c45002e456800300150076156802080170074057800b0d3e16c2005c01d0016000c0fc80af0859002e1c58571001600740fc80030b69002e1c5857100ee0074005843500be181c30c81f900061584361401d832e0124020800b071619e400e856d14ba078c022857108f6111400f84370ad606b404a404594ba078c543833100161a14293852b0416035c1e88ba50ac617840dc85030a9a0114047839306222282047c1f7015501160fb8156803b0cc4047801d008a035a00ec331071619e42438b17094a0124020800b104e02d400e838d0141007600e880c814300743fd408f80920cc42528045011e15940fb8186811f0cc40228b17011e16d40fb8282811f002c00e838b0cf2121c2d8404980820cc4005838b011e19e40528adf094a2c5c24385c30ce202ec022804901ae036c52e80a1160e17842ee81a701a102961988adf0159023e1988adf016101060208197066213cc2a2808f115901062d88041071619e40cb4041817e02cc456800b02420cc4297853315be11f424180db036e02941e9816b0082088c4f08135019a165a020c48308fa169402040a58862029206dc4310ce10346434838d10f5010600581210a5e) (ReplayFast.packedGroup 6 0x2384483876b11e61f1c2768311069e11c4110860304fa0f5c19c8a0b125628540eb840714c50046579841300160f9c02683bb1246238448a89070ed622444798311069e11b410d81b914c6180c32983d305120a3c45c8a7d1241001e5798b3b000d00360048032800f001c0e24009950e00dc000800d008a0d342a2802903ee2974046844506da0dcc020800b0da200a40dc8523002a00a40fb86ff005207dc31e86e90dfa1be43728505018d00165b080430002001400a8449005207e40fb8701011216ba002c02903f207dc38080430112010c01481f903ee1c040e98b01002a271c11b80050586005c01780ed01a618843b54005846e010c0e784e309ca000c01481f903ee1c040e98009031600145bc8a9b0ed615ec0ec89c0800b027c1b28bc9000a0d0a004c04309be00a40fc81f70e0202240e74007858608da000c001002a002400c80111665000600a8001029e00a400481dd026605340fc8003058602040da806b00b2019c036895d1292006c05180c101520114003401b800205340a7896b005207dc01b895301ba006c4b180f100e1006e000814f029a26544b5802903ba2574097802703ee000c54d8bbd0b12032c22e80fb067e03dc169805c80330e9c5488112801300a400081dd0282053c0fc81f7006e00240898a07001e074c36580c3008a20b2004c1230085001e024891c8003001c0b28a31000e00ac0008047005205940398b33029607dc07a800900ce06bc4e8801900362b7408880d501b2074200dc02903ee07e40038001001201440b28073006e000c36580a9035220b200cc15102e208ec29b804d177e04aa004c00700562ccc0a58165003205e40c5800913a1006600a8007005606d45994009800e00ac000804701ea00a40b2814b03ee2e1c00d89fa8003001c0158b330296059400a802903ee000c5188019143e02c400f8a5700da06d40bc8001031600744e840018002001c0b2801500562ccc00c8b670006052c50f80b1003e295c004861500da18bc52481a3036a05e41dc85091462018411a802316b60b8454e8205045a296420a82cd01ee05b200fc50909be28c400f83bd00a62a8c0408a590c5e063410a837d0cf1007e1dc83bd004a296200cc00702ca00ac5998a3100c208d400a802903f207dc00187010066007c2ed81b5037a019c03689d114ae2afc2aa85570aee172c0318a590f8e00643b480d9007628a417b837f059e295200cc02903ee07e400a800702ca00ac5998a31003e06d403389d100da295c55f87c70aae172c2a98061126e24e40ac815f0046006404582f30041006623880e101be00ec00c88e505aa016c08682f4803f00cc01481f903ee1c04003816500562ccc51882350296000c0bc818b13a200742bf8b5a803b03bc081803d01b228a2003c043000e261c01481f903ee007401c4007800e00a40fc81f7003e00e60178700803f00e400ec0110ad5001e0148003003a011c0ed8959000e287c284808d014d001e01481f903ee1c0400e804703b62564599814b002a00cc00f809f0092001c4844049979609ac12f841c803f00a40ed8959002a07e40018a9b01522e744b08381166e16dc4bd82070c6d00765998015005207e40fb80370006012c3808049017200743c783db049a1a7c242801f06ea20541798983061e097c2ff40499666000c01481f90296012c4b3823503ee1c0400a80490bb608cc2db818b02061a144a3896101b21b0448a4049805207e4024804b811a287c28484db1666259c5b38015005207dc01b86cb00f6023c03a8125169e020459f802501f9005602580a10029012e02789c70096000c5518055020e223a02ac015005207e40fb8701011200bc062404f8006012c00a854904762a8c57a8b81002a152401481f903ee1c043428003009608ec2d68573070d012e00a802903f201260fb857f0e0101060268238802b0054014803703f2111c4164015802a1844019c02903f200dc4164015805207dc01b86cb002a07e400182731036247415e8429026604ac032813d1475005601481f903ee00dc01987010d9604a400a4033805207e401b808d105a110c2408578805300a403c8003006602bc4294033805201e4020812904b900a60018029011a020c223885a805300a42518003011a29740228083107600cc33f80488067000c0468a5d0106111442b8853005220ec02f80130f0900a60018033150e2974022804b069a0db4422885710a600a4423404d94ee033456e404b886210ac4284043806e00d603e80350d95010601b8003007202743e84039806e003603e800c806f07fc01b81f103fa000c04686ce806f07c403c4035811a02744164033811a111404140158a82110400a402d95162c04304401f8006013200ec1f903e22082000c003000207e4336401597b61462000c00100fe1ac2000c0010d61003602283790d9500060008055001a01141bc864080030114000804106f21904006c1f70cd9000633a80010a8a13c40068319001601a4294866b0632002c01a8033006e06242cc859b0b7a15bc0728649081a17e42388090801b011400688cb06e2021a006c001001a011433581890b3216f4206801506e2007403e8634803b129404c40158312165410b8523000200d401b800b0cee17e400f8013003a11c432e400d8d3219ac34681890b3216f420685f50b2e)) (q (ReplayFast.packedGroup 3 0x124401680cd161200fa005c0090006001400085c90112025a004c007000200545438449001204a453b40098002001401481f903ee2a1c38080030c122a8c1b2805707620a041a24007800a00a40fc81f70006297438086cd000e0014001802903f207dc52e87010002172404b802903f207dc52e80890e01001e135803104650016003802903f207dc0048701000a00041b28097001e0322003c02903f207dc0048701000a0004006800b000e08da005c085012d001e014800503f20054000800903ee1c040018077001a2bcc0038145082600442db84390102247424f80290266002c00a81f9000601dc00280011246) (ReplayFast.packedGroup 2 0x1000604da000c037006a00140038015001600a40fc81f70e0200042228009008a0dcc1b686fd00261bfc37886e90df21b940c086da800b00a40fc81f700161c0430580290006002c0fc81f70e0201141b68545000a005416181b50bb6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16745 : (runProg 6 (evenMask 217) (s16745,get4 s16745 0) p16745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h66 h80 h84 h87 h94 h96 h100 h109 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s16745 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5380,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z1410 28),(R Z7188 u80 80),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2619,Z3823⟩,⟨⟨(R Z461 u2 2),Z5570,(R Z461 u2 2),(R Z461 u2 2)⟩,(R u100 Z1854 100),(R u126 Z2809 126),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z5849 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z2062 100),(R u57 Z3032 57),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z1101,Z6812,Z1101,Z1101⟩,(R u109 Z2339 109),Z3527,Z5212⟩⟩,⟨⟨⟨(R u66 Z87 66),Z5410,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u62 Z1520 62),(R Z7293 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2664,Z3868⟩,⟨⟨Z529,Z5718,Z529,Z529⟩,Z1871,(R (R Z2877 u87 87) u127 127),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z882,(R (R Z5871 u63 63) u127 127),Z882,Z882⟩,Z2159,(R u62 (R u57 Z3129 57) 62),Z4947⟩,⟨⟨(R u7 Z1143 7),Z6887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2386 126),Z3610,Z5271⟩⟩,⟨⟨⟨Z289,Z5469,Z289,Z289⟩,⟨(R u1 Z1663 1),Z7507,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2703,(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z576,Z5768,Z576,Z576⟩,Z1971,(R u57 Z2933 57),Z4784⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z6715,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2233,(R u126 Z3301 126),Z5010⟩,⟨⟨Z1288,Z6923,Z1288,Z1288⟩,Z2485,Z3679,Z5307⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5535,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1788 u36 36),(R Z2770 u125 125),Z4243⟩,⟨⟨Z667,(R (R Z5788 u63 63) u127 127),Z667,Z667⟩,(R u71 Z2012 71),(R u121 Z2961 121),Z4864⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z6766,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,Z2272,Z3385,Z5048⟩,⟨⟨Z1381,Z7025,Z1381,Z1381⟩,Z2560,Z3775,Z5336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1469,Z7215,Z1469,Z1469⟩,Z2632,Z3829⟩,⟨⟨(R u66 Z480 66),(R (R Z5580 u63 63) u127 127),(R u66 Z480 66),(R u66 Z480 66)⟩,(R u100 Z1858 100),(R u126 Z2816 126),Z4579⟩,⟨⟨(R u71 Z749 71),Z5854,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z2073 100),(R u121 Z3047 121),Z4931⟩,⟨⟨Z1112,Z6817,Z1112,Z1112⟩,(R (R u109 Z2346 109) u125 125),Z3533,Z5228⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5415,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1579 u63 63),Z7330,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u20 Z2670 20),Z3876⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5735,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R u109 Z1899 109),(R Z2899 u64 64),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R u66 Z910 66),Z6079,(R u66 Z910 66),(R u66 Z910 66)⟩,Z2185,(R u62 Z3183 62),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z6892,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2393 126),Z3635,Z5275⟩⟩,⟨⟨⟨Z293,Z5488,Z293,Z293⟩,⟨Z1729,Z7576,Z1729,Z1729⟩,(R Z2714 u84 84),Z4095⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5772,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,Z1975,(R u57 Z2942 57),Z4796⟩,⟨⟨(R u20 Z976 20),Z6729,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2240,(R u126 (R u96 Z3305 96) 126),Z5016⟩,⟨⟨Z1305,Z6947,Z1305,Z1305⟩,(R Z2504 u80 80),Z3692,Z5316⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5546,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u100 Z1797 100),(R u62 Z2780 62),Z4303⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5806 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R u71 Z2019 71),(R u62 (R u57 Z2966 57) 62),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z1023,(R Z6790 u80 80),Z1023,Z1023⟩,(R u100 Z2279 100),Z3425,Z5054⟩,⟨⟨(R Z1389 u92 92),Z7054,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2579,Z3782,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5400,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7224,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2649,Z3837⟩,⟨⟨(R u66 Z486 66),(R (R Z5586 u63 63) u127 127),(R u66 Z486 66),(R u66 Z486 66)⟩,(R u100 Z1863 100),(R Z2851 u63 63),Z4651⟩,⟨⟨(R Z779 u32 32),Z5860,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u57 Z2086 57),(R u121 Z3060 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z1124 u94 94),Z6864,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u62 Z2364 62),Z3568,Z5258⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5424,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1591,(R Z7421 u80 80),Z1591,Z1591⟩,(R u20 Z2679 20),Z3881⟩,⟨⟨(R u28 Z552 28),(R (R Z5746 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1920 u69 69) u97 97),Z2911,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u20 Z924 20),Z6379,(R u20 Z924 20),(R u20 Z924 20)⟩,Z2189,(R u62 Z3192 62),Z4972⟩,⟨⟨(R u96 Z1223 96),Z6896,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u109 Z2429 109),Z3649,Z5293⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5494,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u100 Z1750 100),Z7602,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2741,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u109 Z635 109),Z5780,(R u109 Z635 109),(R u109 Z635 109)⟩,(R u7 Z1984 7),(R u57 Z2946 57),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u20 Z980 20),Z6734,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2245,Z3351,Z5036⟩,⟨⟨(R Z1339 u94 94),Z6969,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 Z2509 57),Z3710,Z5325⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5550 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1846 100),(R u62 Z2787 62),Z4407⟩,⟨⟨(R u7 Z707 7),Z5814,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2030,(R u126 (R u121 Z2992 121) 126),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z6798,(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,Z2284,Z3469,Z5198⟩,⟨⟨(R u28 (R u20 Z1396 20) 28),(R Z7069 u80 80),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,Z2585,Z3787,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5405,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u62 Z1509 62),Z7261,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2660,Z3860⟩,⟨⟨Z518,Z5713,Z518,Z518⟩,(R u100 Z1867 100),(R (R Z2873 u87 87) u127 127),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z864,Z5866,Z864,Z864⟩,Z2136,(R Z3119 u92 92),Z4942⟩,⟨⟨(R u7 Z1135 7),Z6883,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 (R u109 Z2377 109) 126),Z3594,Z5265⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5462,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7498,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u100 Z2695 100),Z4023⟩,⟨⟨(R u28 Z560 28),(R (R Z5752 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1931,Z2926,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z6443,(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,Z2207,(R u126 Z3202 126),Z4977⟩,⟨⟨(R u57 Z1248 57),Z6900,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2454,Z3671,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨Z334,(R (R Z5505 u63 63) u127 127),Z334,Z334⟩,⟨(R u100 (R u66 Z1754 66) 100),Z7630,(R u100 (R u66 Z1754 66) 100),(R u100 (R u66 Z1754 66) 100)⟩,Z2761,Z4219⟩,⟨⟨Z654,Z5784,Z654,Z654⟩,(R u7 Z1995 7),(R u121 Z2952 121),Z4856⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z6751,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,Z2254,Z3375,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u28 Z1346 28),Z6980,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2522 57),Z3754,Z5331⟩⟩,⟨⟨⟨Z452,Z5566,Z452,Z452⟩,(R u100 Z1850 100),(R u126 Z2800 126),Z4531⟩,⟨⟨(R u7 Z716 7),Z5845,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2055 u36 36),Z3018,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z1076,Z6805,Z1076,Z1076⟩,(R u100 Z2288 100),Z3501,Z5203⟩,⟨⟨(R u28 (R u20 Z1403 20) 28),Z7092,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,Z2610,Z3805,Z5375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5381 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z7199 u80 80),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,Z2620,Z3824⟩,⟨⟨(R u66 Z477 66),(R (R Z5571 u63 63) u127 127),(R u66 Z477 66),(R u66 Z477 66)⟩,(R u100 Z1855 100),(R u126 Z2812 126),Z4563⟩,⟨⟨(R u71 Z745 71),Z5850,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z2067 100),(R u57 Z3033 57),Z4921⟩,⟨⟨Z1102,Z6813,Z1102,Z1102⟩,(R (R u109 Z2342 109) u125 125),Z3528,Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5411 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1553,(R Z7294 u80 80),Z1553,Z1553⟩,Z2665,Z3873⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5732,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R Z1893 u45 45),Z2878,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u66 Z907 66),(R (R Z5872 u63 63) u127 127),(R u66 Z907 66),(R u66 Z907 66)⟩,Z2161,(R u62 (R u57 Z3131 57) 62),Z4948⟩,⟨⟨(R u7 Z1145 7),Z6888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2388 126),Z3613,Z5272⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5470,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u1 Z1666 1),Z7509,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u100 Z2704 100),Z4055⟩,⟨⟨Z581,Z5769,Z581,Z581⟩,Z1972,(R u57 Z2938 57),Z4790⟩,⟨⟨(R u20 Z973 20),(R Z6716 u80 80),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2236,(R u126 Z3302 126),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u28 Z1291 28),(R Z6932 u80 80),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2501,Z3689,Z5308⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5541 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1790 u36 36),Z2772,Z4247⟩,⟨⟨Z676,Z5796,Z676,Z676⟩,(R u71 Z2013 71),(R u121 Z2962 121),Z4865⟩,⟨⟨(R u20 Z989 20),Z6777,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u100 Z2276 100),Z3386,Z5049⟩,⟨⟨Z1384,Z7036,Z1384,Z1384⟩,Z2572,Z3776,Z5337⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5389 u63 63) u127 127),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1471,Z7218,Z1471,Z1471⟩,Z2635,Z3830⟩,⟨⟨(R u66 Z481 66),(R (R Z5583 u63 63) u127 127),(R u66 Z481 66),(R u66 Z481 66)⟩,(R u100 Z1859 100),(R u126 Z2818 126),Z4583⟩,⟨⟨(R u71 Z751 71),Z5855,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z2074 100),(R u121 Z3048 121),Z4932⟩,⟨⟨Z1114,Z6827,Z1114,Z1114⟩,Z2348,Z3534,Z5230⟩⟩,⟨⟨⟨Z141,(R (R Z5416 u63 63) u127 127),Z141,Z141⟩,⟨(R u96 Z1580 96),Z7335,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u20 Z2673 20),Z3877⟩,⟨⟨Z546,Z5736,Z546,Z546⟩,Z1900,(R Z2900 u64 64),Z4723⟩,⟨⟨(R (R Z912 u81 81) u84 84),Z6183,(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,Z2186,(R u62 Z3189 62),Z4956⟩,⟨⟨Z1182,Z6893,Z1182,Z1182⟩,(R u126 Z2394 126),Z3642,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5490,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1734 u2 2) u36 36),Z7586,(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,Z2719,Z4099⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5773 u63 63) u127 127),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,Z1976,(R u57 Z2943 57),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u20 Z977 20),Z6731,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2241,(R u126 (R u96 Z3306 96) 126),Z5019⟩,⟨⟨Z1313,Z6959,Z1313,Z1313⟩,(R Z2505 u80 80),Z3696,Z5317⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5547,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u100 Z1799 100),(R u62 Z2781 62),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5808,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u71 Z2021 71),(R u62 (R u57 Z2970 57) 62),Z4883⟩,⟨⟨Z1032,(R Z6791 u80 80),Z1032,Z1032⟩,Z2281,Z3427,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R Z1390 u92 92),Z7055,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2581,Z3783,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5401,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7225,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2652,Z3839⟩,⟨⟨(R Z489 u73 73),Z5710,(R Z489 u73 73),(R Z489 u73 73)⟩,(R u100 Z1864 100),Z2852,Z4659⟩,⟨⟨(R Z783 u32 32),(R (R Z5861 u63 63) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u121 Z2112 121),Z3071,Z4937⟩,⟨⟨(R Z1126 u94 94),Z6872,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u62 Z2365 62),Z3570,Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5430 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z7428 u80 80),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R u20 Z2681 20),Z3983⟩,⟨⟨Z553,Z5747,Z553,Z553⟩,Z1924,Z2914,Z4734⟩,⟨⟨(R u20 Z926 20),Z6394,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2194,(R u62 Z3193 62),Z4973⟩,⟨⟨(R u96 Z1228 96),Z6897,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u109 Z2431 109),Z3661,Z5294⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5498 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u100 (R u66 Z1751 66) 100),Z7603,(R u100 (R u66 Z1751 66) 100),(R u100 (R u66 Z1751 66) 100)⟩,Z2743,Z4199⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5781,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u7 Z1986 7),(R u57 Z2947 57),Z4849⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z6746,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,Z2246,Z3353,Z5037⟩,⟨⟨(R (R Z1340 u92 92) u94 94),Z6970,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u57 Z2512 57),Z3712,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5553,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1847 100),(R u62 Z2789 62),Z4411⟩,⟨⟨(R u7 Z710 7),(R (R Z5816 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2044,(R u126 (R u121 Z2996 121) 126),Z4889⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z6801,(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,(R u100 Z2285 100),Z3470,Z5199⟩,⟨⟨(R u28 Z1397 28),(R Z7073 u80 80),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2586,Z3789,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5406,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u62 Z1510 62),Z7262,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2661,Z3861⟩,⟨⟨Z519,Z5714,Z519,Z519⟩,(R u100 Z1868 100),(R Z2874 u87 87),Z4679⟩,⟨⟨(R u20 Z875 20),(R (R Z5867 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,Z2141,(R Z3120 u92 92),Z4943⟩,⟨⟨(R u7 Z1137 7),Z6884,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u109 Z2380 109) 126),Z3595,Z5266⟩⟩,⟨⟨⟨Z267,(R (R Z5463 u63 63) u127 127),Z267,Z267⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z7499,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,Z2697,Z4027⟩,⟨⟨(R u28 Z563 28),Z5755,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1937,Z2927,Z4768⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z6471,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2219,(R u126 Z3204 126),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u121 Z1265 121),Z6904,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2459,Z3674,Z5300⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5507 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1755,Z7632,Z1755,Z1755⟩,(R Z2766 u125 125),Z4227⟩,⟨⟨Z657,(R (R Z5785 u63 63) u127 127),Z657,Z657⟩,(R u7 Z1996 7),(R u121 Z2955 121),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z6761,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,Z2261,Z3376,Z5043⟩,⟨⟨(R u28 Z1347 28),Z7016,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2535 121),Z3756,Z5333⟩⟩,⟨⟨⟨Z453,Z5567,Z453,Z453⟩,(R u100 Z1851 100),(R u126 Z2803 126),Z4539⟩,⟨⟨(R u7 Z719 7),(R (R Z5846 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z2057 100),(R u57 Z3020 57),Z4895⟩,⟨⟨Z1082,Z6806,Z1082,Z1082⟩,Z2291,Z3503,Z5204⟩,⟨⟨(R u28 Z1404 28),Z7105,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2611,Z3806,Z5376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5383,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1447,Z7202,Z1447,Z1447⟩,Z2623,Z3827⟩,⟨⟨Z478,Z5575,Z478,Z478⟩,(R u100 Z1856 100),(R u126 Z2813 126),Z4567⟩,⟨⟨(R u71 Z746 71),(R (R Z5851 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z2068 100),(R u57 Z3034 57),Z4927⟩,⟨⟨Z1103,Z6815,Z1103,Z1103⟩,(R (R u109 Z2344 109) u125 125),Z3530,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5412,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1574 u32 32),(R Z7298 u80 80),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2666,Z3874⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5733,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1894,Z2884,Z4711⟩,⟨⟨Z908,Z6030,Z908,Z908⟩,Z2162,(R u62 Z3181 62),Z4949⟩,⟨⟨(R u7 Z1146 7),Z6889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2390 126),Z3620,Z5273⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z5472 u63 63) u127 127),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u1 Z1672 1),Z7520,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u100 Z2706 100),Z4059⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5770,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,Z1973,(R u57 Z2939 57),Z4792⟩,⟨⟨(R u20 Z974 20),Z6717,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2237,(R u126 (R u96 Z3303 96) 126),Z5014⟩,⟨⟨(R u28 Z1299 28),(R Z6933 u80 80),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2502 u80 80),Z3690,Z5310⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5544,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1791,(R u62 Z2774 62),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z677,Z5799,Z677,Z677⟩,(R u71 Z2016 71),(R u121 Z2963 121),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R Z6779 u80 80),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R u100 Z2277 100),Z3413,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1387,(R Z7038 u80 80),Z1387,Z1387⟩,Z2573,Z3778,Z5338⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5397,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1472,Z7220,Z1472,Z1472⟩,Z2643,Z3833⟩,⟨⟨Z482,Z5584,Z482,Z482⟩,(R u100 Z1860 100),Z2825,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z762,(R (R Z5856 u63 63) u127 127),Z762,Z762⟩,(R u100 Z2075 100),(R u121 Z3058 121),Z4933⟩,⟨⟨Z1115,Z6837,Z1115,Z1115⟩,(R u62 Z2360 62),Z3564,Z5233⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),(R (R Z5417 u63 63) u127 127),(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,⟨(R u96 Z1582 96),(R Z7398 u80 80),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u20 Z2675 20),Z3878⟩,⟨⟨(R u28 Z549 28),(R (R Z5737 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u109 Z1905 109),(R Z2904 u64 64),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨Z917,Z6247,Z917,Z917⟩,Z2187,(R u62 Z3190 62),Z4959⟩,⟨⟨(R u20 Z1195 20),Z6894,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R Z2423 u45 45),Z3645,Z5283⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5491,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1735 u2 2) u36 36),Z7598,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,Z2735,Z4107⟩,⟨⟨Z599,Z5777,Z599,Z599⟩,Z1977,(R u57 Z2944 57),Z4803⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z6732,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2242,Z3317,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z6964,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2506 u80 80),Z3707,Z5318⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5548,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1817 u67 67) u97 97),(R u62 Z2783 62),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5810 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u71 Z2022 71),(R u62 (R u57 Z2971 57) 62),Z4885⟩,⟨⟨Z1047,Z6793,Z1047,Z1047⟩,(R u100 Z2282 100),Z3430,Z5194⟩,⟨⟨(R Z1391 u92 92),Z7059,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2582,Z3784,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z5402 u63 63) u127 127),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7226,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2657,Z3854⟩,⟨⟨Z514,Z5711,Z514,Z514⟩,(R u100 Z1865 100),Z2854,Z4663⟩,⟨⟨(R Z784 u32 32),(R (R Z5862 u63 63) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u121 (R u109 Z2115 109) 121),(R Z3092 u64 64),Z4938⟩,⟨⟨(R Z1127 u94 94),Z6876,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u62 Z2367 62),Z3589,Z5262⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5454,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1641 96),Z7490,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u20 Z2684 20),Z4007⟩,⟨⟨(R u28 Z554 28),Z5748,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1925,Z2923,Z4736⟩,⟨⟨Z943,Z6395,Z943,Z943⟩,Z2196,(R (R u62 Z3194 62) u64 64),Z4975⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z6898,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u109 Z2440 109),Z3663,Z5295⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5500,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u100 Z1752 100),Z7621,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2744,Z4211⟩,⟨⟨Z652,(R (R Z5782 u63 63) u127 127),Z652,Z652⟩,(R u7 Z1987 7),(R u57 Z2948 57),Z4852⟩,⟨⟨(R u20 Z982 20),(R Z6749 u80 80),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2248,Z3355,Z5039⟩,⟨⟨Z1341,Z6975,Z1341,Z1341⟩,(R u57 Z2518 57),Z3713,Z5329⟩⟩,⟨⟨⟨Z440,Z5557,Z440,Z440⟩,(R u100 Z1848 100),(R u62 Z2790 62),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),Z5841,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2052 u36 36),(R u126 (R u121 Z2997 121) 126),Z4891⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6803,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u100 Z2286 100),Z3471,Z5201⟩,⟨⟨(R u28 Z1398 28),Z7088,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2607,Z3801,(R (R Z5372 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z5407 u63 63) u127 127),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u62 Z1518 62),Z7263,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2662,Z3862⟩,⟨⟨Z525,Z5715,Z525,Z525⟩,(R u100 Z1869 100),(R (R Z2875 u87 87) u127 127),Z4683⟩,⟨⟨(R u20 Z877 20),(R (R Z5868 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2145,(R Z3121 u92 92),Z4945⟩,⟨⟨(R u7 Z1139 7),Z6885,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 (R u109 Z2382 109) 126),Z3596,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5466,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z7500,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,(R u100 Z2698 100),Z4035⟩,⟨⟨Z564,Z5758,Z564,Z564⟩,Z1948,Z2929,Z4774⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6695,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2222,(R u126 Z3207 126),Z5002⟩,⟨⟨(R u121 Z1268 121),Z6918,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2463,Z3675,Z5301⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5508 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u66 Z1757 66),Z7673,(R u66 Z1757 66),(R u66 Z1757 66)⟩,(R Z2767 u125 125),Z4231⟩,⟨⟨Z663,Z5786,Z663,Z663⟩,(R u71 Z2007 71),(R u121 Z2956 121),Z4861⟩,⟨⟨(R u20 Z986 20),Z6762,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u100 Z2270 100),Z3382,Z5045⟩,⟨⟨(R u28 Z1349 28),Z7020,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u121 Z2538 121),Z3757,Z5334⟩⟩,⟨⟨⟨Z456,Z5568,Z456,Z456⟩,(R u100 Z1852 100),(R u126 Z2806 126),Z4543⟩,⟨⟨(R u7 Z722 7),Z5847,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2059,(R u57 Z3021 57),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z1098,Z6807,Z1098,Z1098⟩,(R u109 Z2325 109),Z3509,Z5206⟩,⟨⟨(R u28 (R u20 Z1408 20) 28),Z7112,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2612,Z3808,Z5377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1461,Z7213,Z1461,Z1461⟩,Z2625,Z3828⟩,⟨⟨Z479,(R (R Z5576 u63 63) u127 127),Z479,Z479⟩,(R u100 Z1857 100),(R u126 Z2815 126),Z4575⟩,⟨⟨(R u71 Z748 71),(R (R Z5852 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z2069 100),(R u121 Z3046 121),Z4930⟩,⟨⟨Z1108,Z6816,Z1108,Z1108⟩,(R (R u109 Z2345 109) u125 125),Z3531,Z5225⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5414 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1578 u32 32) u63 63),Z7308,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2667,Z3875⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5734,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R Z1897 u45 45),Z2888,Z4715⟩,⟨⟨(R u66 Z909 66),Z6055,(R u66 Z909 66),(R u66 Z909 66)⟩,Z2183,(R u62 Z3182 62),Z4950⟩,⟨⟨(R u7 Z1148 7),Z6890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2391 126),Z3632,Z5274⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z5480 u63 63) u127 127),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1712,Z7566,Z1712,Z1712⟩,(R u100 Z2709 100),Z4079⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5771,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,Z1974,(R u57 Z2940 57),Z4793⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z6718,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2239,(R u126 Z3304 126),Z5015⟩,⟨⟨(R u28 Z1302 28),(R Z6937 u80 80),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2503 u80 80),Z3691,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5545,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u100 Z1796 100),(R u62 Z2777 62),Z4291⟩,⟨⟨Z683,(R (R Z5801 u63 63) u127 127),Z683,Z683⟩,(R u71 Z2018 71),(R (R u121 Z2964 121) u125 125),Z4870⟩,⟨⟨(R u20 Z993 20),(R Z6780 u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,Z2278,Z3422,Z5052⟩,⟨⟨(R Z1388 u92 92),Z7039,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2576,Z3780,(R (R Z5339 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5398,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1487,Z7223,Z1487,Z1487⟩,Z2646,Z3835⟩,⟨⟨(R u66 Z484 66),(R (R Z5585 u63 63) u127 127),(R u66 Z484 66),(R u66 Z484 66)⟩,(R u100 Z1861 100),Z2826,Z4611⟩,⟨⟨Z771,Z5858,Z771,Z771⟩,Z2080,(R u121 Z3059 121),Z4935⟩,⟨⟨Z1121,Z6854,Z1121,Z1121⟩,(R u62 Z2362 62),Z3566,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u66 Z182 66) 100),Z5421,(R u100 (R u66 Z182 66) 100),(R u100 (R u66 Z182 66) 100)⟩,⟨(R u96 Z1585 96),(R Z7399 u80 80),(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2677,Z3879⟩,⟨⟨Z551,Z5740,Z551,Z551⟩,(R u109 Z1911 109),Z2910,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u20 Z922 20),Z6271,(R u20 Z922 20),(R u20 Z922 20)⟩,Z2188,(R u62 Z3191 62),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u96 Z1222 96),Z6895,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2426 u63 63),Z3647,Z5292⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5493 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u100 Z1749 100),Z7601,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2740,Z4111⟩,⟨⟨(R u109 Z629 109),(R (R Z5778 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,(R u7 Z1981 7),(R u57 Z2945 57),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R Z6733 u80 80),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,Z2243,Z3335,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z6965,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2507,Z3708,Z5324⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5549,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u100 Z1845 100),(R u62 Z2786 62),Z4399⟩,⟨⟨Z705,Z5812,Z705,Z705⟩,(R u71 Z2023 71),(R u62 (R u57 Z2972 57) 62),Z4886⟩,⟨⟨Z1058,Z6795,Z1058,Z1058⟩,(R u100 Z2283 100),Z3456,Z5197⟩,⟨⟨(R Z1392 u92 92),(R Z7068 u80 80),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2584,Z3786,Z5369⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5404,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u62 Z1507 62),Z7258,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2658,Z3859⟩,⟨⟨Z515,Z5712,Z515,Z515⟩,(R u100 Z1866 100),Z2857,Z4667⟩,⟨⟨(R u1 Z823 1),(R (R Z5865 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 (R u109 Z2121 109) 121),Z3118,Z4941⟩,⟨⟨(R Z1128 u94 94),Z6881,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u62 Z2368 62),Z3593,Z5264⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5457,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z7496,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,Z2693,Z4011⟩,⟨⟨(R u28 Z558 28),Z5750,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1928,Z2925,Z4745⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z6441,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,Z2198,(R u126 Z3201 126),Z4976⟩,⟨⟨(R u57 Z1242 57),Z6899,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2452 u127 127),Z3665,Z5296⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z5502 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u100 (R u66 Z1753 66) 100),Z7625,(R u100 (R u66 Z1753 66) 100),(R u100 (R u66 Z1753 66) 100)⟩,Z2755,Z4215⟩,⟨⟨Z653,Z5783,Z653,Z653⟩,(R u7 Z1990 7),(R u121 Z2949 121),Z4853⟩,⟨⟨(R u20 Z983 20),Z6750,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2252,Z3359,Z5040⟩,⟨⟨(R u28 Z1342 28),Z6976,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u57 Z2521 57),Z3715,Z5330⟩⟩,⟨⟨⟨Z450,(R (R Z5558 u63 63) u127 127),Z450,Z450⟩,(R u100 Z1849 100),(R u62 Z2792 62),Z4515⟩,⟨⟨(R u7 Z714 7),(R (R Z5842 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2053 u36 36),(R u126 (R u121 Z2998 121) 126),Z4892⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z6804,(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,Z2287,Z3472,Z5202⟩,⟨⟨(R u28 (R u20 Z1402 20) 28),Z7090,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,Z2608,Z3803,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5409,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u62 Z1519 62),Z7264,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2663,Z3866⟩,⟨⟨Z526,(R (R Z5716 u63 63) u127 127),Z526,Z526⟩,(R u100 Z1870 100),(R (R Z2876 u87 87) u127 127),Z4687⟩,⟨⟨(R u20 Z879 20),Z5869,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2157,(R Z3123 u92 92),Z4946⟩,⟨⟨(R u7 Z1141 7),(R Z6886 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 (R u109 Z2384 109) 126),Z3606,Z5270⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5467,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z7506,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,(R u100 Z2700 100),Z4039⟩,⟨⟨(R u28 Z565 28),(R (R Z5760 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,Z1949,Z2930,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u20 Z971 20),Z6713,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2224,(R u126 (R (R Z3210 u94 94) u125 125) 126),Z5005⟩,⟨⟨(R u121 Z1274 121),Z6919,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2472,Z3677,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5532,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1787 u36 36),Z7675,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2769 u125 125),Z4239⟩,⟨⟨Z666,(R (R Z5787 u63 63) u127 127),Z666,Z666⟩,(R u71 Z2010 71),(R u121 Z2957 121),Z4862⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R Z6764 u80 80),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,Z2271,Z3384,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1358,Z7021,Z1358,Z1358⟩,(R u121 Z2544 121),Z3763,Z5335⟩⟩,⟨⟨⟨Z459,Z5569,Z459,Z459⟩,(R u100 Z1853 100),(R u126 Z2807 126),Z4547⟩,⟨⟨(R u7 Z723 7),Z5848,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z2061 100),(R u57 Z3022 57),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨Z1100,Z6809,Z1100,Z1100⟩,(R u109 Z2336 109),Z3519,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u28 (R u20 Z1409 20) 28),Z7158,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2613,Z3809,Z5379⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16745 ok16745)
