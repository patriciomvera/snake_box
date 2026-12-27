import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s30009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918839882200645643) (lf 57349) (lf 57349)) (node (lf 100617059360931) (lf 1116987274044571692) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455614601) (lf 8191246156226359771144) (lf 114912455614601) (lf 114912455614601)) (lf 3350935)) (node (node (lf 79791760605869320014209030) (lf 981868287690604568) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449600047) (lf 864791192469504054) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 127555698065428) (lf 114912858317001) (lf 114912858317001)) (lf 3244337)) (node (node (lf 14027202705) (lf 9150566928849641881624) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 9150503900445091135552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 891813892429758502) (lf 122060489244826) (lf 122060489244826)) (lf 3375481)) (node (node (lf 1269909) (lf 1035944469373550632) (lf 1269909) (lf 1269909)) (node (lf 106115557171377) (lf 1035951068054077536) (lf 106115557171377) (lf 106115557171377)) (node (lf 1949898) (lf 1044943978355015748) (lf 1949898) (lf 1949898)) (lf 918828887084204043))) (node (node (node (lf 1204357) (lf 1008916276754251848) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 900825483422728244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 7305577262904345001996) (lf 120410282221763) (lf 120410282221763)) (lf 3293453)) (node (node (lf 1155085) (lf 837753097467363352) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 8265123229802647207990) (lf 3288703017) (lf 3288703017)) (node (lf 14295916739) (lf 828753600967917590) (lf 14295916739) (lf 14295916739)) (lf 3375425)) (node (node (lf 10182836929063844724740) (lf 1116987273641295912) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11584834533905444192282) (lf 7822338331533634011208) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025195727) (lf 127555698245674) (lf 123710025195727) (lf 123710025195727)) (lf 83571943604235)) (node (node (lf 1302679) (lf 1008900880973856812) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 8191020976244990836744) (lf 14161633475) (lf 14161633475)) (lf 974899) (lf 109960491499572))) (node (node (node (lf 1409359877) (lf 1117009265149542484) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1008918473160097844) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968260804) (lf 1044925282898968588) (lf 114362968260804) (lf 114362968260804)) (lf 3293463)) (node (node (lf 81605370723245044590002182) (lf 7084387477402337886232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 8265042167208377647162) (lf 3959857203) (lf 3959857203)) (node (lf 14295793812) (lf 936831191771381782) (lf 14295793812) (lf 14295793812)) (lf 3490121)) (node (node (lf 10268893331) (lf 954863182198259752) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244535) (lf 1035937873914544200) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821457) (lf 8781541988576371720240) (lf 17248821457) (lf 17248821457)) (lf 981868290979348504)) (node (node (lf 1843345) (lf 9150422824656682041388) (lf 1843345) (lf 1843345)) (node (lf 14295867589) (lf 6494001586253917896712) (lf 14295867589) (lf 14295867589)) (lf 2023655) (lf 900819990092513334))) (node (node (node (lf 13221798021) (lf 123153758814219) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1117019159478976564) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 891789697939456012) (lf 14027448523) (lf 14027448523)) (lf 3326247)) (node (node (lf 1187857) (lf 7822320290746845429784) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 981886981804605498) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 792723700276658212) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 10268876937) (lf 1035933474257109032) (lf 10268876937) (lf 10268876937)) (node (lf 864796144299327646) (lf 8486484175180238897236) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805324288199) (lf 127556637884486) (lf 135805324288199) (lf 135805324288199)) (lf 119852807553035)) (node (node (lf 801734203301724323) (lf 7822338316140471222316) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1646665) (lf 8781442887394336833544) (lf 1646665) (lf 1646665)) (lf 2105533) (lf 900822189115768890)))) (node (node (node (node (lf 548869) (lf 954868683447631936) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 918834384642424884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 8781587002582412951560) (lf 128106595131529) (lf 128106595131529)) (lf 3547567)) (node (node (lf 900799099506311300) (lf 83571339755544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 8265042165009354391606) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 7674737328758622568468) (lf 114912724066449) (lf 114912724066449)) (lf 3473717)) (node (node (lf 1812127763) (lf 1035911485635477528) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184537) (lf 8486457142587358347328) (lf 136902151184537) (lf 136902151184537)) (node (lf 745557) (lf 999900283486847014) (lf 745557) (lf 745557)) (lf 3473785)) (node (node (lf 1220749) (lf 1035947767908483112) (lf 1220749) (lf 1220749)) (node (lf 141300197695665) (lf 6051162634893771505672) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 1044949476047454278) (lf 1957999) (lf 1957999)) (lf 981879286095626284))) (node (node (node (lf 1204359) (lf 1117002668079775816) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1008911876090232884) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 8191020978444014092300) (lf 14698537163) (lf 14698537163)) (lf 3244303)) (node (node (lf 9887797121270128132100) (lf 954846689523826712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362477585) (lf 8486511180285328752694) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 828759098526138390) (lf 1728659) (lf 1728659)) (lf 3522881)) (node (node (lf 14295408787) (lf 105557411659816) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844221098) (lf 9150503904843137646664) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070927) (lf 891813893100847152) (lf 14967070927) (lf 14967070927)) (lf 83571943735320)) (node (node (lf 12819095707) (lf 7084369473998944649260) (lf 12819095707) (lf 12819095707)) (node (lf 11953832472922519257092) (lf 7305586267904576503816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1728691) (lf 119856096297012))) (node (node (node (lf 2483134469) (lf 1035947767908483083) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 981901273039798324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114362968211596) (lf 6494019602851450667020) (lf 114362968211596) (lf 114362968211596)) (lf 3195163)) (node (node (lf 1433745) (lf 8043618169236979400728) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 7822338323837052616762) (lf 12282388627) (lf 12282388627)) (node (lf 16577716423) (lf 828753601236353050) (lf 16577716423) (lf 16577716423)) (lf 3342667)) (node (node (lf 6715326495144419672198) (lf 864793387331960872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 8486457149184428113996) (lf 69823216705591) (lf 69823216705591)) (node (lf 1900708) (lf 1071984266475061296) (lf 1900708) (lf 1900708)) (lf 1116976279532273688)) (node (node (lf 15101075609) (lf 8043645201829859950636) (lf 15101075609) (lf 15101075609)) (node (lf 7822338331541218279556) (lf 7674593206973476683784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 206716307161176) (lf 981884783653765174))) (node (node (node (lf 319495) (lf 126452293746699) (lf 319495) (lf 319495)) (node (lf 846771849111306380) (lf 7527109351664846848054) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 7010438369321756573716) (lf 13893198023) (lf 13893198023)) (lf 3522857)) (node (node (lf 3288473609) (lf 9150485864056349065240) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9150620990736868098106) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 127555698196516) (lf 66526963769417) (lf 66526963769417)) (lf 3539297)) (node (node (lf 50031738740763) (lf 954873077803057192) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 122058139484248) (lf 131407143297191) (lf 131407143297191)) (lf 126450682626059)) (node (node (lf 88253503491431971867082756) (lf 8043735273822407524396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852103) (lf 936849886690279432) (lf 48933703852103) (lf 48933703852103)) (lf 1720444884563640382) (lf 954865384912748602)))) (node (node (node (node (lf 286731) (lf 1008911876090232843) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 1035927976698888244) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747592) (lf 5682263784414951669772) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3227913)) (node (node (lf 106507) (lf 7379472332187444281368) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 7822338321638029361206) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 7674755343157132083220) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3424567)) (node (node (lf 10403111059) (lf 837764092583575592) (lf 10403111059) (lf 10403111059)) (node (lf 1116998273120780440) (lf 8486484164185122619456) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 696397) (lf 7305793449980110340134) (lf 696397) (lf 696397)) (lf 3219847)) (node (node (lf 1302559) (lf 1117015860944044072) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 630578720528236552) (lf 4765294659) (lf 4765294659)) (node (lf 16040911023) (lf 127557308186704) (lf 16040911023) (lf 16040911023)) (lf 1116987273641295883))) (node (node (node (lf 1335435) (lf 1117004866834595916) (lf 1335435) (lf 1335435)) (node (lf 102816082649251) (lf 954873077803057204) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 6272568601973985820684) (lf 44535388921925) (lf 44535388921925)) (lf 3178773)) (node (node (lf 13758472325) (lf 1116976278525083672) (lf 13758472325) (lf 13758472325)) (node (lf 864788446912544912) (lf 7379562422871689527354) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973385237) (lf 855785094336987158) (lf 5973385237) (lf 5973385237)) (lf 3227973)) (node (node (lf 954846693886673028) (lf 119852807651368) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 954873080621727816) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338137) (lf 1071957878195994672) (lf 6510338137) (lf 6510338137)) (lf 819738704125280280)) (node (node (lf 14966841503) (lf 8264961094718503436332) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 693629115311538184) (lf 117111747289283) (lf 117111747289283)) (lf 8121147495) (lf 126453166161972))) (node (node (node (lf 9463472261) (lf 119855223881739) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 116556688949300) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 7305703363693911605260) (lf 6376005711) (lf 6376005711)) (lf 3326235)) (node (node (lf 1695883) (lf 837753102030815256) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 918836587021303866) (lf 169328347856932) (lf 169328347856932)) (node (lf 135254830104774) (lf 127553684307994) (lf 135254830104774) (lf 135254830104774)) (lf 3342673)) (node (node (lf 48929945346057) (lf 981886979388424232) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 9150566957436944203852) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 104465953390654) (lf 1892455) (lf 1892455)) (lf 100064618266664)) (node (node (lf 2885984291) (lf 864785694911365164) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 7305676339897124077576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141303956300009) (lf 1035927978913873974))) (node (node (node (lf 1368199) (lf 774702701744554008) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 8486340043499488362550) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 828753600833699860) (lf 16040714439) (lf 16040714439)) (lf 3260715)) (node (node (lf 1187981) (lf 9150503878454858579992) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 7822320312737077985344) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210304249880) (lf 828755801064947750) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3342703)) (node (node (lf 12550660251) (lf 109959619084328) (lf 12550660251) (lf 12550660251)) (node (lf 106115691421881) (lf 1117009264277127252) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108013067185733798) (lf 130857454469230) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 9060728872)) (node (node (lf 94569074278532) (lf 954857687458938924) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 7674701293364533772296) (lf 44535120437257) (lf 44535120437257)) (lf 17248821441) (lf 1008908580441292858)))) (node (node (node (node (lf 548899) (lf 105562176995392) (lf 548899) (lf 548899)) (node (lf 1333091880732508196) (lf 954865381221548084) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12175256455500821782538) (lf 6493920523659648335884) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 3178765)) (node (node (lf 1155211) (lf 8486276976612030644248) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 8043735279319965663286) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 127553281654804) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3440955)) (node (node (lf 14161240211) (lf 954857684640038952) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 1008911878103760960) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913153249393756454942) (lf 1044943976341749798) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408255)) (node (node (lf 4228112407) (lf 900814488306352172) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 7010429355525432049672) (lf 13624713411) (lf 13624713411)) (lf 24696963120) (lf 100059182432267))) (node (node (node (lf 1597603) (lf 1035944471588290644) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1117002666804314164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 828747003226963980) (lf 114912724082885) (lf 114912724082885)) (lf 3162391)) (node (node (lf 647185) (lf 7379517368183718068248) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 8265006138411358617658) (lf 105564995960976) (lf 105564995960976)) (node (lf 117112149942421) (lf 7674737329858134196246) (lf 117112149942421) (lf 117112149942421)) (lf 3227975)) (node (node (lf 10256524826167014998022) (lf 837769590141796392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559213) (lf 981894678385999944) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 882802289893998640) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 864774695634010123)) (node (node (lf 1253521) (lf 7379535393577343860780) (lf 1253521) (lf 1253521)) (node (lf 13758963909) (lf 7305649318299359805448) (lf 13758963909) (lf 13758963909)) (lf 7986798647) (lf 837769595309211702))) (node (node (node (lf 11074117765) (lf 1117015861950873696) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 119855223881780) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 127555697999884) (lf 7449731147) (lf 7449731147)) (lf 3211559)) (node (node (lf 1433759) (lf 8043645190834743672856) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 9150539925943575281722) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830006422) (lf 1044926384021225508) (lf 135254830006422) (lf 135254830006422)) (lf 3342685)) (node (node (lf 84122774184073) (lf 900825483422728232) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309487) (lf 1008918475173527628) (lf 105015911309487) (lf 105015911309487)) (node (lf 13208400242012120989734) (lf 936856486981271620) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 109960223064104)) (node (node (lf 12013838499) (lf 8265042159511796252716) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 7305703361494888349704) (lf 15503794375) (lf 15503794375)) (lf 1153058410315186360) (lf 1116992771199516683))) (node (node (node (lf 40134926082057) (lf 864774695634141208) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243499) (lf 8043645207327418089526) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 792714904183635988) (lf 6510223437) (lf 6510223437)) (lf 3440941)) (node (node (lf 11879456905) (lf 8486457120597125791768) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 900825487046672448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 1044931881713664038) (lf 122610245066955) (lf 122610245066955)) (lf 3457393)) (node (node (lf 14698373275) (lf 1117004865827602472) (lf 14698373275) (lf 14698373275)) (node (lf 141300197744825) (lf 9150621008329054142554) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904835915977) (lf 1044949475510583358) (lf 136904835915977) (lf 136904835915977)) (lf 837764092583575563)) (node (node (lf 88858040197222780681601030) (lf 8486511174787770613804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 882780299661443080) (lf 114912455614661) (lf 114912455614661)) (lf 3227907) (lf 102263642112058))))) (node (node (node (node (node (lf 90117) (lf 954868679756480519) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 837769590141796404) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147913) (lf 909801897425715208) (lf 128106595147913) (lf 128106595147913)) (lf 3449251)) (node (node (lf 110511187435657) (lf 1008889885857480728) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702699) (lf 7527172402059630149686) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 855765298966937620) (lf 123709085573325) (lf 123709085573325)) (lf 3375413)) (node (node (lf 1204243) (lf 981868290106933272) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 918839885556187200) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060489179290) (lf 909828290939273254) (lf 122060489179290) (lf 122060489179290)) (lf 3408249)) (node (node (lf 1269901) (lf 1117009263874179112) (lf 1269901) (lf 1269901)) (node (lf 12953559225) (lf 1117015861346893920) (lf 12953559225) (lf 12953559225)) (node (lf 1949866) (lf 936856480538820676) (lf 1949866) (lf 1949866)) (lf 954857688062918700))) (node (node (node (lf 1335429) (lf 1035937874518523976) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 918839882200645684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980291) (lf 7453151215494289850380) (lf 13758980291) (lf 13758980291)) (lf 3326221)) (node (node (lf 9887652990688889487364) (lf 864774695634239512) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 8486484158687564480566) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 7305658333195195957270) (lf 14295916691) (lf 14295916691)) (lf 3408193)) (node (node (lf 10182981044251920580612) (lf 94566456066088) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105016045559979) (lf 8043699260418551283784) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195679) (lf 127554758049834) (lf 123710025195679) (lf 123710025195679)) (lf 9060024331)) (node (node (lf 1564831) (lf 1035922479140732972) (lf 1564831) (lf 1564831)) (node (lf 945866985711370435) (lf 1044916486537379848) (lf 945866985711370435) (lf 945866985711370435)) (lf 811059) (lf 112155286732811))) (node (node (node (lf 2483101701) (lf 116557293273172) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1035940071326974004) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 828753600296828940) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326231)) (node (node (lf 1187979) (lf 7379535382582227583000) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 8486403096093294919738) (lf 3959873587) (lf 3959873587)) (node (lf 14967005383) (lf 1044949472826228758) (lf 14967005383) (lf 14967005383)) (lf 3162443)) (node (node (lf 12282175639) (lf 981884780365135912) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956091) (lf 1117002667207360584) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668560) (lf 936845485422542896) (lf 140752589668560) (lf 140752589668560)) (lf 1008889888475185176)) (node (node (lf 1843393) (lf 837764097147093036) (lf 1843393) (lf 1843393)) (node (lf 117111747289221) (lf 828753600028393480) (lf 117111747289221) (lf 117111747289221)) (lf 16577781943) (lf 954863185621057590))) (node (node (node (lf 1105927) (lf 1117019160485757030) (lf 1105927) (lf 1105927)) (node (lf 846773498580123812) (lf 126452293746740) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 8191246158425383026700) (lf 14027448519) (lf 14027448519)) (lf 3408169)) (node (node (lf 1140957193) (lf 8043681219631762702360) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 8486511182484352008250) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1044931881579446308) (lf 66526426865737) (lf 66526426865737)) (lf 3342687)) (node (node (lf 12416393353) (lf 1116998268757737512) (lf 12416393353) (lf 12416393353)) (node (lf 864796144299262110) (lf 9150566961834990714964) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108608413863) (lf 127556906319946) (lf 128108608413863) (lf 128108608413863)) (lf 123154362794024)) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 855785093397463048) (lf 44535120453701) (lf 44535120453701)) (lf 2097340) (lf 918836583665713163)))) (node (node (node (node (lf 155655) (lf 981890277923356683) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 954863182198259764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 127552476348424) (lf 128107132035209) (lf 128107132035209)) (lf 3383707)) (node (node (lf 900803497552822404) (lf 6715389545532692463640) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452199) (lf 8486403093894271664182) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 891794095985967124) (lf 123709085556881) (lf 123709085556881)) (lf 3506485)) (node (node (lf 10134659219) (lf 1116976278928293912) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897432) (lf 9150539929242110165056) (lf 105565532897432) (lf 105565532897432)) (node (lf 745549) (lf 127555698212902) (lf 745549) (lf 745549)) (lf 3506553)) (node (node (lf 1548437) (lf 1117012562409111592) (lf 1548437) (lf 1548437)) (node (lf 17248559289) (lf 6272523563778688778248) (lf 17248559289) (lf 17248559289)) (node (lf 8523735143) (lf 127556637098054) (lf 8523735143) (lf 8523735143)) (lf 1008900883591462956))) (node (node (node (lf 1335431) (lf 109960223506504) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 1035933474257109044) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698504387) (lf 1044916486805815308) (lf 14698504387) (lf 14698504387)) (lf 3260687)) (node (node (lf 11611021453) (lf 981868287690702872) (lf 11611021453) (lf 11611021453)) (node (lf 91880723694654925561987088) (lf 1008906380545622070) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 792716003695263766) (lf 14698569923) (lf 14698569923)) (lf 3547567)) (node (node (lf 14295441557) (lf 109955995041832) (lf 14295441557) (lf 14295441557)) (node (lf 855787295844221082) (lf 918844283602698312) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070879) (lf 936849889374634032) (lf 14967070879) (lf 14967070879)) (lf 83572212170776)) (node (node (lf 14966579355) (lf 7379517379178834346028) (lf 14966579355) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 7674521149379438624776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16510501042) (lf 123154362794036))) (node (node (node (lf 4630618117) (lf 1117012562409111563) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 1008922871206674484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 828755799320117260) (lf 1695823) (lf 1695823)) (lf 3244315)) (node (node (lf 1695889) (lf 8264979098121896673304) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 8043699252721969889338) (lf 12550824099) (lf 12550824099)) (node (lf 14966907031) (lf 909828290133966874) (lf 14966907031) (lf 14966907031)) (lf 3178833)) (node (node (lf 1253401) (lf 900822184887795752) (lf 1253401) (lf 1253401)) (node (lf 96111964126363120197550110) (lf 9150539935839179931724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15570862244) (lf 882809992917844030) (lf 15570862244) (lf 15570862244)) (lf 1116976279800709144)) (node (node (lf 1008911880251703440) (lf 8265006130714777223212) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1630279) (lf 747672310840082440) (lf 1630279) (lf 1630279)) (lf 25233924214) (lf 1008906381149601846))) (node (node (node (lf 581639) (lf 126453166358630) (lf 581639) (lf 581639)) (node (lf 846773498580074636) (lf 7822257256844736544822) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1044917586854330388) (lf 14966972619) (lf 14966972619)) (lf 3162411)) (node (node (lf 5435957257) (lf 900803496814116888) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 1035930177333149754) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 7674737337554715590692) (lf 53332287234073) (lf 53332287234073)) (lf 3424615)) (node (node (lf 10404224882845061103626) (lf 981894675969933352) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926223028272) (lf 1008922873220038740) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805189808295) (lf 15570763864) (lf 135805189808295) (lf 135805189808295)) (lf 126453166161960)) (node (node (lf 10773096719422698307588) (lf 8265096202707324796972) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453641) (lf 101164197281800) (lf 44535120453641) (lf 44535120453641)) (lf 1720444884563509310) (lf 981886979388424203)))) (node (node (node (node (lf 548875) (lf 1035933476472012864) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 100064014286900) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 3260681)) (node (node (lf 221195) (lf 7822194189957278826520) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 8043699250522946633782) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 936830092259754004) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522871)) (node (node (lf 12013723795) (lf 864785690750451752) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261784) (lf 9150566950839874437184) (lf 136352328261784) (lf 136352328261784)) (node (lf 1567305452923551820) (lf 7674728331454972461094) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3416479)) (node (node (lf 2080595991) (lf 123153758814248) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1044912088490803208) (lf 5033730115) (lf 5033730115)) (node (lf 131407076245678) (lf 1071971067906162768) (lf 131407076245678) (lf 131407076245678)) (lf 1116987274916986924))) (node (node (node (lf 1597579) (lf 1117004865827602443) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 981894675969933364) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 6493929530858903093260) (lf 44535388921869) (lf 44535388921869)) (lf 3195157)) (node (node (lf 13758734477) (lf 83571339853848) (lf 13758734477) (lf 13758734477)) (node (lf 105564995961004) (lf 7527136375461634375738) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972254741) (lf 936849887629803542) (lf 48933972254741) (lf 48933972254741)) (lf 3342661)) (node (node (lf 1237015) (lf 123151745187880) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 8265123239698251857992) (lf 12953559227) (lf 12953559227)) (node (lf 6510338129) (lf 855780692129726512) (lf 6510338129) (lf 6510338129)) (lf 837753097467133963)) (node (node (lf 1302681) (lf 9150404810258172526636) (lf 1302681) (lf 1302681)) (node (lf 13758931139) (lf 6272631650169745866760) (lf 13758931139) (lf 13758931139)) (lf 8121147447) (lf 136348502523956))) (node (node (node (lf 10000343173) (lf 119856096591962) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511147) (lf 1008926169741606964) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 792710506137124876) (lf 7449747535) (lf 7449747535)) (lf 3195173)) (node (node (lf 1302663) (lf 7379562404179991855128) (lf 1302663) (lf 1302663)) (node (lf 169328347856916) (lf 8043735281518988918842) (lf 169328347856916) (lf 169328347856916)) (node (lf 122059885166742) (lf 828753601907441700) (lf 122059885166742) (lf 122059885166742)) (lf 3391829)) (node (node (lf 48929945329673) (lf 1008908577555300392) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405471) (lf 981896877409255500) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808136231) (lf 127556101013566) (lf 61029808136231) (lf 61029808136231)) (lf 100059182333963)) (node (node (lf 2886000675) (lf 7527172396562072010796) (lf 2886000675) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 765686709349597192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 136905775456441) (lf 1035927976698888203))) (node (node (node (lf 1630343) (lf 83566373699608) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 9150422830154240180278) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7674593213570546450452) (lf 16040845519) (lf 16040845519)) (lf 3309867)) (node (node (lf 11879456909) (lf 918817895323631640) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 8265042170506912530496) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 828759099599880230) (lf 1794139) (lf 1794139)) (lf 3375473)) (node (node (lf 14698143899) (lf 954875276826345512) (lf 14698143899) (lf 14698143899)) (node (lf 12953575613) (lf 8486511200076538052698) (lf 12953575613) (lf 12953575613)) (node (lf 1108016365720617126) (lf 7674737351848366751806) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 8456044555)) (node (node (lf 1368103) (lf 8265123224305089069100) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 855758701897170952) (lf 48933166948361) (lf 48933166948361)) (lf 141303889002688) (lf 1035930175722176523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105561572507659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508168) (lf 1008908577555300404) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12175256455500754599946) (lf 828743704692031500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3195149)) (node (node (lf 1269899) (lf 9150359763266782461976) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 8265096208204882935862) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 6272631657866327261206) (lf 1728595) (lf 1728595)) (lf 3473723)) (node (node (lf 7748434236364146507923) (lf 981879282806915112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 9150620994035402981440) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357932668928030) (lf 936839987864404006) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3441023)) (node (node (lf 6375596055) (lf 918828887084269612) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 7305577260705321746440) (lf 14161584323) (lf 14161584323)) (lf 202317522141232) (lf 102258474123275))) (node (node (node (lf 7158066364012550996100) (lf 1035944469373550603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 109959619084340) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (lf 3211543)) (node (node (lf 253963) (lf 7822239225953552613400) (lf 253963) (lf 253963)) (node (lf 105564995944592) (lf 8486367067296275890234) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295908548) (lf 891795195497594902) (lf 14295908548) (lf 14295908548)) (lf 3260743)) (node (node (lf 10256632912558071889926) (lf 864791188308672552) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1581245) (lf 8486511190180933402696) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 7674737344151785357360) (lf 141302345490641) (lf 141302345490641)) (lf 900803497418096664)) (node (node (lf 1581209) (lf 7822257251347178405932) (lf 1581209) (lf 1581209)) (node (lf 14295834821) (lf 7674584199774221926408) (lf 14295834821) (lf 14295834821)) (lf 16712130791) (lf 837769590141796363))) (node (node (node (lf 13221601413) (lf 1117015860944044043) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 1035951066443415604) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 7453340366678639755276) (lf 6375989319) (lf 6375989319)) (lf 3227943)) (node (node (lf 1695903) (lf 8486367048604578218008) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 954865384040333370) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 765702102512386084) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3162463)) (node (node (lf 10268893321) (lf 918839882200645672) (lf 10268893321) (lf 10268893321)) (node (lf 105015911309471) (lf 9150621000632472748108) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726957799) (lf 107764488273988) (lf 135805726957799) (lf 135805726957799)) (lf 109960491499560)) (node (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 13893165251) (lf 7674638242969750470664) (lf 13893165251) (lf 13893165251)) (lf 140754200477880) (lf 100064618856502))) (node (node (node (lf 79790579942186610048679940) (lf 900803493189976088) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468971) (lf 8265006136212335362102) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1044931880505704468) (lf 6510223433) (lf 6510223433)) (lf 3457325)) (node (node (lf 14026940553) (lf 9150539907251877609496) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 7822338327135587500096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 8781442903887011250214) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 120409073901723) (lf 112158642372648) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575601) (lf 1035947769519194202) (lf 12953575601) (lf 12953575601)) (node (lf 16712016073) (lf 127556100227134) (lf 16712016073) (lf 16712016073)) (lf 864785690750451723)) (node (node (lf 88859811084653856798556166) (lf 9150593961442522431532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 7453376393276635529224) (lf 128106595147973) (lf 128106595147973)) (lf 3252619) (lf 102263037575179))))) (node (node (node (node (node (lf 155653) (lf 954868683179196480) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 864791188308672564) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 936823495189987336) (lf 128107132035269) (lf 128107132035269)) (lf 3482023)) (node (node (lf 684626317392527492) (lf 1035911484024356888) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 1044939577087213588) (lf 123709085573321) (lf 123709085573321)) (lf 3391797)) (node (node (lf 1543675923) (lf 9150593950447406153752) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 8043735284817523802176) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410617757850) (lf 936849888703545382) (lf 120410617757850) (lf 120410617757850)) (lf 3424633)) (node (node (lf 1548443) (lf 116556688949288) (lf 1548443) (lf 1548443)) (node (lf 12953559217) (lf 1117019159881777254) (lf 12953559217) (lf 12953559217)) (node (lf 1654954) (lf 1044946177512521798) (lf 1654954) (lf 1654954)) (lf 954857684640038923))) (node (node (node (lf 1597573) (lf 1035937872303685643) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833034) (lf 954868679756480564) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698520779) (lf 7674512144379207122956) (lf 14698520779) (lf 14698520779)) (lf 3162383)) (node (node (lf 9887797105876965343236) (lf 900803493190074392) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 9150566945342316298294) (lf 3288702993) (lf 3288702993)) (node (lf 1794259) (lf 6494019608349008805910) (lf 1794259) (lf 1794259)) (lf 3440961)) (node (node (lf 10268876947) (lf 100059182432296) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276699) (lf 8265060189303468556360) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 855785096081817648) (lf 15101321423) (lf 15101321423)) (lf 100064618266635)) (node (node (lf 1826975) (lf 94566456131628) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 828744803935240200) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 116553870114827))) (node (node (node (lf 4630585349) (lf 116556688949259) (lf 4630585349) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 1117004865827602484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114362968260748) (lf 7305658327697637818380) (lf 114362968260748) (lf 114362968260748)) (lf 3490073)) (node (node (lf 1187975) (lf 7527109335172172431384) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 9150485882748046737466) (lf 12550856883) (lf 12550856883)) (node (lf 14967005335) (lf 999881586957287446) (lf 14967005335) (lf 14967005335)) (lf 3195211)) (node (node (lf 12282159251) (lf 1008906378532012072) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 8043735291414593568844) (lf 69823350956087) (lf 69823350956087)) (node (lf 15637979301) (lf 127555160703024) (lf 15637979301) (lf 15637979301)) (lf 1035911486239457304)) (node (node (lf 12953264273) (lf 7379562415175108132908) (lf 12953264273) (lf 12953264273)) (node (lf 13758931077) (lf 7231871349203642138632) (lf 13758931077) (lf 13758931077)) (lf 2023607) (lf 954863185889493046))) (node (node (node (lf 73735) (lf 1117019159478976523) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 7084387493895012302902) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 1044943974596919308) (lf 14966989007) (lf 14966989007)) (lf 3424553)) (node (node (lf 3288473613) (lf 8265042148516679974936) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 9150593969139103825978) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 855785095276511268) (lf 48933972287513) (lf 48933972287513)) (lf 3490145)) (node (node (lf 828746454143238280) (lf 105561572507688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864796144030826654) (lf 981901275455766612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941383) (lf 114361558040656) (lf 135805726941383) (lf 135805726941383)) (lf 123151745089547)) (node (node (lf 29140078338083) (lf 8265060173910305767468) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 882806691161735176) (lf 48933166964805) (lf 48933166964805)) (lf 69826438225983) (lf 918836587893719098)))) (node (node (node (node (lf 548871) (lf 981890281211904064) (lf 548871) (lf 548871)) (node (lf 1035927981531652230) (lf 981884780365135924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 936859236700815496) (lf 1071931485487562760) (lf 936859236700815496) (lf 936859236700815496)) (lf 3178761)) (node (node (lf 900803498022609030) (lf 6862963498122637312024) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226795) (lf 9150485880549023481910) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 8191246162823429537812) (lf 123709085524113) (lf 123709085524113)) (lf 3522869)) (node (node (lf 12013707411) (lf 94561490010152) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 954868682575216704) (lf 136352328261814) (lf 136352328261814)) (node (lf 794709) (lf 1071957877524906022) (lf 794709) (lf 794709)) (lf 3539321)) (node (node (lf 1548429) (lf 119855223881768) (lf 1548429) (lf 1548429)) (node (lf 17248559281) (lf 6493884492663606050824) (lf 17248559281) (lf 17248559281)) (node (lf 13503584176538181550126) (lf 1044957172628963398) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008900880973791243))) (node (node (node (lf 1597575) (lf 109959619084299) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 105561572507700) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 8781316788803793485836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3293455)) (node (node (lf 13758505101) (lf 1008889885857579032) (lf 13758505101) (lf 13758505101)) (node (lf 106114751783085) (lf 1035927978309894198) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1044931880639922198) (lf 14698569875) (lf 14698569875)) (lf 3178821)) (node (node (lf 117108257235077) (lf 112155286732840) (lf 117108257235077) (lf 117108257235077)) (node (lf 855787295844155546) (lf 8265096218100487585864) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1008928926708908190) (lf 101166881636400) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 774702701744422923)) (node (node (lf 12819095703) (lf 7822239236948668891180) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 675614716802023432) (lf 117111478853827) (lf 117111478853827)) (lf 2023543) (lf 123154631229492))) (node (node (node (lf 2483200005) (lf 1117012563684425818) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 1035944469373550644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 765688908372852748) (lf 5436465227) (lf 5436465227)) (lf 3277083)) (node (node (lf 1302667) (lf 8486340027006813945880) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 8265060181606887161914) (lf 12550824083) (lf 12550824083)) (node (lf 16577716375) (lf 127555698114586) (lf 16577716375) (lf 16577716375)) (lf 3211601)) (node (node (lf 13745439023113) (lf 918836583665713192) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608588390430) (lf 954875279644983372) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1605796) (lf 891817192172601406) (lf 1605796) (lf 1605796)) (lf 83571944439832)) (node (node (lf 1335331) (lf 8486367059599694495788) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1044926382142177288) (lf 56630151028807) (lf 56630151028807)) (lf 206716307161176) (lf 1008906378532012043))) (node (node (node (lf 1122439) (lf 136348502573176) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 8043618185729653817398) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1044919785877618708) (lf 16040714443) (lf 16040714443)) (lf 3195179)) (node (node (lf 5436219409) (lf 8043699234030272217112) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 1116994970625966138) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 891802892078989348) (lf 66526963769369) (lf 66526963769369)) (lf 3457383)) (node (node (lf 10404368998033136959498) (lf 1008916274136809512) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 21475369022) (lf 9150621005030519259220) (lf 21475369022) (lf 21475369022)) (node (lf 1108016365787996358) (lf 130854232637528) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 136348502523944)) (node (node (lf 11611185315) (lf 8486457131592242069548) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 127555697967112) (lf 48933166964745) (lf 48933166964745)) (lf 17249018081) (lf 981886982677020730)))) (node (node (node (node (lf 286739) (lf 1116998269764829248) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 900822184887795764) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 6124985642184786214924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3293449)) (node (node (lf 352267) (lf 8043555118842196099096) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8265060179407863906358) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1044949472692011028) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3359035)) (node (node (lf 14161207443) (lf 900814488306286632) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 981890280339488832) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7674737338654227218470) (lf 1826911) (lf 1826911)) (lf 3359103)) (node (node (lf 4228112411) (lf 819749693805723692) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 6493920521460625080328) (lf 5033746499) (lf 5033746499)) (node (lf 7449747505) (lf 1071984268622544976) (lf 7449747505) (lf 7449747505)) (lf 94566456066059))) (node (node (node (lf 1335443) (lf 981901276328181844) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 1008916274136809524) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 7305586270103599759372) (lf 42336231399437) (lf 42336231399437)) (lf 3227925)) (node (node (lf 7527046280383705464964) (lf 6863008534118911098904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 7822284280641524072506) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704818709) (lf 101165136805910) (lf 5704818709) (lf 5704818709)) (lf 3162439)) (node (node (lf 30238650343447) (lf 126450682724392) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 8486484168583169130568) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 1044939578966261808) (lf 53332690018385) (lf 53332690018385)) (lf 837753102903230488)) (node (node (lf 1581215) (lf 819749698637578284) (lf 1581215) (lf 1581215)) (node (lf 14295802051) (lf 6493992579054663139336) (lf 14295802051) (lf 14295802051)) (lf 8523800679) (lf 136347495333899))) (node (node (node (lf 11074084997) (lf 1035951068658057312) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1035947767908483124) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 855785093665898508) (lf 5302214727) (lf 5302214727)) (lf 3309861)) (node (node (lf 1433735) (lf 7527136356769936703512) (lf 1433735) (lf 1433735)) (node (lf 169328347742228) (lf 8265096210403906191418) (lf 169328347742228) (lf 169328347742228)) (node (lf 135254830104726) (lf 7305658340891777351716) (lf 135254830104726) (lf 135254830104726)) (lf 3277145)) (node (node (lf 1261056275853246472) (lf 1116994970222805032) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691372719) (lf 8486511192379956658252) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219142) (lf 1071961177267748926) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 102258474024971)) (node (node (lf 11208532131) (lf 7822320301741961707564) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 828759097586614280) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 141303956185273) (lf 1035927979182309430))) (node (node (node (lf 1122313) (lf 819738698689347608) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 7379562420672666271798) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1044928581970771988) (lf 1712209) (lf 1712209)) (lf 3375405)) (node (node (lf 14026940557) (lf 8043735262827291246616) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 8486403099391829803072) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107521051) (lf 7305703377987562766374) (lf 6107521051) (lf 6107521051)) (lf 3408241)) (node (node (lf 12550627475) (lf 981896874993221672) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 9150593986731289870426) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016103) (lf 891817185730150462) (lf 16712016103) (lf 16712016103)) (lf 94561490010123)) (node (node (lf 56628003282983) (lf 9150566939844758159404) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852041) (lf 7305793433487435923464) (lf 48933703852041) (lf 48933703852041)) (lf 3187075) (lf 1116994971229945914)))) (node (node (node (node (lf 1106053) (lf 918844284206678088) (lf 1106053) (lf 1106053)) (node (lf 1333091880732491784) (lf 1035930175722176564) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410416455883) (lf 7010429357724455305228) (lf 120410416455883) (lf 120410416455883)) (lf 3244301)) (node (node (lf 1400971) (lf 774702707247513624) (lf 1400971) (lf 1400971)) (node (lf 4362477615) (lf 9150539923744552026166) (lf 4362477615) (lf 4362477615)) (node (lf 1745107) (lf 6493992586751244533782) (lf 1745107) (lf 1745107)) (lf 3309887)) (node (node (lf 1220629) (lf 1008900880973791272) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 1035933475868033088) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913288357382577569822) (lf 127554489614374) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473791)) (node (node (lf 6375858207) (lf 954857684640104492) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 7674512142180183867400) (lf 13624729795) (lf 13624729795)) (lf 24696717360) (lf 105557411659787))) (node (node (node (lf 1089541) (lf 1117009264881107028) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 954875276826345524) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 6272631652368769122316) (lf 112713566560397) (lf 112713566560397)) (lf 3227927)) (node (node (lf 647199) (lf 8043600154838469885976) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 9150449853951027707962) (lf 1466419) (lf 1466419)) (node (lf 14295908500) (lf 1044943975268007958) (lf 14295908500) (lf 14295908500)) (lf 3293511)) (node (node (lf 10256632915856673923078) (lf 900819985864507432) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1548461) (lf 9150593976835685220424) (lf 1548461) (lf 1548461)) (node (lf 15101321425) (lf 891809489148756016) (lf 15101321425) (lf 15101321425)) (lf 900803497686532120)) (node (node (lf 1843353) (lf 8043618180232095678508) (lf 1843353) (lf 1843353)) (node (lf 117111478853765) (lf 738665111585325064) (lf 117111478853765) (lf 117111478853765)) (lf 2040055) (lf 864791193073483830))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1117015860944044084) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 7453376395475658784780) (lf 7449731143) (lf 7449731143)) (lf 3260711)) (node (node (lf 1695919) (lf 9150449835259330035736) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 8265123232001670463546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 828759099465662500) (lf 53332287332425) (lf 53332287332425)) (lf 3211615)) (node (node (lf 12416393367) (lf 954868679756480552) (lf 12416393367) (lf 12416393367)) (node (lf 7084410014100092207262) (lf 1117004866230616140) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407277777095) (lf 936857586492899398) (lf 131407277777095) (lf 131407277777095)) (lf 112155286634507)) (node (node (lf 12013854883) (lf 9150485875051465343020) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 792708307113869320) (lf 15503777987) (lf 15503777987)) (lf 136905708339384) (lf 100064014286859))) (node (node (node (lf 79791760533807327459983364) (lf 918817891967893528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 8486367065097252634678) (lf 4228243495) (lf 4228243495)) (node (lf 5436416017) (lf 891813891221798932) (lf 5436416017) (lf 5436416017)) (lf 3522861)) (node (node (lf 1450129) (lf 954846692342661144) (lf 1450129) (lf 1450129)) (node (lf 9076626847213796245654) (lf 8043699256020504772672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 855785095410728998) (lf 120410684874907) (lf 120410684874907)) (lf 3539313)) (node (node (lf 120409073868947) (lf 981901273039798312) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744817) (lf 1117012562812010586) (lf 141300197744817) (lf 141300197744817)) (node (lf 136355080093896) (lf 7674737355146901635140) (lf 136355080093896) (lf 136355080093896)) (lf 900814492534374444)) (node (node (lf 88859811120685952419553286) (lf 1008900882987483180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514274869385) (lf 7674737322161552801800) (lf 110514274869385) (lf 110514274869385)) (lf 3260675) (lf 900825487650652224))))) (node (node (node (node (node (lf 286725) (lf 954868679756480523) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 900819985864507444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 1044949471886704648) (lf 114912455598217) (lf 114912455598217)) (lf 3514795)) (node (node (lf 7379382255801213173892) (lf 1116976278524985368) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 8043681236124437119030) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 7674728321559367811092) (lf 123709085556937) (lf 123709085556937)) (lf 3424565)) (node (node (lf 1812111379) (lf 9150620972045170425880) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297241) (lf 8265096213702441074752) (lf 136901614297241) (lf 136901614297241)) (node (lf 794715) (lf 101166210547750) (lf 794715) (lf 794715)) (lf 3449251)) (node (node (lf 10403094669) (lf 1008926169741606952) (lf 10403094669) (lf 10403094669)) (node (lf 12953526449) (lf 5460866824533992112136) (lf 12953526449) (lf 12953526449)) (node (lf 15973564586) (lf 936857580050448454) (lf 15973564586) (lf 15973564586)) (lf 981879282806915083))) (node (node (node (lf 1138823) (lf 1117002667811340360) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 981890277923356724) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198019) (lf 666609716570521612) (lf 13893198019) (lf 13893198019)) (lf 3211535)) (node (node (lf 81000834017446539126980612) (lf 918817891967991832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477609) (lf 981884782781349942) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 1044928582104989718) (lf 1728707) (lf 1728707)) (lf 3473729)) (node (node (lf 117108257235091) (lf 102258474123304) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911211163) (lf 8486421118188385828936) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 882806693846089776) (lf 15101321375) (lf 15101321375)) (lf 126452897726475)) (node (node (lf 10671579287) (lf 6863008545114027376684) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 7010438362724686807048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023603) (lf 119852807651339))) (node (node (node (lf 1409392645) (lf 116557561708628) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 112158642372660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713499443340) (lf 1044926382410612748) (lf 112713499443340) (lf 112713499443340)) (lf 3162395)) (node (node (lf 1302673) (lf 7822257240352062128152) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 900822188511789114) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 1044957169407737878) (lf 14161600663) (lf 14161600663)) (lf 3244363)) (node (node (lf 12282224791) (lf 100064014286888) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 8265096220299510841420) (lf 69823350956063) (lf 69823350956063)) (node (lf 1900740) (lf 1071953475720118320) (lf 1900740) (lf 1900740)) (lf 1035911484024225803)) (node (node (lf 15100747921) (lf 7822284272944942678060) (lf 15100747921) (lf 15100747921)) (node (lf 14295801989) (lf 7305658325498614562824) (lf 14295801989) (lf 14295801989)) (lf 2039929) (lf 981884780365135883))) (node (node (node (lf 188423) (lf 126452897923174) (lf 188423) (lf 188423)) (node (lf 846773498580123788) (lf 7379535399074901999670) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 828744804740546580) (lf 16040730831) (lf 16040730831)) (lf 3457321)) (node (node (lf 5435957261) (lf 8486403077401597247512) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 1008908579568877626) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 101166076330020) (lf 66526426865689) (lf 66526426865689)) (lf 3514795)) (node (node (lf 1269787) (lf 918844280247222312) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 8486511196778003169364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805726941351) (lf 127557308973136) (lf 135805726941351) (lf 135805726941351)) (lf 126452897726504)) (node (node (lf 29140078370853) (lf 9150503889449974857772) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 891813890416492552) (lf 40136939708425) (lf 40136939708425)) (lf 1720444884563640414) (lf 954865381221548043)))) (node (node (node (node (lf 155659) (lf 1008911878707740736) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1008906378532012084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 5534689831825006821388) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3211529)) (node (node (lf 1138699) (lf 7084324427007554584600) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 900819989488533558) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 1044943975133790228) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3359031)) (node (node (lf 14161191059) (lf 819749693805658152) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 8265123235300205346880) (lf 136351858475160) (lf 136351858475160)) (node (lf 794701) (lf 1044939578295173158) (lf 794701) (lf 794701)) (lf 3187075)) (node (node (lf 103364428988556) (lf 1035951066443415592) (lf 103364428988556) (lf 103364428988556)) (node (lf 1597507) (lf 7305541231908302716936) (lf 1597507) (lf 1597507)) (node (lf 16040911055) (lf 1044949476315889738) (lf 16040911055) (lf 16040911055)) (lf 1035922479140667403))) (node (node (node (lf 1204363) (lf 1035940071326973963) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 918844280247222324) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 6051207673089068548108) (lf 1679437) (lf 1679437)) (lf 3326223)) (node (node (lf 11610988677) (lf 1035911484024455192) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766673) (lf 1116992771602710582) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 8781442895090918227990) (lf 1744981) (lf 1744981)) (lf 3195205)) (node (node (lf 14295408773) (lf 116553870114856) (lf 14295408773) (lf 14295408773)) (node (lf 846779546229620890) (lf 9150539933640156676168) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 127555698294832) (lf 1843297) (lf 1843297)) (lf 83572212269080)) (node (node (lf 14966579351) (lf 8043600165833586163756) (lf 14966579351) (lf 14966579351)) (node (lf 13490495683) (lf 7305604282303086018568) (lf 13490495683) (lf 13490495683)) (lf 8523817079) (lf 126450682724363))) (node (node (node (lf 4630683653) (lf 119855828156506) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 1117009263874179124) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 828759097855049740) (lf 5436465223) (lf 5436465223)) (lf 3293467)) (node (node (lf 1433739) (lf 9150422813661565763608) (lf 1433739) (lf 1433739)) (node (lf 837769598262853778) (lf 9150503897146556252218) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577519767) (lf 1044943975536443418) (lf 16577519767) (lf 16577519767)) (lf 3244369)) (node (node (lf 48929945346069) (lf 954865381221548072) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405495) (lf 8265123241897275113548) (lf 106115691405495) (lf 106115691405495)) (node (lf 15570862244) (lf 936853188446388286) (lf 15570862244) (lf 15570862244)) (lf 3489988619)) (node (node (lf 2617548835) (lf 9150449846254446313516) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 6494019600652427411464) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 25233924184) (lf 1008906381418037302))) (node (node (node (lf 1237127) (lf 136347898544139) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 8264979114614571089974) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7674584206371291693076) (lf 14966972615) (lf 14966972615)) (lf 3244331)) (node (node (lf 9731940489) (lf 8486421091800106762264) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 7527172407557188288576) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 936838888352776228) (lf 66526426767385) (lf 66526426767385)) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 1117002666804314152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 1035944470984310868) (lf 21475369008) (lf 21475369008)) (node (lf 1108016365787996326) (lf 127558248497246) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 136347495235595)) (node (node (lf 11611185285) (lf 9150539918246993887276) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 7305766411889671651336) (lf 48933703852101) (lf 48933703852101)) (lf 17249018049) (lf 1008908580172857402)))) (node (node (node (node (lf 548883) (lf 1116998268757737483) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 918836583665713204) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175202411205714526218) (lf 6272559594774731063308) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3326217)) (node (node (lf 614411) (lf 8264916047727113371672) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 9150503894947532996662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 999880487445659668) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391803)) (node (node (lf 12013756563) (lf 918828887084204072) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 9150593972437638709312) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 891803991590617126) (lf 69825498701915) (lf 69825498701915)) (lf 3383707)) (node (node (lf 6375596059) (lf 864785690750517292) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 828743704423596040) (lf 13356277955) (lf 13356277955)) (node (lf 24696963152) (lf 130857453863000) (lf 24696963152) (lf 24696963152)) (lf 100064618266676))) (node (node (node (lf 1597587) (lf 1008922873824018516) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 1035937872303685684) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1044917586317459468) (lf 44535388872717) (lf 44535388872717)) (lf 3326229)) (node (node (lf 253969) (lf 7084369463003828371480) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 8043645209526441345082) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544182333624451366932) (lf 855766398478565398) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211591)) (node (node (lf 84022336846697872777953286) (lf 8456142888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548475) (lf 9150566955237920948296) (lf 1548475) (lf 1548475)) (node (lf 6510288977) (lf 7305793455477668479024) (lf 6510288977) (lf 6510288977)) (lf 864774700399067160)) (node (node (lf 1843359) (lf 7084387488397454164012) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 828752500516749320) (lf 117111747322053) (lf 117111747322053)) (lf 8523800631) (lf 8456142859))) (node (node (node (lf 13221568645) (lf 1035951066443415563) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 1117012562409111604) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 101164465717260) (lf 6375989323) (lf 6375989323)) (lf 3162407)) (node (node (lf 1695879) (lf 7822284261949826400280) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 8486457139288823463994) (lf 1499191) (lf 1499191)) (node (lf 135254024700054) (lf 747687704002871332) (lf 135254024700054) (lf 135254024700054)) (lf 3342681)) (node (node (lf 10268893333) (lf 102263037575208) (lf 10268893333) (lf 10268893333)) (node (lf 106115691372703) (lf 9150593979034708475980) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219110) (lf 891820490707484740) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 105557411561483)) (node (node (lf 11476967587) (lf 8043681230626878980140) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 7231916385199915925512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140754200477928) (lf 1116992772206690358))) (node (node (node (lf 40134926016521) (lf 837753097467265048) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154468903) (lf 7822284278442500816950) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 828759098391920660) (lf 5436448841) (lf 5436448841)) (lf 3391789)) (node (node (lf 1187977) (lf 8265096191712208519192) (lf 1187977) (lf 1187977)) (node (lf 7010591510958326464662) (lf 9150485886046581620800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 792724799788285990) (lf 52232909840411) (lf 52232909840411)) (lf 3441009)) (node (node (lf 14698111123) (lf 1008918473160097832) (lf 14698111123) (lf 14698111123)) (node (lf 12953575609) (lf 1008926171754922074) (lf 12953575609) (lf 12953575609)) (node (lf 15638257865) (lf 936853182003937342) (lf 15638257865) (lf 15638257865)) (lf 819749693805658123)) (node (node (lf 56628540153895) (lf 981879285223211052) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095304) (lf 7674728314962298044424) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3195139) (lf 1116994970222805003)))) (node (node (node (node (lf 1138821) (lf 954873081225707592) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 102263037575220) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 7231790286609372577804) (lf 13893214411) (lf 13893214411)) (lf 3260685)) (node (node (lf 1663115) (lf 819738698689445912) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 954863185017077814) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 7305649325995941199894) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 46732801155093) (lf 1035922479140667432) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 1116998269160849472) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 792726998811541546) (lf 15101321435) (lf 15101321435)) (lf 3539327)) (node (node (lf 1302683) (lf 981879282806980652) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 666607517547266056) (lf 14161600707) (lf 14161600707)) (lf 974931) (lf 109960223064116))) (node (node (node (lf 872488965) (lf 1117009263874179083) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 981896874993221684) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 738667310608580620) (lf 114912724033677) (lf 114912724033677)) (lf 3277079)) (node (node (lf 647215) (lf 819738703521300504) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 7822320309438543102010) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 1044946174291296278) (lf 117112082825364) (lf 117112082825364)) (lf 3342663)) (node (node (lf 10256632915856606773254) (lf 918834384642424872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1008916276150272072) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1044943977012838448) (lf 17248821471) (lf 17248821471)) (lf 954846692946640920)) (node (node (lf 1581201) (lf 8264979109117012951084) (lf 1581201) (lf 1581201)) (node (lf 13490495621) (lf 1044925282630533128) (lf 13490495621) (lf 13490495621)) (lf 16712130743) (lf 864791188308672523))) (node (node (node (lf 13221666949) (lf 123154363039840) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 123153758814260) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 7674737324360576057356) (lf 7449862223) (lf 7449862223)) (lf 3309863)) (node (node (lf 7600842271574581133446) (lf 864774699795087384) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 9150566947541339553850) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 7305703376888051138596) (lf 66526963769429) (lf 66526963769429)) (lf 3277151)) (node (node (lf 101715094462601) (lf 981890277923356712) (lf 101715094462601) (lf 101715094462601)) (node (lf 864796144299327662) (lf 8265123246295321624660) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407277777063) (lf 108863999901766) (lf 131407277777063) (lf 131407277777063)) (lf 116553870016523)) (node (node (lf 12013887651) (lf 900814491930394668) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 1044931879700398088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140754200363192) (lf 864793387331960843))) (node (node (node (lf 79791760605864921497911300) (lf 954846689523728408) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 9150449851752004452406) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 101165002588180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211569)) (node (node (lf 1712273) (lf 8486484142194890063896) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651826838) (lf 8265060184905422045248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 882806693175001126) (lf 122060489244874) (lf 122060489244874)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 1008922871206674472) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248559295) (lf 9150621011627589025888) (lf 17248559295) (lf 17248559295)) (node (lf 16040681643) (lf 891820484265033796) (lf 16040681643) (lf 16040681643)) (lf 900814492802809900)) (node (node (lf 88859811120685952352403462) (lf 9150620983040286703660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 891787498916200456) (lf 128107132035271) (lf 128107132035271)) (lf 3318163) (lf 900825487919087680))))))
set_option maxRecDepth 524288 in
private def p30009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36e602b8db89dd701b402a80889dd318ac0604ee780aa374a772c10108c6037a771c1011dc3119406f4eb38292008473d408582b2021231ec289057118a603280c100ca18a437f863d1d6604da76fc91312220d0c4914edd812a394a35cc0c10c521bfc35c8eb89db71ad43064ed98dfa3b5e35586a906dd3b5608481931ca53b4e21784929da30e5420d4ecf88e6136a0fec1fd018138ae13b8e2a9d9b1adc362c7110d893b2e04e828301bd189603280c10c4a1c3c306807f000e38b2764c0c10c4a18a438786ff0c1a1ae403e8009079d3b1e038828501bd3b161f8847e9d87032c06e82b49d830b6432f4ebf85b2394a75ec03f014d3aee06582b89d6f3adc0604eb980ca0fac1ea4eb78c52184403f462f8c5e030228ec5e50a393ad606380d905693ace16b82068bf701942fd4e5f8c4a0302716ce2d03f539461a189389c6f0194109804300f51a063088680869b064406380d90bca0d341b482b88cbf019472886e10cbe07e400a80071c6d394603286150c82397a0fece5103f93ac606380d90571192e72c864a9c7f006c0608e3f0bed19ce37086728d631bfc3584eaf83ae099a35fc69f0d7d180630080c09d5b016412c8eab83ae07c2313c6270181390618b80c11c8205aa754c0f3056139360ea8e4c9d4f019407180a300fa3a96308861c84430c5c1104e2380e2388a751c09504413a8610c86670e111a1638986849d3f0a7c1b74e9d81fa0e1c7474e9b86860daa74cc6a90b9e1aac38646978e261a5a338c6ef0ce13a5e07e82b89d2b1b4434f86229d2719cc37086209d2303cc12e82b09d1f0a1415c4e8d8e0a1a92745c059031d3a26296846f09ad3a1e34486678df6199a742c2c105a61a34355870d06c1388e1428e229d070a9c1b547058e0e1c12316c62d01813a0670a82d28da71c4c3694e7f85820b4a350c2c106351a561b586a10d2939f616082d09c2f06a41b3471785860d2418d47158e2e1c5470b46338c661c443074e7b81ee056c0424e7988ce037a73bc06f035a0b9c0a4466d8446030471f866c8cd71c3c3354e758e1a172a739c1d30aa607fa32dc6ff0cb5184637f86109cdb01a410a8e6c8273019c09c4e5380ce394a738c7170d2939be1688e159c2a172a6f1c0531bc539b6020807a8d0b1a14168461b8e22186a731c09500d2074c73182230cb2395e388866c9ca3395c32d465780d2398a300c6250e1e18622ffc6bf0182180431745f58cae197c2fa85ff0c1a1af47284e6b8c5203022fdc0c10c4a18a42fa85fb0c1a1ae4728ce5100fd39a637f86b89ccf14b42684e658cbe1b8435e4e6383a607ea730c39507ad397e03d8005026d374602a8dd08cff028c155861b0e2219fa72ec09f1cb7118406f4e559caa030272cc6ff0c79395e37f86289cab18ac6ef81369ca7030431485fb0c7a04fa728c00907a118e638786389c9f052c0424e2980f60304714860c9c9b0a4403882e5040d392e377864c9c6738cc32b4e49832604da723c70f0cad391603680848c931c4432446b58e1e1ad2721c0c10c5217ec35c83ce9c83192471fc7110c4d38f61bd83629c77030431485fb0c7a04e271cc10b029118fe31f86ef0cb938de09b807b1c6b18e4719c70f0c1938c638886329c5f17fc32f4e2d8cbe03042ff862c9c57074c0fc4e298e1e1892713c0c701920d9a712c0710522388e0ea8206811701b404546f98e3a1664302c6050df138462d78e110bd13886012803903e136fe02b8dbe82ff026c0bf4da98b5e36a21b0c5af0b950d7e1b080d906bd1a4e1db84ba8c131824349460b8d2a182c38085ca9bff37fc34a4e1f83ba16aa70ec5790bad384670887149c37050c17e4e19815a112270bc5af0bd537f66fe86949c2b1c0c709c7130d09180e38286030d4a0daa708c60b0e021732707c5bf0bde0c142ed4e0d8b5e1732705cdd900751a8630586a09c1316dc2f542dd86da0b74703c6a10d1f1c5c3474e0583ee346a701c49d1c0304ac25e46878d0e0db430186a49bff1c5c3414645857e0b4a303c6070c8937f638b87009bf7180c34882dc9bf31c1c3434df7851a08e26fac2a906dd12662f385970e2a1c5c379448f891e032c24c4df3804200dc1e44df183b2075c197425783ae095c11c4def8996130c08d4ded80da03e404244d9873a13622efc5ed0bbd37ae19a832e9bd316f42ee4de78672178a6f2c0730b820f7a6f1c06d01ee0584043400180120014000844f07d20f3c09c8de18d76377e377863e9bbb0f7c2b085aa9bb7034406b803a9bb307642d54dd78b7a175a6eac47301bd374e07b806d02c6021236dc70f0db53746036840b0111373e29e8465092d373603680f90111372e036840901110ade07e82b69b9303f41c382b89b8f0a242c944d9813e11a421644d389b216942694dc58a82178a29dc53b0bc5370e2f885e29b6f027c1cc8db69b83118c03983f9072e0f7a6dac4631b6936fe03680fb080e02226dec1a50a7a11942964dbb80da118c20083de9b7301b407d8407010d36de21c8461085936d620084969b6716cc27685cc9b630cf42f14daf8676178a6d6c1db04711236242848d01bd36ae2d785730b1236a62e585e90e02369e38b87149b4b16cc2e644a38942128c01d4da38b9a16841684da1854616726cfc2c306820c626cec1db0516083a6cdc2a3048d366623b847b16ad) (ReplayFast.packedGroup 6 0x1d1a7e5c3c10a993f062128f7a904b1f4c424849f023a1ebc412882f0a1e215c7e087f302f23f2628f8500904b1ebc09587470fa6212424f811d104a1c0c7098e7f1f8f1fcc0bc8fab884a14123e9c11d0a161424417883b02561d1c3d788250e06384c7d582d3057e1f4c7e2c49d1f8717142d5482590d216bc2e684ef0d2620927e0cf931f7f1a646fc8e7e9f7b08bc6f54fbb8a2a14027c9c093012a3e4a7d5c2bd1f553ee621284fe9f6f17140a184d49f6b05e42804e0d9c1a21a27d9c28d06c53ec638185cc9f5f141c424850d10763eb624f84ba9f4f3e9c1694fab85a61eba7d4c12f097d3e9e2d085cc9f4b05e47d1c4a50a013e8619a85e29f3f3a341b64f9d838206dc06f4f9b8546092a18fc0930122025418f4f99845e160a18fc5e3067a0cdc3d7878f0fe60b0418f869b0cf61da612681e70ed13e5e19b87f29f2b08bc1944f938f5e3e46160831e86430b0c1a483209c2f0a341938e169f1f01a435e8e691c5e39ac00881fa9f1b025c22c86c29f17026407880de9f1300840f84f878c361ada7c2c3d11db601fa770c1a501fe3b8237dc0670df6378409f4f839db601f277ac1111de914a62948f81894a13fa7bfc0f91b97015c6e54f7d83320b6409b4f7b894a147c27f4f7981ce012c21b80a69eef06841bd81ca9eeb040415a45658aca16aa12fc25f0bc53dce7b78658873f0e7c2d54f718d7e0f3a720c09504f239027b7ce57044d3db614383751ebd3dae78283c88c9b074c3264f699ed20e161c683850bc53da60c68dc505720aec06e80b309293d9e23183de9ecb127425d4f63850e3d8607e837b056138ce0e78e371c6607e27afc10105713d761fd83de9eb701bc0d680de87030e042f14f59807e0fc421b8f5780fa3d5675280a49ea706bc0a44e079c0e0daa7a2c36306ca0cdc7a24f5185120ad2315c06f0c553d3e21780a49e9b0dec7a5c2871d2d3d2613d8e6a9e8f0c5c13c86470cd63d1c00a82269e8f0c5c0ca816a9e8b0b141974f4386ea0a1c15c4f4186a6037a771c28703623b8a6eac1b11ba91a4e24e86929e7f0e441e74f3d80c20f2279dc4731e4d375614a8dd49e73191c0b64f3785820c6279ac43701493cce16b835c8c4308fc3104f318c723c32797c2d11c261a8c1b5401b8272377c00d4f2d88c61242732c0f11cc9098613085e286f30de42f14f298d8618bc30686bf1e513cae1fa80809e5301fc00483ce9e4f0a542c94f258966048a791cdf103e1192e09c864b02d93c8676286309e3f00ac0f84e2d81d208fc7164f1d83a6391c33581f9044e0b5c18a835c9e37184403f4f1988e20e5c1ef4f1780aa391278ac39107a13c4e1bb830a9e2306b4787c10b02913c360c9810902713c2e14a83629e130c541b4835c8c43088c339862101453c1e354836c9e0b0e6c2d54eed832e1b0a772c5d506193b4614a83649d8b18e409c416181ee05840298e449d7b09c4108867f81ca0124121867e9d4f186c0514e738cba377c09f4e659b8a125a731c5c5060139862e282f885ff396409f42f785ee169c17f4e5f9cca0f42716c03f01453776084813e8c5301c4314467f812219fa389c0691c5907f603481fc8e2301cc6ee45f580d617d2326c2790c99088604a82208e1f03ac7624707812e3b4228ec45f0a391bfe0358e728df7115c73046f181223a9a377c0731dc91bb60488ebc8dd709dc73146e780ba07c203fc06500fd01ee032807a80fb019403e408180ca02020b5c09302d507e603481f8814f024405340a9812202a2111c095044505b6049816c82df024c0b743d380d60f4a1e8c06b07a1028e04880a2882f025c20b43cf80d60f3a1ebc06b07ad0f5603583d483ff01a40ff41fb80d207ea09fc067027d04ee033813a827b019c09e413780ce04da20ac0970829106604b8418814b02440524227812a089a20dc0970835089604a8224810b01bc04246e582ba3bb2371c7070dd51a4638386908ccb1c1c33246778e2619da2fcc6ff0bf118d637f86348d871c3c72f46ab8e1e1b0a354c6ab0d511a36355868c8cfb1aac33e46698d5619a2370c6e70dc91b0637386c08d3f1bec37645138d3e144a36fc69f0de11b6634f86e28daf1a7c36b46d18d3e1b42359c69f0d65195637086548dab1bbc36f46af8dde1b522fbc7110bed194e38886ae8bfb1c4432945138db2144a00dc5fd003517e62fc801a8bef17dc00d4e2b80d238aa724c10900ce3922781c0ef00a2391273dc06d1cf538762dd8e1c9e0316f42ed4df7813a37da12bc09d04ad3bfe0308dca9b6b03ec6da4dcf81fe373a216c09f085902d604c80b4840f01c4103420f80e2083a105c071041508260388208841b01c41064239813a08e26d6c09d1b590f7e03983de829301bc0a4408780da021a046c06d0119022603680889b9b01546e64dd181f637426cec0711b393bf603780511cf53bee03781a102ba052271cc1a100de055c71c4ef98be6178a77bc6890cf71bec33d4e6d81d239b277ac06f0342056c0a44eb380de06840ad8eb28c9b02540ca83170c9a05aa6f3c5f11bcd393e02880ef00da393a326c64d044d3bce2968671894a1412326c6710c993bc607f84928d3b1b8434e46c98d3e1b226f6c0551bd9021602980848c8f1c3c3234eef84d203cc15c4eed80e2068417481488c57068406f40c1818218ac37786df0a31)) (q (ReplayFast.packedGroup 6 0x1cc86f50db88f6436c86e50df892e361a86ec3e101ae031403984971b11436e1f6847b07c2035c06290d9892e364286bce1305a935661f38d58a1ab0f848494df1893a37c2869c5af0bcd43462128580a19f02cc22445ff8bfe0f5a20ac39508291a163428702a19b43245f350cb8032001c7c250c987d60fc46ab50c78c1a1ad41e74f879f0e02922ecc5bf060a1762797c2bf1e5d4316153836ea18701cc038806d178e430666a821719e942fe039807100da0fa41fa8bc68f7b0a9c3de50bd8422084c5ee4d9381a601cc0378cc11b0e0b642a98d771da2364a859c0d701a601cc03790b2a1770cfc18050b980e601bc85bc49d09ad42d62a982110ecd42ce26b84a50a5942c632983a6a15f3fbc06b80d300e601bc29685bd094a135a739ce7303fd42b6014801d026142ae06980c521530cec0e550a79b4e42962c585e6a1470d1470490a186d6427e354871e97bf08445ef509d9c260b4a84dc0d5018a0ae284cc2150426337284bc01907ad1ca610a8728a12b01cc0388570a127035c0628496a123184c35d83eb079e002403e508f8afe15b2846c2710e2517d62fa81faa1170e441f283cea113073c843c27f03f5421625d81309e3711fc78d86cea107014407780868d631ac436350819bb60f7a83fc47107bd41f62b1901ea0f7163c2b65079887a41de1cc842c9f1b041c0b6464f9c3e081a0b5c317047e193c0b58005002a3e32327c64f1c9619cc30f8221000e028a83ac3370bc541ce27b816e9f1b09bc7c64ddd83263772838c067033618b2837c27703fd41b60cc813e883b1074294506b81de0222834c3c700ba1532833c5431fde12326ebc3331bad419603882090062037a831c3330bc54186029808aa0bf171426a505d8b42172a82dc1a31fc541662128446a0af08a42c150558b8a1342829c41f0889413619e80b304cd32a61d783bf0075217604f809d0b09210614c85988fd30f642b845d98bde17623e2c7c50fd2070c3f847ed995233cc16c8d248fd3143428387e920821fb23e2c1c30f8a4134420885d2082141c42648418f8a413442e850d108141462bb8546a09b40f48154db388ee165a3e7c09f0136140a3e2c7c50f9d20d66d385e88f9f070c3e785b303860cec04c809b031e04743d68e151cfd1f163e288350376410404c809b0676063c08e85070e821ea48268db2906b1434283902f1069413e2c98586a09b1c0c7098e7ea0970b4c737c68d0e1a17323e4c2bf1cdd1f1628687c90f8941261a48da8a07b410c81e50478e06384c73e50458e0a172a821c33b10751f2682085070f91410604f809b207f127c282503d83760c3a81dc01f207300c40f850378572099281ac6050b2d40ce1339031819e030c15c4dfb9bf61c6a304c6090e1940be04f809b0ce140b601f807d1d4a1bb216ec5b305860d0416e502b8b7a17bc2ed50298516076c1045027850a407a812c05b0169408e0a1849d0976135426b846f1eb940860ef85aaa03f07541044fc7867a3f1a766c455072a0f5c766841a87370e6c24e857707913d761cb8f5ca03b03f41c382b0a03711641ca855307ad40662a983d4a02f025c22b86c2a02b09f40ce8e6aa027054409e451b8a6a146a808c5b50bd1403e07e900d8346037a805c0fd2013069406f50079ab60fc46b2500585060ad2801c463092540060eb82389e2f03dc78b4fff98b2011c6404da386da1a8c3528e130e0a368a38ac7150e013fbe0378fee9ffb10cc2188c1e9fe33fc41884ffb8b323fe630287089fe316f40d18ff09f073e0c1e74ff7984e05446074ff1839617b47f84cab829a054c6554ff58bda3fce2de8ff18616176a7f7c07309a53fb607f80f118493fae01f843301493fa627b84149f1b08fc7c64fe780ba04c27c6c0a31d263a8a006c45904f6039c21980a50c3219ac35584170832003400c8f8d02d2089a7f2c61b01493d3e071803f0a7a3d3c2484f25809e3c927f1c09d051a037a7f0c3f3096613c2319c3f3096618cc03e4fdf820a042460846338c66048a7eecea70c1d38ee0338e3a9fb7018401d4fd98b8616aa7ebc26f03a208f41114fd581ba032c104802301111e3e234878e9fa706a4193828d06b93f461938df69f5f0cfc10f8328857703cc05a42b3857603241594f939bf21a926ebc34f058a0ca2432c4731b8d215e2c585989093162c23d8498907717bc2f1482f8bda375a3d7c57b1bad1da614683648e4f0c242ed431f8e4e219418f85ed0ed11e3e1ce83de8ed3215c7d78769078220ea3b4c72710ca024404a882f0a1e215c2f687af1b621e3c42486750ed1212639388650bda39c47c985e2907720ec424850d10ad3f1e07a80b49ef7016c21e83990791212639388650bda0c7a393c7271092215c2868f7a90931c9c4248fc7105d212639388491ef71d1c41d48498a12212421285091ef621227cbc49f097d3e4e7c98f969f9f0d0c18e4fcd812202547cd4fc78a161444424883b1f63127c25e4e0d82f2063a6f8c3c1097d21a62e282fa904b0eec26047f38be2150a3e9c5490a8e01841cd83c88e8f127425e47278fa62124412883b0e8e21a424d84ad09561c9c3818e0c8e4f0474393808f0d2e1b4c7c984b70fe60e9419b81790a9a01746f8803a90d31d1c412883b0a2220bc3e9884910d216bc7d886971f263f1a3a3c8251076143442b84e7037a) (ReplayFast.packedGroup 6 0x1c940388bcb00c609f416c81991caa30d6076838117b91c9604880931722060c5d8472180e201b45e58063070e0ddc5ee8bf304e203b416c81991caa1c8418187249737052c5d080d3018a2e6c0e590ab0716178a5e8c5a50b520c025cdcba117360e0e1c5838297370f84248806d09362e6c6028bd1171f2e3c2f14bd1889e01c40368bcb020a03540698063005606340c2833d066e2e445d882390122039c0c98bd304ee390476a8f3317e52e867488c868f07041409c44918f0601cc24883e121722e6e639909289231e0c24d811d07c201cc037802d003a0e046c08491195634f41fa8d3b1a7e31140398e6518a2038c0388cf5085e2e6c3078e370a8a337a5cdc0e300823f92248c3e11b02126c3c1807301d230d40a68b9b09223994637821504e215145d08e3305ae06342f1838b1dc92e76016801d17a20f22248c07307c2035c062801d19122e742488fc71b892e6e61a814d01d204741f080d7018a01cc038806317362e746328ca31a3236141388e6d0c1a183c30d8f4f193e3632651c02d003a318e21c8db718bb3ec41e44b9b986a05341c0804107c201cc5cd8c6f042a39b430785fd0a8a2e8462e8c5f07ea318262ec1cf048607aa5cdc11d005a00745cd8c458e8e0f225cdcc450a8a2e6a622c439085e0534074804100f61834307861b0a8a311413880a51b9e01cc0318c6318ba327e0cd9016986b03a4020807307c201c40378ca3197608541fa8153197201ec65e860f0c36399461a8e6f085e029c1218545193d399606b801d1cca10fc7e34d818f0601cc7488d809e3f0a8c1b74e9198e643526c0cd8107ea0fcc6be4d819afe0fc46c34c89973a10fc6c04c01831a178a5e8c4af02452e6e5cd807321862ebe1098cde9753007478f478380e601b424d8be70f062ffa5c7c53f1fdd1e0e1f08783095e00b400e807300da12cc5fa83c9085e138c26e806f1752053c082811d01aa2f445c7804718022ebc0c78193067a04e431d861b014a039480e4c01830a178c86f807300da300429f8bfba15e21625e8c3e1005a00741e4807100e601b45e3806f17523dec21f8bfb17fa025c226838117b209c40768e3b032632223c1c06d00e601bc5d4814f023a43bc5e88b8f0f0632260c18bae8f07047487783e100da01cc0378ba9029e04140c981390c7638c45e88b8f023a048c027804d17ea2ee4036807301aa00b400e818d0bc60e2c7488bd90e8e32241e480b30f052f46036807300de2ea40828bd1175e064c79090ea97a3011c036807300de2ea40828071178e0354069802902fe048c31886350c7218747be813917de02dc19380a317a208ec11f901da03a2f62877c07300de3ec4269851f215e43b641b84e9107943ae0238122a1d30b5c09e50e78b82136a872c243014d0e2628c86d90c850e0684d83890701438e2c58345202143862d485a709b5355e8708be707e6355a870c3ed07ca2f9224dc49b21bf14547f750db81d2085413886c31c761834002807aa1b317c41c1c3830bc5321e0398c87217342e41f690bf87d6359285ccd5f211b0fd46ae4c0780da423485c83e9180d36066c083f31b1542361f6908ca17301b4605508d87d63642811c1d30e25195e13b86569cdf035c06284929c2b084c7194cd58b8a408a644c2a3100931165cd80e900e601c466a8c450086090c3768ea500f52e6e14c82152185126e24d8b9b1fde14fc6444c978e2a0d82644c18b0bc5321e039806d17ce2fac1f48be898e714f47f74bdf84224232369ce150c8917ae0bc859f858a0caa25bce6f1cfd126e64b8c8717be42bc42c83e101ae0314036883709c6322424d8bf907c6436a24dc07117be42bc42c883709c601b46448bcb00de2eb403983a50b9e1c0c38086d31b4e12dc24d859f09ae217c2e28c730bd532265ef90af10b220dc2718c8707c2035c06283eb1912436406b80c500e2151424b8d1b1927324c6774c8987ce0fac1f080d7018a125c6c14c8797be42bc42c83e101ae0314039806d190e322441b84e317fe35fc1f890de99133d94643cbdf190e325c23a90af10b201cc036883709c632246374c8797be035c06283e1092e321a64cc5a105a5325e5ef90af10b242e43d5885f0b8a0d843e58703191b384c3224c8780e601c40368d15190e2ff2644cbff190f2e742a28c93174131be03980711a2e42fc68a4ba199da0fd46754b9d9b120fd46c54b9b973a01cc0368b9b174232241fa8c8a974301cc5ce8c8d0a7a43525cecb9d07da32645ce8bdf07c22e8484983e707d631bc6434c7385b21f2a637cc730a8a31ba639c07118e6324e109876297432e741f683eb192e14f46494b9d80da2e8487083e121262e72870c06d0a7a2e765cf83e91739429e35d8e691bbe39ac007813897bf14bc853847b07c2035c062807300da2f7c24b8bfca1b7125c6024bdfa14e0f8406b80c5092e436a385cbdf17991b06360870aa1b711ec85780d701aa01c40368bc9180a13a487088630aa6164c60450a788f6429c1f690db0dc3173c38586e10a71437613e8ec09b2707ec16b8d92a1b7429c1f683e721b611ec1f090af01ae031403884971a36360c2a28cef04261db2853d0af21c6437427484dd10c620f485c87b310da16b42e287d70c8a429c34150dd88f60f8486e50e388f60f8485790dd21c313a426e883d0b8242e286ec0d7018a))) (q (q (ReplayFast.packedGroup 6 0xcaa8cec50f0a0e28fa8cdc32b065a02748ca5199813602741965197818603340e5519585960b3401d519388f636828c8c18f01e2072a8c7c50f0a0e2a4a8c6c2a306d545de8bb89f2a3170b2c2d551898d26125a8c3c5750bb9461685085e8a3071c2481ac477206946060f382d0a2ff3fec1b05017823a405a8bec58b0b2d2d7e87d834521412d1e5af850b168d37c608e8df0a2f72a842858a94a2f337640f851778a1627928bac1e7225d45ce1e084baa1ab127486a517187823d92865d0cb0b9d45be19f8602a2db45b4285850716ad45b65ba850f16a145ae5528b13068a2df28b4ca410a16294a8b1c5a522c5459e05883c3089145968b28aff0a162c3a8b2c5070a1e2bf28b1c2030ae545861628fc4a2bf0474322515d858a0d64194515b823a3ec28acc49f22af018402e84bea2ab2d942858b4ca2a70b142df85aaa2a32a642838a9aa29f27a428389eaa29b079c12346038c06172a8a5c2c5066145261a28f2ea28f0a641b75145823e44628a1c5090a222d4a8a0c5090a1a294a89fc5090a2214345a7513d8a1214345bb513b8b7e0c1417c5139858a0bf62e182fca26f129482a513589fa16aa6d2c0a1049d1a163428da4a26717041ec84d0a26316c42e5512f857e0b426c9c3371b2544b6199883aa2570ccc162834f065544a603187c0a24f0a641315125867e0daa891c1e305a14486783871ea23f0b141ad83288d0b0afc342511d8b8216aa65dccbb09a5446e2dd8572a233432c2e6511781b60d927d4c3c31f51445619c883aa0e70d04839511380c620aa413c063104d444603187fca21f0d14839510d83520d8a885c0fb011144260b38f90a20f00dc0128130a20b141c58351038912037a880c11f05a543fe2f685e2a1fb050c26950fb8b6e0d142f450f98366037a87bc5c10ae543d62718b389bff37fc79b4dfd86860d846fe8f36a1e7075c2a450f1a14a40ae815871aa1df0ee482850ed81fe125a875c13309a543962ba8546a14b16d485250d58b7a134274cce9906dd432e86b8702a18700ec16690c1895216aa85ccf9306dd401e8038beaa16b0abc13550ab9f2237fc73e47158e2a1732849cda7202142461dc854ca10f018422450739f3e3692837c3c520d707bc2a6502b8e0a0d827f8c5b7068a3fc2808c58b202140760cf80dea0330f14224501783c60b523cfc0630f3d40562de85aaa01f0a0c15c50038b7a17ca40fc063103d3fc60fb87289fbb137426f8a389e3703ac78d416b84e605aa310c0e50c4139060ca8e409f8f03ac8484f8380d2405228dc4510a351bee0cd86fa9eef03f47bb4f7d820e43aa7acc04921c93d3e0cb90729e6b117480c4f2181ce3cd2772c10120053b56143900e9d93039c7ac422184f20882748c4550e0d14760ce851c8dff09ec37f46f1807e1bc25d8c1ab176139de1448dc89cdf0d147044e6d83623b42376c0e30dd939962f68f009c7f01448354e37861240aa6d6c28b1b5938ce2a985f49b4705e42814d9382f2360628085a9065d34ee04980951f2134662398cf5851e037a603c179180d337e2ba85d6998b07541034cc1858a0be265dd0551c7132e6142820c99573b2400180131f05328e0ea820a873f0e7c7b34c9f885a1612649c59d1ff2173a644c0e90be9321e2d482fc98e70ddc7f845f5a19617d2637c473036214b2632c1d320dd31462e1856c986b03e415c4bdf807e2f7a604c1cf04fa07e2603c49f0a01300e2ae907e97bf038c7ee807a975f430410a8bae976311ac27d852c975b044473b4bab884616025d0c025073242125cec5c10ad92e6e0ea820e971f08bc13147298b1617a438d86910dc60b6c2d185568e4b0fbc21b804b01ce113c1c8908b0d6e39a432986cf074e138423f4721812604240c98e3e8dd339a41e7449b80ae102404344918aa6421a031c06f07c2126c24880630dd20fb41f58cc1212601bc031849109361ba41f683eb1982437c29e8cc48dd301bc036811d175a0fa43928baa8dc3073c5ef4539823a1d1a1c0c2d71fa5018e24d849100e2018c1f683e707d6053429c86e1180e346c6c183810392426c6a180e91cda0854138860d1c8e15146778e33039e364a1c0c49100c60fac1f686e109362e8437483811a851ba60388d1b029a1ca2370cc730a73437c24886e117f6018c1f6849b029a0fac0828ba100e242bc29c86e90d52435468d8721102a0e046a18e6d0c1a18e47be836c8e4301c468d83871a8608543b646e187c2035c062849700c612441f583e707da01cc0378c071b06134c28a86e100e2346c2a28c9280c7126c08e80630e42124403183e507d201b45c78bf7180e126c0a78ba117362e74038806d1792035c06a8545177615d46e4859317b642d46044b9d837a1d225cdc0630936053c08e84e30e8e06f439f4b8f8936018c08e872598e61c863a390af21da1374271885880c72e6c5d0849109360f840368e91180a0f8c2278bf918a21c845c78725020a01b403181371caa18ec0488097000638c45c88c03087a2e725c7c06d18691c96036872503262ec40c28b8e8e43034c16b8ba1093604145cd806d1d223014248844f0e4203540388bcb05b20d945f9472597421244748806d180a126c0828b9b089e1c843928071179611ec857880f10b20e043d5876317ba08446d14c5180e201b45e580d504e237245ee472580da) (ReplayFast.packedGroup 6 0x986130854903da078c2a380610b0a0e641be846d013e1624016833d0ba248fc2f185f31cce164c7938d2301aa0a4c01d810302ee140428a85bd0b560af4164864d05a21a2434186051b4e179c29b85968bcf343c2f390a51551343e5558ae716322e044c983411a1d399e2dd8591212a16ac01d810d022e063c28081a51f15348e1be833d0b0a09842a3854900c207b42e885e30be60e6491f842508da027c2c980d5007605dc28085150b7a16ac08682c91f62475c6914d0f83ee343a691ca5f1266283c5148cd1854e428a326cd7b19a234743268d228ba30e6423690f508590986733837d067a151413090e51df109862c2846d0b2607bc0f6837d0b0a11b404f833d01aa036414482610856178c01d85f3095a15ec2e88c031e8316ac08984d684c30cf4133904d0b0a00b4216852d006e0e841308585209a136482a4d81a1261a0a3fec343202109860f682cf0b5616f42f9826086fb1614236809f1cce07b40f7924506fa1ff46c085c30b223d026c0c547073211b4216923f1b011ff62c2846d1cce00b42c485452492164c82887fca48f01bc069836305ed1ff619e90ff0ffa209c04f8f9c8ffb027c7ce806310561ff492387e0a49f0a9c3ac524d895a1402925c527028e136a924c58508da0cf42f18e67248a0df40f781ed01aa492c92450d7a1ae1bd2924c42d09b20e84924524b813e10ac01d8fc982ee12b47e451b58b960d848da52498a7e4152923c3431b51491682682892487070415c4e67867a09a413180ab0c790df6016833d0bc643fc2c2846d013e07b40f7837d0a8e0e64216923f1ccd49061a08f2ea47f11b404f85a5095a00ec06a90950b25399e73385910b823d0684a8f9c86fb11b404f837d08563d042d284ad007601c403980d500c6164c2bb882710561f043f083491b553d06215846d013e399c2c8855b0b560b3c0148f9c9ccf11b46c0c09f0b26035401d81771f910df62a2846d09b210b401b83a1059e16ac2ad85930afa03241be4a0383ee280a1bec541081a06f4722402d867a08bc2c1837d005a05e46c0832d052a06c47a2402d805a0df411785830b0a11b491f842d07420e647a084d9067a178c92085f30b4e43942c980d91ccd00b691f802d045e16142c1846d085a0e641d0833d21fe12ec5b1523f86fa08bc2c190f5a1ea4132016c37d045e160c01690f585123a5a5d8d0f516c900b611785830b0a11b4216833d176200b404f923f04cd490619e8deb065205c4768523fa47e060c196523f852a3e727a0c22f067a0b147ec8f2706512ec62e3837d0be63e821bec22f0b061614236809f247e0df42d38de724823d046f3822f0b0a160c236923f06fa169c2d4833d013e1364216802d06a20cb45d884d09e83379c11785850b0611b491f837d0b4e027c19e80b320de41342118269232a371c84a85770a8a125c224435186a23d02920d23f067a05e46c0832d216637521bec09f067a37ac194817102f20d4406f802d085a41d41be904ca47f0cf405582af04cd455648184e51671450e8a19154a47b22a42778a30a47748ec27184e7112148ee4ea84ef112548e62e0856ea46f135c7a984d08efb018c3be523582f21412919c24317bd48c6480850b11e148be06480c706c948b62848511152548ae2858972a453170c2b74b038b5e2c0a913c34506d5489628f8fa4a44706f463952218546461290fd09f0bd12d8e5b185090a162d2a5b1cb630a222d42241c48b0906037a7d7cfaf06d548761d884baa43705e419547158b5e1c524bec50d12f9486619b81791f4a14ac3b452178cee1a8a90ace9508fd484e3558618a423087c1234835906a1bca89ec9f30a1227aa5b5d13d16d5483e4bb850b130d440615f9100a41b1aa478f514f8a1a453a905c3070bb548268fb859c9db33b642ce520785463684902d1f706d5480e1b682d39f260b4a900c1f70aad47fe01180350261440e2409102a07f05e481f519182f246428fec0f701193a2674484d4a3f7151c03081f0a3f313ac59751f78c0a1a9a8fac2a7192547ce15389c4a3e30a8c150895ea3df0a842cc51ed894e16aa8f5c2a1192547a671886b6a3cf294c286850714914796153891aa3c7472c8f0c05b031d477e0f3898ca3bb32a42a351db8a0e14345b24769865e1da419551d9854616625accb6b0a222d62554c5b71551475e286850f14794756525851114812d5e8ea8b56a05740ac86951d58a1a143c5a54b5796d214445ab51d383ce262a8e8c293040d473e1ec8410a39b0f645ce4a5394a6292a8e5c18f01e202d289fc1431cc52d1e011803907912d1689f8b470a1e141c5a251c99642143c59651c1a38246b28e3c4df09c6139c47251c592de079c4ee51c38a1214345505019816240628dbc5b70bd146a68db91a8a38313842728b3ca37f2dac2748b30a37b0a848bf514d854245328ddc2a1048d1ca62db872894a7142452951b98be641d28dbc50d0a122dd28d8d1b1160d46d62d88a62a35346a45b451b3853e0daa7eecfdd1472297426e8a4e9fbb46cc7ee84e9146146ce51a84e3149546c62748af0a35f14342848b0ea35b241447484dd11f51cee031873a804f026c013919aa357465419451a98a0e2d8a8d3c0ff1c3146962d785b30b622ab28d1c4e9114946862778a34a33b46748b44da59b4a11228cfc4790b2d464619b91910346)) (q (ReplayFast.packedGroup 6 0x422a42cc44f2115215604e828b01bd210e22a8395079d20de1f984351ead18ce020863286e70dfc1b985e2900b066c09f47cb8f961a8a3ebcd0705b235423e1c0e900fd1e2e309807c8e6f323438c45cd8b7a07d42e687d709da137c3c587c3100a380c39b47c383ea17343eb84ed09be17147f78515106e1f0c41cc345224239ba3e1c7c31c061cc241bd2451c061d323ebc78b1042169c06b80d310da3fbc28a852d0b8a48643eb87f51cde427c93645cd8f16173441090af01aa034c2e287d710da0d941a2830d1aa120862de88148b9b437c2d685cd0e02369c3c585c11042204c852881890431714069878b0b5a17343808da70b4e035c039806f104220dc3ed84d3068614b490c87b8906f035c069807300de39bc1a087f909a6486429648219f3e173240ec179101f0cdc19547ef88ba073c96747cb8d2e1a8216dc2c305b51e2e2d2878b0976018c3e581f50782143c40e47cb81ae034c7f7852d07763eb23c5c1f50f1614340dd873e8f1707d43c58fef0a2a17042d684ed0b9a1c046d3850d10724294421478b8b7a07d4286883c8ec714340fa47439ff2172a0fac1f50ec5166e161834105b507d62cd8063104207d42bb874283eb42bc42c859b03ea16242d385c30f96217c8248da9237a1fbc19f878b0f570cd47ca4743a12a166e0fa80d701aa164a0facbfb03ea4b4c42a885f0b62172c3808da70e06384c031882100e201bc2c59011067e46f42cd83490f960bdc18187ab0e8639fc73e811f03c620dc1dd854c8b371e2c7cc87ee83eb4b4c40782a7018a035415c88551a7e33ec0fa90af10b215f42d883e10b961c2438086051b4e352442f807300de01b4852858b202235046578be10b36066422d8151195533ee42a880f054e031406a82b900e233ec2c5885e9a930a9c0398d3d0aa6166269fc07300e2352469f855319f14b4e039807121ed3f1e2278fc6a5a302cc2234b8f866a2e3a7acc0e51eb13b961ff8ee4a41716fc2f6920a97430e845d0434d85020d3272ac0671ca93da607a8f689e3b09dc78e50a780ce429a66fc5bb19bd095e12b828f0b014b3e2a98e5f092119761f8804500f90abe32e861300f6001c0fd42ad855e0ab406f52cd9be6348a965c05f07914b2607f8e78a58f0a2480542d385a649b263fcc7f17d6053465a50b5815642d2962c05701153af62c18dad0ae5315e6968ce718ae3af468352c3a4fa0ad2960c34323094afe04c809f088d4af604d809f0a094aee0a284d715da135292fd25924bd4ae62d48868a56f16942d3811a9d13169c7444027866e026c04e80cd019e3d1401352b581de02d294bc3b50a8d2bf694b8afd0a222c120b5c0e502d54ace2e284d68acf159c2d552b1868622d2957c1b106c54ab627f85050a5206ac06f51c9a39214342888b24a557170c2b852a983da1522953c19f02fd4a96164817e955f2abc58f52a399fa084c5f152a1807605d48cd529fa176180a8f6c5c523d945be8b7913ea53b143c496481f903e018c26f8820a537061494cc51f1f454a5e28492958a162bea095c12b1f6149ae0f3926aa52714444965291876a128425f4acb95962b742858acc9597141c2878aca9f5312747d4528f843e3cda860c5c121814a3604d809d065d49e61a1926aa4ab474c52b4b59a4aa2d6266dc09f24f1314e0d8832a987f30fc68f8c530482338261fcc3f047a090c6264c3f987e08fc66d528b868a0d0c4d35289929a14444a749cb938e14344e552878a1e2bea942c2f9227e0c4a941d259250149360bb924ca50312947e1527f9de6140a93ec2830512160a92dc54924b649ee03085469e43012c79051fb83b247ea0d3c1a7022205227c4c0351f1149e61cc803a957f2afc56084e315a92afe26f8abea4ef137c4635275874210b2343c68705a149ce5f58d2d042a341a938d0b31fdd49be148820895db11bc1ef4aaf95da0d04557526d86860db2935d1b31f2639f2934c42b0b0135a66b485e51ad905ce0b98500996f32dc6414a7f8b8649642d54a7394e629fa933c34314cd4996020807ca133251c4ab834112c9399e0f390aa9ca347e4728893a976f399c5db909919a5498e0f38218957f13a455f51db83ce39f25b5d1db16d549860d884d2a4bf1714860525d93b2137c4ea525b8b0a3aac2a45259858e4962923c07101aa491a929c9dd13f613744f74e67a4a6399a130c2610b054966164803aa3f30d141a48948a383018c3ac51ad85260822596d1ad11c213b459651ad89ce137c47250db80d2436a53fcabd069229fa5b4d1c1235a47e45b4525782ee141292ac50d0a1e2d32929c21704222f0a928cbed1a5e492610a8d0aa48b210c43684df10bd48fe65491bf8b8a12a416485aa9df3128c01d8129097906ce0c781b302fd398e28a902a97072e0c77c91be98df050c7db84d3094e0f7a0d7cc6f0a5a06bc7314e1b8b8a386a8d8cadb1cfa294287cc0b3088943d682a90a38b8a16a417c4b17a1462bdc58584dd162d428e8d884e309be2bca5c1cb4316e213745c14ef989c6137c59f4cb79df232da849c3430631411e1a088d09df305345f94e6799e642645ea4dff859e3c12655c0eb00d632aa691c05f0261343e55a834914ed29ce1a2834314e50436086810f0b552aa606580db039506e60dc90f88c9b068c1b145e7894e0e8a2e8ce7d068637fa1bed04706c1) (ReplayFast.packedGroup 6 0x4d5a9bec1cf03f208449bdcc1b1cee30629abc0f726ad4de60cc806705b239cc7358e530cb600540ff4e73801e0044739426584ca08f410b891485e7303c1798c1ca6cb074413b821303f53c262278451184213246144ea38292303a155c26f047a0aac7848ea29deb066c0cb8c0f18223bd49b28b86a6ef4d246ce93758abe30aa9b9cc2526e30ffc615536f983639346094c4580ae31129b6c4030ac63f541ef536b812a09e473553698426306c1748c149fb73c147ed53678332306c1748c0e8d0309b4137827104ea305c60a868118594d969a88c1901da085c021807f0c1a1ad49aa8c2d08da210c61153558b2a30629a9c0f71fda2e1c9a8821700864d626e9c37518351c862018c2a8bfb158c61541e99bda305413880f700d6372c6138c1f0722306c0b18ee71ba60234609803d0816073c1088c25089e03b442c87210d6e1af46088e570bfa38bc0fc82d705b230740f483771fa6305a6f6c6ff185a0a4c2af820900464d4a37fc5890dfe303c6f68c1926aa4d926f6d3551efe307c22e8c2721161af47178ded18264d9c142935ca6cf305413f8553039e07fc60d82d9070e3d2c60e536581ee023420593638b2a309237fc0f702b61bfc61293618816023237fcc2d01ee068472f8c191cf6007c37f935f81ba4d7674b935b870e306a37fc06d1d8e3b2c60a86ff182d4d66075807ea6af02349aac16318354d4e6e98c1aa6a30fa4613534f85d2306a9a6ccc518254d2e96a934985ca306a9a3c3fd2645408e04a9022a68b37446155343842208546158c13170e16546e88c24a683154c22e8e690cb60f4400c8490a67f03b413f821507d638ca99ecc0f099630a25d6cbad18353b066078ff71d814cee62f8c1aa563085c609528b9cd20f52911cc1b238f057c823cb8718e70fb46134c5f9df605740888c5f182230640cb8195185230741bb8c731cda3fb472fc5951859317e0d38c11032a307407e92231eed1bfe615904707c23dfc60f84030816308462f85530722397c37f504781f2360c04646ff8dfe0b5c7594d8382be306a66cc553072211741eb41e983a208f40f48ea317f33efc350432386460cf46fb455b8ab616aa5b4c3fb18052cb68d98f9323012bae5758bf907d6360a575c3e307ce301247bcb69165a471c27784e911ed2ab62748cd894fb29f45758341155929c653e8345068629c24dbce1f135226dc1a489d09c3f4a2c4da83411385132626184c91c3d3276557904711bd2abe95888be94e729cc5574c3394f60d2455c4c2f985e090411e8c32985f30bc11f8c9ca673133c2d5505f828e417a648d339192210d46125339886e10c46115337804a0f7a816c0e320594cd636693338d8a105a998d029204e09a2997ce3b214e4cb600b83ce99d333a4685821317d94ac695888b6a6570d0c1a28a6ea65314b493f80dea64f12cc1f288e0a4cf0d149335325953e2b6c1a08b0ca647015c044532181f2023298fc49d22394c763548e9aa6370c0c81e5319813e027404d83310b52141295fc3c1257d4c5e1dd8f64a4ff0344066809f013649fa98ac099013a17841344bb586664a325d9c09f013a161a169c2c105a52e36162928c97132ecc5da8b89047a2e325dac23f04822ed2827c0d1019e027c04e904e9bd715441eb4bcf813a026c199832c97672e2c5d98243179d05f601b822f059a3e642c28deb08da05f4216506b878e41aa989c1ed1f95487e1a1921f24d94c461a187cb24d94c3e14a8582a61b11b4793530b86ee39b2984c10502754c1e22783d48f9316cc3e452dfa5be01f2982c179225503d621d80f508c2124a981c52f09294c0635a86ac9f0f039c42184331f0d4bfe0cc8782a5fb03ac32e52fb8b860c02900c5b92401449e74392629b470d046cf836b043e449a66cccd909c6368a963c22b1bd533ae5dd83ed19d5497e23b859c9b4712ec47b4cf9a4be00ea671c473258d3366271849d11ed18262128da285b70d242d982db0c120d82629c47308d616020d5c1ab18a52efe252927485b707dc16d470b99b21c2c5df4cd999b208541098ce299b3336410b8cf8998f064c0cb8cc6a5f30a9c48c42aba5c2085c15552f7893a4bd62e2814309ad1ac61c984170d620ea295ac05125694bce24e8fb686331d1c02f84ba85870d241618318a26b44d419752c98b66172a58ec58b0b6a126255dc09d051e4b2253ecb1d15760d2453e4e3388ba38ca978c0e300fd4bbe2dc81f70b351a566cf83410d291d0e3a1859ca5c3010c97052ed842a0aba975c20d04120bac70f52e9821205b2973c5910466160a972d02104714b8e23590768d03076c2af820885571a0415552e1842e01ea96fc6130d5e13c296ec03f00f90c6e161831a98bf114c22e8c5e9bff00e401b8dfea5b71acc31152d9867a43fa96bc5750a914b560ed828b040d4b4e662805501923912922c0f70395486600980190e25428680882a72141437e1448ebb1b8d3fe6149820c86a30ccc280850508d60e641a8919a9f3f0f742b84f9588d610b27abc5a90b4e135236ec51902da192436e4eb7894612ea708c5891c2139be21584fe9cb712a426b4e3d80c2336a6fdc5ed0bad35262a98d60991309c46444d418b6e37ec7044d3f9dc2118c2684cfb833e026c07f8e5a995f068c71e4cab80ca3ada646ce1f04152fee2b18f5c97c3066c3c1485f88b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c841ef46e198be30841a680c90dc2304c3908eea98bf0d342a986e1182616549a28c2489231b5403481111822024c05f8e6b1cd218b47178c5f1842154c84b849098bf1b540888c11012602fc0ee80dd022a044c01b86250e0f0f843888c2a8c4b18946558551008a4d72328c651069a083436a80690222304404980bf1cd6132c6108c7326811b560ee80dd0192044460880bf005200bc05b8197032a30a460e8dd503d23b541488c2d170e306460a8215099630846398e3283bb00bc014819103ba037c7f686d5185a37b49aa46d583ba30ac08a81130ab6164a0eec1dd0a3a30b40f48b8701d21b267598c188a373db460d41dd8a3630740ee8c1b05ce317a0eec44b0196146c60e81dd182a01a40888c11012602fc3168e6b0c5e38bc73486c90daa30b4383846908c230846128553195e006424893431832374c15c4caf88964d441e847078222304404980bf0896077460a80690c5e1b242c086d5889611c4239846d184230a43838c228a37077460a80690222304404980bf032a146c28e86d5089611c4239846d0c5e30846148c230d921c1e27b87068dab146c08a81130daa156c61546d58b26146a28ec029005e0644070936901be119c612451b822230440ee8c15005200bc0c88c2d0a3603849b480df184a118c2328461184230a461184f720364e2428e451b985a0444608819503ba30540348093017e32bc3288ee91cd61b5473481410a36308466c8f35183e0f8496290468a3704446088195006e00a40178191099630a461385e50a3a146c27984f7184a308c7b3910309b132be2e08115022616aa328c1130222117c22e8c291bde30820eed34f03b915ae2b585aa83bb00d410340bf817e09b401a8207017e1944616828103b9194605f826d006a498205fcc1504fa30741388c19005e02fc0148ed4817f30541388c1904fa30741368caf04fe30b42368c2308e230841ca8473185209dc60b827d183a02fc0818315064e304427b8f4f0ca21b2420d4eb982963fdc60d82e71e251b660ce8c5f05ce307228cc3e10a6a11449b486d10db211fc2178c2b09b20fec2798c1f175a146236dc78f170e14d4228936918560fec60f865d175a183430b86db0da2146438784f3085e13625d6c07307c214d49b4819b032e06746078c11183a026c5d6865d0c2e1b4475c84691daa30641ec9392975b052c5d6539388d216547938c2ca723019429a845126d21b0c365870f1d7210bc26c84f301814cd60ed8582a65b114c23a8c2319223ae41c99334a2c70b1c8b18fd88ddf114c22e8459184a3084611809f0ddd3e0e22982811cd5061660e819d185203f40c24f4b80d2305c04a8c1d0c1a18443618f831852306c0c2cc1d0332303c0ca8c110222064462f815d070e0b8c0e581850652147c0bf4e49850639223e1c2150f853ae69b4847518463244226847e9cf30a2473c4e9d9d3a3054759934318313a76022839108ba0f942a883d10d7e185c734806b1d3a3064074821700fa304c7fb8e4d05d2307496a8c5f26d6305a759c5891836372414185828d731ae40ce8c1d1ba63d2a35cc3eb26d21174035827b012a3ba4361862f1bbe183435f8eb90d72154c60a90271972304c16b804300fe3acc607932d10091ae604a827b08ba01ac9b486b89d7301ac9b4862f0d7e3ae29c7d0290412305c0e6938d84f6088a432c55110ca305414282b9056a4cc619c933090cb15442a9886518594e1e8148c14a14f429c1e753858bfa30527efce2f18c930261fa8c268373197460f4191981230940c88451034a30a20c8cc09184a4da40dc8c15032207a40d0819f03462e1c6078c111fbe3074049827d05b24e1c72a536981d608329aecc1f1eba30aa7bac045183d3cfe1f18f3e9813083460481a3183930269c893870372305416c8191027a06e460a80d90c8238bc604821526ba3062604c1b9182a0b640c880d921ba302471580e91826305c60c8e4984a23dd2314c43909250d36074820d83d22e1a0dcc1a103d206e20eed349183906e66078b87270e068c60e81a51852067c60880d90372081c9c682d7185a392422f82810c8218a434e80e9069906e60d18c1d033e304410680db01b2034c06681dd03b6305c1988317037221da6c1cd831c8908360f48b87270e08329a5c45d185908360c880d9170e4d2c80f8209205208346099385182e0b5c10b9369185a025413d8c19181e4e3c7af8c251e1203ac0cf8fdf1ca94d2e9a593918342303a9a5cc2b0abe30b42b18c2108ba2e1c9a58b87018e036410381d51826085c60c82b9271f2e1c60d8217070e30629a5cc21185a15440c882d7027a190c35f83d507ae01dc00980171caa0a0413d934b18394e3606c9261a6ea08220d6c1ad24c14e16609821718564e1460c538b8c861afc1ea53898daa1aea9c3c1a11fed0d361a68c18a70b031c06c855f1ea20ae48149383867209a29c0c013182e0f5c2a89028a6ff4b5404a8c16a6fb094415a46298212024c0c880d90c514dee16b8206a6af03f460c534ba696305a75cc5511d71422e0cc936a9d670a14813820d26d2304a6f6c0fd0c551bfe2268393082d1a061ca83d083d330ac9ab8c210dfe30b49bd8c2703d2116c2278c29184a102c6e741e981ee372c60f8ded182a1bfc6168681211607a435e8c0f1c5e3acc0ad82d71e2e4df460953578806) (ReplayFast.packedGroup 6 0x7a47708b87267e309209fc1dd182a02e4610816f181e02fc1ae813f06ce30b42a99379183a0a1c1468c19182e4d0c2ca8657184a198435f901b19b2308c6db8c1e827f03740ee8c15037230a405c8c2102de303c08180b726d20d346128c190ca20a24141813f185a305c32085531fbd0d9e0ee8c1502de303c05f8103052a0a3c60e8c1703320b6476e435d83ba30540dc8c29055e30440b78c0f017e040c27d8c23012e0d741b38c2d052a30740cc8ebe86cf0abc60881b9185213ec61184f303ba305405c8c210aa63b321aec0dd037230a40b78c0f020602dc9b4834d184a3064328813f0c761b141ae41dd83ba0abc6088119022e44721aec2af182202e461084f309f63a4461141dd86ba0a1460c834d02de303c1488c1d03320a2c60b809503b90d761578c11023200dc0108029005e00d41038a7f04110836014802f032203849b480df08ca30920dcc035041a30541ae829126f6083460a835d052205bc607819b017230841578c110232045c05f8103006a201432186bf0372394c00983d70aa2083c17a85aa837300d40dc435d841a305401a835d06ce0d3460c8285037306e428ec55104110d9e60e836701723084081816f181e0d7440286430d7e39641068c1503360abc608811700ce02fc01a8e5326d6004c60b83d705161544434820e86cf02e4610810302de303c1ae88050c861afc72c820d182a066c03380bf06ce394c9b5938086cf0abc6088119069a306414292eb0aa206e21aec20d182a0b5c0b780b90a2a0abc6088119006a439c105420d82de303c10682d906ce3072106c20d183202e4610835d185a154c28e816f181e066c05f8103037239cc7294367841a306405c8c2106ba30b42a9851d03220b5c1b38c1a8a3b05bc607810305060a1c60b8c1d05b218fc4024375a6f2307460d83751d2d0d761068c1902de303c0cd82af182202fc0818191051214743838e5305ae0b6460e837b02ea0d72106c20d069a05bc607819b0172308405f82150ac2154c61685fd0e0f025404b8c170df715fc61145fd82de303c05f819b02063fdc71d45619f1e48641eb42af82de059c95b80b91cb506e605c8c2102de303c0818029005e0644070936901be3094232846118521bec611413b872a0f5a05cc1e9170e06e42a8813b05ae05bc60780bf006e00a401782af182a0b6460e8c1b017202dc0cd8193026a30a4608846f06ee045c08c8fd31daa305c60c81d3042a07ec723860d0e0e020205cc2af017230521b3c37506c902e605f80b9037215440f48b8702de303c09d82d9183a17f461581b90ac204ec16b8037004200a401780350322430c1b345fd850e0a3460c8c17069a085481142af8bfa06e205cc20d02de0abc7fb80b8855f06e409d816f181e30ac2b1855d182a30b416c821508a6307460c851b184902e605c80bd037215440b78c0f017e040c09c8ddf055e4e12390cc1d1fc6305a328c16f181e00a401781910e4106e601b81b907be19449b947219dc6040460e8ec705b23052328c1b902de303c014802f0e4230a43288199183a3b5460c878b8b2a3cec6164651806e05bc3c58b871fee4da46078103027219446ef84530c2630b432e8c1f16d230aa3c5c037037232ba390d369006e06e41ef816f181e066c22886510e422e1a328c03703720f7c1f0816f181e02fc0818651027238ec6ef80030f1519460b78ff685ff0c9c60b41b982de303c05f8103089611bc23484631852308c612819b012e4da471d81e91fee2e1a09dc16f181e02fc081813b089611bc23484631852308c612819b012e4da4729413b804206e417f8c250276442c5c3413b8ca230641a6803703720f7c2a8816f017e3fdc09d8ddf25da4e12328c2ff184a00a40178191020239e4765858285ff00dc0dc83df0aa205bc05f9369184e07a45c3865102763fdc1fa8c190c82377c17f8e2f0c26305403e800703fd1946613816f017e04ec3208ddf1fee38bc1fa86130dc21b5460a41b982de19446ef861303d22e1c0dc8c1505fe30649b88c251fee1b861a6865d183e12465fd8c2a85ff00d40c882ff050a12420dcc1e9170e19446ef86130c8238bc1f080bf0daa06e460c80b905fd06e60b78c2b07fe0fec7fb81b918491b26364807e8dab08543e186c9800e07e2328c1e9170e04ee0b78c0f02063fdc09d42ff82de303c03380bf020600dc3288285050e0a0c60a8c1d182e066404a82ff1cd64da4612937107be1544836863f8c7e3192328c029005e064407e80de89231bbc61685690411077605f8103006a394c16b820a82df044c08a816f267230820b7c1dd092230b41498c15051e305c05f8289183201a40888c11052a307418b834d02261b540498115020619440b78e4b1dd2116c61484cd0b55194601081dd019212446168293182a0a2460c86e1051e305c3648c1b03a602fc0fd8c5f170e01a41a686d50222304404984f30ca2183c3138455089e0f346118c250f8636dc7ba465183ba1244616829502220a3c6088c1d182e0c5c149865098bf057c72246e1842a360c5c346c983ba12446168293182a04446088295183a0a3c60b831703a602fc7b9449189221b22328cc1503a602fc7b744918922305460d8113022a00d4174911d041512469a1834d0daa077406e81111822024c01b86511852117c2488b8718be30843708551195f)) (q (ReplayFast.packedGroup 6 0x614229844d185a308c144809f01bd06160c281cf182e09dc04a81e9170e306c12d8c2526d2306422c80651cd6196c63282d704fe30b481e863c84ff306422c81cf182e09dc12d8c2526d207a45c38065030a0254735865b18ca18b4339862f0dbe074c13f82870b1a089c1a48c1c830b073c60d8c191e86061228dc1cf182e074c13b81e9170e306c12d8c2526d230640ae806501ba112c2378471185230b413f83d18db2066c607427f812a18b433986e4839f07a45c381cf04262da20e7c25b184a4da460c815d00e611640c88c1b0a363b2c1e8844b08de11a42388c131852308c61681cf012e422413f8e2f0d621c4a28dcc1b04b630949b48c1902ba01cc22c8c2b03d22e1c0328191182e025413b86570cb638bc32a851b01be112c237862d18521ac636c9071181d146e04f851b0ed5195660b809526d207a45c3806505120a1c6168c1d030a3e0a28dc55d0b0d0f4637d8c1884b730640c88c2b02ba118c1e88c1526b601cc7658c1703a60ffc24b82af185a1164159823b04b6196472b938c84b70acc0f48b8726ca319460982d704b6306c87f830c87a30a142b1906482bb4d6c3588c2b0caa4d7c61081e9170e0f4461183d7183e0f9c6108c2b26be19541e88c2307ae307c1c882af185a05743f743d7880a18a20aecc210caa0abc616845d18564d7c22c81e9170e0644109851b0566304c60d8c1d04b6371424b81cb080a05746138c1f181e0e4416c819907ae378480943d1984219541578c2d08ba11641ca886507a21adc72b82b905660a0c11d8c1703a64e323f7c45d259e1fbc0e98c131c92305a432c1e9208d1ae616b933b181d1ac67478c148cab3084612844f03d22e1c1f5936926be1164032935b0caa305c15c8c1b050e30740c2928b26d519560c8909b1d9518561f5935888b31ae460a855118564d6c31e8c2d0aa6308430a878f08b230947728dc1088d1166615935b0c7a30b435c8c150aa630842a886150f1e308c0f48b8708b2307c7ae80dd0571116623a8459008a0fc464886b08c2b0f8435c8c1518564d6c31e8c2d04fe064403983ff07f6309460f86551d96219460b8c29012a1852432c19100e63b2c0f48b87008a30949b486b9182a114c432809f01be132c1438ff71e9601f2432cc2508a64da40f48b870322308c648932d072614bc20b86c7039618440a5865c8cab11bc2348c291846025c30ac3fb183e309c1f081e9170e2eb49c841eb8426073c021935903d6195430a46b98aa20a1481390290d7230947af938305691ae62a89029182e32bc6168c89184207a45c386b910ca30a2657c2851ea24cc415c4c89850a132262fc14b02912fee02b8e44973702247ea933696d3306460986fb85064df2372c2b504764e32364c44f07c63c5235ecc21182a09c4035936908961654616846d08e6308c6148097072a4d4472180b90322066c60781e9170e210c35e86bf1c5e185c04086c902961bea370c299185a11b4611847318524d441ca809700d64da422581d503b6304c60b826f1c863bd4179c19b033a0bca264c4c908e2083461544c981fa0644832413d832211bc09e828501fa419209ec46f1832132c2648c0f1fee1b8430686390416082416b8291027a066460e420f87e6309a0eec0b903ba1b9460741dd8c1a19ac5b48c1d0c72066487480e1019207741078f091fd92da6064901f182603840c882e5041e36740e682ab182d21a602180e100fe201610b93568e0f0854138834d01720644308865b01021b540a58ff70df70b5c0a44651872e30ac2ca8b6918591906615855d1859146630b821504e20d343c785191852132c2fe878b183917f660781991d810d9e22e8c2704ea0d341f68367182e02542fe8c15268638ca2fecc2707da39346518c1d05d2303c7fb8199265d0d9e13a834d06ce40a49a18c148ac30fb41f98c21183e118c7ae4375808609d41a68e3300fe305430680710cd6064413a8fd71c66305c42a8c1486cf0fb47199386855f30ac60d82af1832119c0c881e901fe2e1c1b38215182a0a4c2af906486cf309c07f834d08ce0dd42fe8c170c1a19ac2b08c1505260d9a2fec1e9170e119c2fe807f008a010c60f863f8a8a304a2fec3f307da307c610855d1eb9158605c81911c8e38ac16b8efb181e0b6460e829506ee3c721bac1e9170e03fc2338191013a0a3c55d862b00e6018c6108ff701023b6c42186fa86cf0644038855f10aa407c60b8fd718250d761cb8b68855f39dc60d41dd80ca36745cd8c171826025413c80431c5104ee2c482910276305c0ee8c21041b158c99a82088277116481486b50aa2158c09d8c2083bb0a441ca86b50cd611640ee8fd7182637ac80f41dd88b20e5435a8c191bd60a44335938f04763d820dcc17f182105be0808e78817f02e4018801f0066027c6118c2b08aa30842ae83ff210102e605c8c21055e304405f845b08aa113c6148c23184a04fe27d8dbc817f00a40178191037230a409f835d185a11cc06f8fed017230840ee8c1526a200bc014835d185a06e46148ce318320d9c0f48b87191215440b78c0f017e019c09f820d0e0e3ca40cc8f3b18390d9e1ae8c2d03ba30540dc8c29005200bc0f48ce3170e085460c435d827e06e4614835d183205bc60781dd182a083405f80b91842154c1ba435d817230840ee8c15037230a409f8029005e) (ReplayFast.packedGroup 6 0x38406280c301720b5c2e280091852131461383ed10d201fc0408c13008a096c6ec8fdb183d002613881e9170e0854003845b1fda4d4430a86d500123dc433040bf8172064405f934f029102fe00380c9028602fc61084c7099e193a05fc1430296306400380e1019207a45c380bf0c1a4b849a640bf8286052c60c800701c203240f48b870d6a306c8e38cc51826085c97081dd0aa20f5422e93751859001e0c28c21026a001c237820d1851001e0038c25030a308403981e9170e057409d8c15042a0d340c88169183a3f8c60b80bf0aa2195c723860d184e3ae479540bf82d2307409a8007184a057405f8c0f03361e2c61440bf82d230740038c25017e0614610813b182a05741a681e9170e132c6138c291d720fd429a86db0e0e308c367847f0ca23ff20b4c135030a0a1c6104135826a305c04e8007184a0614610807302ba06440b480df051e397a0b4c15d030a30840038c2508e2397a09ac007184a02fc0c28c2102ba04ec60a827103d22e1c10a834d00ca02548118e6b0aa2184401e8c1f072e04d483f8e5e826b07a45c3815d027630541f08706807b01141f89358800f0abc0c28c2108c601cc0f48b8702ba04ec60a8215069a0644003828b1fc6305c0b485511b82307c022803d0d8e184432d807b026a38aa01ec20f030a308423181690aa20f7c1c7803d184602fc769841682d300f461181851842118c0c88073041e001c1458fe3182e04ec60a81d3017e057413881e9170e085405c86570cb2395c3628227062a124c217841909e605a40dc4007807a308c04b81851842118c05f807302ba04ec60a827103d22e1c10a834d032207f481180070e4107f60ae813b182a09c41a6803d1846025c0f48b87017e06146108463042a189461585510ac2309a003c0bf02ba04ec60a827103d22e1c10a834d00ca02e40c8871303fa001c16b82d91c52317c607428b983a0a1e0cc819d2679083e0c29371184100f60c28c21050e0614610855107b204ec0c88185184201cc72e815d053230b41078297183a0e7404f8463017e3054138834d017237949bc8c0f098e408401d803d1856083c60e8185184202fc0ae834d027630541389379181e132c61485e5033a131c1ce846303d22e1c10a80650e22096c3b98e2884b702e40c8814b02920b8c60d420f830a3084231807303d22e1c0ae813b182a08540c88fe3182e30ac1ff878f0aa20f5c32b8c1f1c8e0114306820f0f8502fe12d80bf18490a1e9b8878e84b70a1c614815d02763054138834d03d22e1c10a825b0bfa30740c28c2100e6114c2268c2d1846027c6ea40bf832206146108073017e112c0ae813b182a09c41a681e9170e085412d85fd183a3f8c2c140bf850e30a40ae813b182a09c41a681e9170e085412d85fd183a06146108073017e3752143c15d02763054138834d03d22e1c10a825b0bfa30740c28c2100e60644228845f08ae30946168c23052a397212dc1851842132c614845108be096c612413585ae02e40c8814b026a3a8a13fc46107ad09962a9825a830b07a45c38c73030a30940ae813b182a09c40f48b87042a0d34719825b855e30b20c2c3cb02ba04ec60a827103d22e1c10a834d03224cfc35e83eb089e30b42fa8551030a305c04e828f01be01bc60782650e46096a132c19904fe30720c2c13b182a07a45c3815d042a09c4227834d07d617d42a8933f185a0f2c35e81d3030a307414a826504fe303c7ad809b013e304461183950e0e19bc363822702d2106a13fc19b1e7630a2132c13b182a025422781e9170e0fac0ae8271042a0d3412dc0651e51061609d8c1503a6025422781e9170e0fac0ae8271042a0d340328f29089e07a45c383eb02ba04ec60a8271042a06140fc86611c8e18343e180091ee106160cc86b88277057409d8293185a4d8c09d828b182e0a4c616815d069a07a45c3818507c2096c60982651856306c1ff84051842309c60f8e9d06cd09961f08293185a0d340f48b8718560ffc2028c21183e11741c88045218e01fa12dc043042e01fc306866b1fad0616615813b05160a4c0c28c210ac61e3c2c3418582760a4c616818501ba05740f48b8704b61514609886506e9096e0f48b87042e18fa0c2c1e9170e307c1f3818502760a2c60b815d0532096c65182651825096e0f48b87183e0f9c022818502760a4c616845d0516305c04a8291183a09b40ae825b042e304c1b38c1a84b70d340f48b8726ce32aa0c2c13b052630b422e828b01ba05741a681e9170e154412d8c2307ae307c022839107ce06147c2425b8826161a0c2c1e9170e085c6098c1b0a8a307c74e8c26827701c40ae834d03d22e1c0328191030a309472e8c23012e096c610813b08aa0e5410b82af1826306c616901f1c9a331417482750aa2307460781990bfd096e0c28c2500e2064423180df006630ac2b183ff1ecd04ee0c28c2500e2064409d8c2908ca037c1578bb2827707a45c38c7308aa025c0c28c2502ba0d340f48b8718560abc6168275027617ec65585510086407c609413b83d22e1c05c819105e606740cd8c1d181e04ec0a4860d02960202106c3d118350616615815d030a073e2af8e5e830b0614610815d053206449aa82090dc241920c2c20d0ac60644238906482bb3064615815d030a305414285630991061612d8c251832057403981910a36))) (q (q (ReplayFast.packedGroup 6 0x9a4236907885d7148c0b942e1807208e41478baa855f132c7c0408b80aa022a155c22f066a09a214bc5cb054e3a82143c5bf0bb904d609a85af050e2dda145c4a707ba135a143c5af14b216bc2d88b7b0b5a0a2c48182970ada0f6414342978b5e16c45bd8577050f2ce4277828685170a5c2d985af154e16c45bd828b05560a1a145c2af0b5e0a5c2d88b7b0b5a15b414385af0b622dec1ec8b3907ba214c2d98aa7109e138c1458b6500c2127492c856a855f16bc14b85b3154e16c45bd82870a920aae2b1857725ee2ec214bc5af0b622dec2d6857307b22ce452c828709de138c48182919c062d92145c4e3051612745b2428b89c612ec5b241358b5e04d45bb42658a4e134a09ac5af14b216cc5538589050e04d45b2849d097645c41dd826516a62ce481a8688826b16bc42985b116f616cc553884f0b5a138c2738b3912060f640a184d70b5212a42bb85710a9204d42a342878b5e16cc55385cf0e06384c1328b65193209c608f81bd120509963a39161023a39fc570425ba40a1662113c3370651083e04f846b20110836243844883ff0b1495241fd98fe07f46338153174907f60a8814f172d07ee8d6858283f309d433f41e995d60fc45ff41dd80e204d20e7c6190c1a1bb423b92f083733bdc16841918b12160a0c2c1090c95057638b834902ce3eec38a413d868a46ca09bc58304c6162442040f3845e161205fc4250b0902f605883c3088d02e62e69270810311440ce86c280ff0a54806403d955e32741a283491181005602d8cda8023164c2368584800f026419b8006801303cc12a9004800f02c49504005883e1602001c003000e03f460c8273183a09bc60b8275185a09c49bb8c148007002400380e103d22e1c001803d000a3fb42288453002a30a46168c150bfa306c9858c1c800b004460c81e9170e085460a80111832000c0f48b87000a4ac2008c0030022308400380cb019206443778c2d185615746e3403d800e03f400182d7007a305405e8009181e001c07081e9170e306410a8ff70cbd00f60038fed002b004461081e9170e11442298c29185a15a409e4011800e113c7f6400583aa001c0648209185641f42af934b1841000e0088015182a000c9a4800703d22e1c71288051825000e00a8c150022000c0a58c1b05ca3c4a001c0030102183435a866b0012303c0c98c110022005460a80bf1832001417682f5007a308403f8c131fae305c0ed8fd1064609aa03fc0071fda032406280c30172075409a8c1f0a3a1b2201ec0071fda0024607819b185207a45c3813d098615aa002c00700060204306866b0012303c0c98c110022005460a80bf1832038406481e9170e064401e8c17000a4dba01ec1bf1fa500160e882aa8007004400a8c1500060024607800701c207a45c380651c5200140218e5518260b5c0ae40038012303c00380e1019207a45c38191012a024c05d8003001e305c608807b064e183431c813706e63cca00ac00903d22e1c7fb8011002a0ddc60d4015817e306400a80110012303c00380c903d22e1c0c8803d00fe064c0cd8c1118523fb4040860d1c8e0614610933f185a39b416b83631c560bfa0c2c0070012303c7f6819b185200442ca86410f1502060038fed01c207a45c38c09010101fe05f8c190012303c0f490db170d00f60048c0f000e03840f48b87012a024c05d8c1718220e0432f4015800e07a45c3821526ad0046003935700fe07a45c38011042e08540c28c1303aa3052008c00701c207a45c380650012303c60e8199002239ac32d8e59007a305416c81b9002a41b20aec1d5000e04ee0648206807b01fc0048c0f183a06640f48b8700ca001c07080110d86183401e8c1f0192331409d8c12802301fc60e8009181e001c06480c50172025404b8011182e308c0ae8c1303ae38f460f8185007a183472381b9198a30520dcc2d903f1061600380c903d22e1c10a8207182900f600381e9170e00f47f6415d80fe00246078c1d03d22e1c10b815d182a0b643a9415da6fe01fe60e807f02ba305209dc007019604ea0b4c1371c6a4b820aec00726ae057404a8c17000e3fb461581cf205105760048c0f0332001c07080c903d22e1c03286c31cd618347348169017e057460c8c1f007a085c6158c1320fa407c61085510d9105a67f6800682bb0024607819903d22e1c032800701c21b0c30680cb018a030c05c80bf1832306c17082eb026a304c09dd3530922308209ac1d51fb502fe07e800680ff0b5c0048c0f183a066400380e1019607a45c3806500fe437470a8215182630ac60c8101184a02fc3618e6b1caa183432d8005002a197403e81ff183e0fac2a88f5d184102fe0038101184a002460780e103d22e1c00781370a8a377c60f86130cb901fe0f48b871fee002600380fd184e07a45c3800700120fd47f64009801230842658c29184e07a45c38c19017e305410a800701c21c1c367807f184a114429a847f0ca23ff42ca8c1f1856308c616803d0aba146203fc0ff000d002660c80bf182a09c40f48b87042a002430686b51c8e219403f826503f600641e9407f8012183435a8865183202fc60a827103d22e1c10a8e470172309422783cf003207e416b8efb183500260f48b87183202fc60a8215000e038405c8191001205240a59223010100260f48b87183202fc60a8215000e) (ReplayFast.packedGroup 6 0x16a41038237065d30b602f91e0985708bc7de832d058a06c4614ced11f31309e036806f02c9305e2c08585051e4b9260ac3c10a8d2e762bd83bb0a8d2e6e8c590c28e27043425c867e8d933884340c3b50a99190e0ea85488acf014c04444ad8136407209dc469177d019e036805503aa019c044813b018612b45cd8547072e33e227cc511165112b60ea805500ce04ec04480c300da12b41d543a9886e012c1f183910d924c041d444ad80aa019c0ea813b0286022a009d32f0026429a22ec4fb02fd11360488097187507fe27c846b24e905fe0ff822702fd019e0ea806703f50eae2e284d70b520e1a053c44d086611fc74a80a68713128c25f4387a3da33e2033c57700cd013e259804f07550ba62d58207895a12ac01d40678a8e1024033415f92420a8c4b140679b7e019c1038cc31b7e057c6b3420787120a4c66281d500da081c04e923e840f07541c491ad0aa20ba41c383e107fa05840338207089e117404c856718d632fc6568ca7186e1a040768047047e3a9c35b456780aa030c72282930286331222ec389052633140ea806d247d0e260ea806d0712305410480cf247d0e2665183fd17390e1e1c3838907ab4b542c14389982a40a42c143878732015403681d519b6027c1498cc524b20ee42b342e980aa388c813828507fa30d41c3837b1cf64ae42fd4207997a057c6b0406782c20ff46df83e103aa0ba496a8e23040e4b4c7128ca30526052c0338ee71ac1019e2a880670712113c61383d51cd2117463a8c7b182e321222ed2ff1dce354a1c4cc951af2365497f845d27150ba60b083fd1b7e0f8402a81d500da0b5c1c48c951b2236240a793090c860ee435f88431b1e027c66d871305d10e260ea838903f740a40fd4c1781da422a1c4c3e10aa20e2460b8c278c861afc9834c1785ae058402a81d500da377478b814b2612309c6364389982a08140b083fd00aa07540368d8b191e03dc77383af07720e242c2809f08da10b43898c16984f0ebc04d8ca9023229fa1c4c3af029e170c099809d0afe1c4c6548a7f1b0a0bec08c844d1baa333c6638d8d09ee14d41c44c1587fa3142174cc150ace160a0afc15f05d24b4a612cf5f01ba2ffa611c57b173130860d285428f871f0c2fa4c1f81e611b47cc4c1d845a160a60dc335045e099a60cc57b1bd1305e038803b040e12b47e1456788da46b483b84ad0acd305696a90290b86423a08dc4ad02352e6e201936d0ac600e45cd80c90411304e04e8d189823024c7764c0f89c6137c4ec413b8276022248ec91d0a1a24621e9c429181d068e0b3806d01ee0f4c0d18c11013e01fc2c1458786be46543b441a39822068c2c3829500fe49fc0e18f449823034421485031baa161a1e9c0f700da02741e984290a0637542c04c0f8a42140a604c09504de39aa5ffc101092d2ff62d385a900e6135a5fbce8704392fd6890901097c311b483b47cb82ce1f2a5d9c22d03c12ec62a483b90af92eb61a08e0725dd2e5e24e8b96974b16cc7404b9789764bdc5cb92f297330ee42a34b97872e2bb25c3c49d0e8e4bdc093839709752da62d0909c969f499c5634aeba4b23f12557c5770a91264e1a187ee90d3339c69682111a0d21962be85488f971f2c1b648558a86213e28a8838908311b421648358a4e417a402cb9902a231a23f7c36d1d1a0d823e1c5910b01115e04984f708ae03023c5c0fb26c11dae1b686a30d4a384c3828fa68df71bec3a347538a1a2c32393c4a509a91c8e4bd850f13251c86286899286370d0418d47158b16467a389c2c923b91c461a190a084fb047c641427984fa09e467847078b4e135a37dc181253104b623d8477169d049e093812d00751bbe19d90b482d706540b5441588aa1052372c4310dfd18962f78624850f0c1c14343d380da0f4a370c44f1e7d04d629781348dbf038c96e46db807e4bc236cc5c11f3d1b560a78be0806701c442a401f8066007a367c49d0631188619b92a0835f11cc0d7402784de188200fc01f004d1af62e2924a8d730b1c7ec438987121e0a238c5810b0a11c467a46b187f23cb233fc05d1c1519b602e803b1fce0ed475b462988c218a2330c5a5190d07a60f48aeb07da0fa41f28bf683d307a433083f307de2ff2330cd7d07ea2fd20f4c1e91afd197e8668d5c8cbb17b42a1465b8baa365a2f2c58b0bc9195e33d824e8cab16248154651877a12fa327c20303c1192e2c584988c833fec2e5463f8b1636a2317c5af0b9618bc386463d87b2170424e84d08c670a9c76c462f8d52489a312c5bb0e4d17fe0b3929883d307a46c3442188420ecc22345fd88ce125a2fdc5c109ad058e0b1808c8a574ab421480df02e714ac0b945f58b0a160414785928bcb20d42cb45cd812a19b220dc41b185e30c22c6c0fd039515b626b810b246d15ae11b81e08ad30a9c697456193463fc44ca45238a1e278228ec52f229d146e0fb8cf28a33198c351821906d607cc85d44cf894a3ee2264c59d0c0a1a22248c04b074e4b6c052446f95b61434573445f95b2143457243038606386a22cc063104e36a4415444b8abe3fe220dc0a1185e326c1218ca4883317c483143d780c23aaa1e9c0f720b50f4626c837508190e061a0834915f10dd6230842c86cf041c319434d88ae3fa2191c615089e431a17fc05d1d150bd623184d285e70a8c12742ed8b0a)) (q (ReplayFast.packedGroup 6 0x2e1e8af87468fdf0d143f747278a3e1c9a036c4e700d92d3e2878a88966b14245434b238b1e164406f4381964629d4591838115612cce2c7907b08d21602591cb4f0682499c5474aeba54e063a55dc507164529fe2858b3290db451c16c4867946a143c51748639676141c59a41b3867a02cc0d9469f867a1a7a41eceef04c520c6517850b146520ae1218914803b00746174713803a1c4a1c4c01d0711209e00e8c12895b007425643ab803a0eaa174c01d05d1081e00e8206870f00741c34823803a2e6a410c01d170d207e00e8aea8cff007433f4127803a049a2c3c01d0b0d11c600e84708a570074295466d803a19b2107c01d041d001e00e80069033007472e4015803a005240ac01d1fb5204e00e8e3c82df00740b7407f803a01fa3fcc01d14fd1fd600e93288fdb007486147e1803a3ada3edc01d15751f5e00e91aa855b00741564351803a0d423e8c01d19f51f0600e8d3e8f7b00746714621803a18823dcc01d19b51ece00e92828f3f007477c4483803a120a3cbc01d24b11df600e91948ee300748cd476d803a32a23b5c01d20b51d9e00e8eca8ec700748054759803a3f8a3a8c01d1da91d3600e8f8a8e9300747ce4745803a375206fc01d01bd123600e848c8077007401d44a3803a128a39fc50d15e51cee00e80b3219e4b4467d818e8e630dac10f829920991a7e05982688cab0cd461545fb803a0cdc0bc903f0856466a2f5c53f20e9155693e8ea88a3311cc77944b7866e05e4196441b803a081c737803a88230cdc70642b185462452115c2a704b5088678f91f723b107d610f819082d300746c98fb50456081a06ac0e902d10126024824103a2028c749822081a703f480740c5840648a205cd1830b9101ce0808ec680e30f9c689406f87220e9a036c11f096d018e5e48bbb04222f6a015c1f70e51007600e80b880530cec6e1401d838600ac00e81f5005215ec189402b83ea034c06281cb082203143be80d5056201cc037806d00562ea40318337031a08e45c48c3f02a2106a031c02903ea43fc189401d80560074208806300e201b406280d5056207c4385441183ea00a418981f501a6031496c81ca80e701cc01481f5215e0c4a039c1f50e7630d403942f7866e17aa0fec44f079d035e279842c80e707d4189802880c707f403180730eb215ec3b6407383fa1db48e0807300da103c1dc8411018a035c417849483fb00a42e3831303eb07f42e281fd102601c403785fb054e0bdc70986a303e90bde2fd865505ee146401481fd060e218c409807100de0af4180833f214221b217bc2f7005207f418386550f660b440f1854d07760ee42aa883c8cab17ec28c88130caa1a7c383c70d0da71aa4862469f86c2219a32ac8130bf60a9c898870d0d5207f4038806f03eb07d41b545fb8a3200a40fe83070eda1d9c039806f09a6145487887708aab144441841f5867e07d4180451985ee07f42e18577212907d62d481f485ef07f4031881300e601c4037875905ee170c2b982a70b12146419f92fb058a1f841a1882a8a33096c40942f7805207f418382f70afa11660f1854885ef00a40fe879f060e209c031801d00560bdc28c8823226216c438187091c261a7c1688e7d0b460af43f0854903e215e42aa84590aad15e62c48f9888b3018c41180710aa6116419f913e8a33170c84a42f7902600a40fe879f060e209c031875900e601bc2be82a70b860bdc1688e130a3216a42fd42f780e201bc15e85a1253d0b7615f8ba485b30cf4059826a83fb07f40de90ae853b02dc03e41fd861a00a20fac07300de4aca014c57903fa00a40fa93170e7d07d60de80b8805307f414e881300520474038806f184e1d247f785150e9a325c19f834505ee1cc2014c29d03fa00a43b1874880533fbc28a84af0a1a07d40de807300e200a400e81310e9a31f463886550e8a154c81541fd853a204c069806f00da0b643d9886d03fa04740c5818105a61fd416e8bfd0ed10b76038806f05ee44e419f8bf510c50b6636980d501a601c4037870705ae0d9416c87d719690b6606a80d30e0e0b5c1b2806f00da07f40c0818b102601cc03890b70b4e1da416e815117c60b645e1470781a601bc03681fd0302062c08e881300e61d443cb87db05a61ee43b485a90e0d1d468b092468da7052c037806d0da50b7603782dd19620d143fc45798af201bc03987510b8a42da3a8c7510e7601bc03681fd215a1d46409829d0af201bc03882f7067e209c036875102ca04743cf81bd103e1daa3b1c1bd0ec51d462bc807325ed15e603187c1102601bc03685790e7607f408e879f0c8a384c351836d068a20aa369d0ad03f915e603187c100de01b40b2811d053a209c2d986d30f3d0a76038806f053a19848a99246853b15e414e88130ea2018c3de90fb0e3a181492785988f7b01cc03885890b16446c4114751853a444a2bcc29d22510aa62dd85da853b035406282b91026034c038806f06ca0aa46f4857901aa035c2c980c505720a743e887510b161ef4698429d902637a42bc80d501a60d9406b8593018a0ae41f0834505390aa63ed8771054e1fb214ec07300e201b46928d551a9a2f8c67e82a7053a0aa47194813903220547f785152166204c4104c37842e2f2a40ad1111fde14544098815186b15ec41748138caa43c4409465580e601c432a90f6985f) (ReplayFast.packedGroup 6 0xb2c7434e8b92f6142c4c6483da052080441e4da3845a0982672c55d09b216025f3cbe319fa353c6728be703d536666cc838092af1c3435487030d2e251c4ab8da312c932a62f181bd0be52d3658689f1169a32a45984e438a9215ac7214e878a92361c2b54e818d4a1c141b091429cf7152420482b3186e39e681481fb1cef08040084e119c22160a739cca51662139c4754e6f8a92153420482b3176d39b69518ce49cbf160c2c0823901ba41da722c22d05d9057e722815e9cbb027404c80c3019e40da5e3cbaf178e08445ec4e45854e391272ac41f01bd394e12392172365092615082489c9b0ecc2a645238a4627aa725c50f0a1a278215dc05905753926276927692eb25d49074e4789ce232a722c2a1139d2ec65d8854c9c871db42be420b8416361c3214e3d8a92153471dc3bb0af925d6283850f12e91906150864086eb121c1ba4e3589061112719c3c50a9938ae14a8e2a9c5f374c06e8d948c2b010c30a4dd5840e3752715d10d255e1402289c0a50a26188a2fac4730be938a62c591d89c4b388c6cf4c339572143455a4b678a222b525b0cb6116e614245b34b1996324cac6194e23843e02fa6c1c1e11b05107620e84250be938562928d949c1b16248684e0b8e9217ca703c78f1e3216021edc3db0be937be28f841a920f241c2c5890a895705e4255842b0a0937b606e9116894f129c80a4deb8b520e8a170c2e11b392c665738b1906822aaa6eec0c90196164a6eac42b0745366653984e31a1f4c946878343068a29aa147c585051e16026c5cd991b1529f653e8d509ba708e400845e58b6a17926e0d04f070d367621185848a5310a42944d8da34a172a5ffc85d1711124e7618bfe87bf2bb41ef8d8d09a911962328492971343045c4803a9b2f1e3c83f85809b2b41dc2fa4d8fa47627bc272889a9b1b036c787497788f611dc4bb4d8b965211e459e4d8988ee47aa6accbe71ab1361e96a844b0b05345e68b8bc29b0b17bc1544d5b9a0e05446504d579aae356a6c1c54d0f7216126accd5f217e2faa68bcd0107d6341266bc0fd25850a3e1478238986f30dc85e8bbd042a338261bccf7186e335a68acbbd19de0fac676465f8a8a197a120ccd3188609046784d119a222f241f48bc69a230fb41fa8d1497cb2f2c68b83eb1a352f166948d2707ce2f52038c07117922f141f18bc680e301c41f883eb1a2101c60388d148cbf197c5f28d5917d12f9e6c18be907d22f9a6c1c3ed211935fe1e0848e9af32fb46b383eb1ac1356e6bc8d5a97cb43241f18be49afb03fc24a4d7997d60f9c6af4d5d8b8a050c3934d55878e04bc7cb4a99a45a2a624d8c9ad0a1a26c269fd18f22f5346604e8d13813240ca1c4cfcb07824c4c0f783889933078c3e44b078aee326257fcb070a1a144457f4b07a50e2c1a67dc3411d0533e64f89175130933d64ce850d1341338e71f8f7f04d5336e2878ac8824f4afc989812722e5336628588c8999f0eec412812f0fc2331e0f6854c998b087c1614cc3928a14344a04cbf88f647aa65ec9330a1a24ba65dd17512b932d616c80d30d3d32c603c8bea995f07dc5154cad842a3492636cc6d14bd2ab62778aac8f8303743e0483781c620da648d31919210bc62d382f082d31f3c0b447e98aee1fa2087c4b9021d1136049844c85db0bb42c14351a57a0d425d0c03717411f0606887c0906f012c41b46dd832e1b72295c4a50a550c8e1f5832286cf054c1b34c0f981e494a3ebd1990fad32a623b8da0981f497460784e913d5235e46b84e709c6234a46bc8d709de2bc22f3c3dd0bcd329e2c480b8994b138c27788fc991f00dc1ee8c8e993b0a8c74d4ad395a6141c56a4c9ba386454249fc9410a2224fa617cc2f12fe143c4b94c998fd247448e6492d925a142c49842bb84ba0aea64bc9191e3e257264ac4a50a3e44ca53eccb102a22f8a0d4c1a91da106ae1de805d098105ee0bd8a7d0a0616a40d54a7d82f61412538ca7114f924265b784e712112e065b784df17012a6e2e083d9093a15b43a34a95a3ae4752548ca91152a144454d4a918a1e143454847538ea62c62648c3370efa486a647c4a7246d1fa62e087e899132cec2878b26990f170424e86cf1eca0ed44114c858b5e17a2641c34512e128be2888a2e95332a642858a9098ff39442f448398b660afc08f84e7209514c6298883898d70ed43cf451d8a3a44f24c7c3b30a8d103e814898e85f7103c2b84115822a0bea613c4a918d52d561da8c26824b14344b6411b824a046a5a4cb4916aa14445b340118022160a63ec11f09ce446263dc53d1f6d043e0878d22931f0824142826286f3263c286898086e30dc41bc4c75876a4c7c1638c27878e309a639d281168931b650d8343145131ae2e292ba98d306a47854c67878e207a2a7c08b258a153a207c067081d2d86283850d16c12d26286850f1691317e1d6879e987f12747b287471b8232ea0b9c4a502e530ee284851112e930be286851112ed30ae24f85aa80a7014c25f4c2789461fe226dc35906b6037a178c5a905e2136a1e1c33d04d1049e25084a3024e0f0c2604c138a12143456e4bfd8a2225ea5ddc4e709c622925d4c4c725550eae0e3807e828b05141d54ba58a3e44da5cdce7d1f263a6a0bbc2032555046e0bb811a86af0d5c06f4b89894e4472519ca310a1228ca4ebc50913ad))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0428f82bd0c062edc944893f17fa2d32301c56305e1149e30185111606149a301caf1138e25746c48afa8a4f144446a8a2300da2aca1b6c3370bc6478c2f9817102f2070429f914315fa0db45918d68881f15340218aaf0a92057419c85c7038e17cc2028b17181e2e0c15185af0c060d0c83a8abe880b173c3818e13168a2a548e48c2f25020af457f918123ea392c23b89e4838f050c42e85c30e4e339487e8c530a4e4b8c3e181c701bd010e322931700850dbe15081e719b9010e2a680430c8a0efc1d7815d10ba1e5c63941db907a103a053c0e7014d010e2a685490b8e38ec432854d10ba0ce40ae804303b6368c4348db10a9a381c6f98d230a7e10120edc85d237e348c0db81c1204a076c1d783bf0f66365457580dd0a4a178483341db9c0e2d1c5d28e2e8087010c2e388650a9a0ce40ae802d06de0efc16291bf03b637021b7d23b11ae48941518e8106dd010e19c854d10ba05740218da30c8a21a68df876c880b0cf442e8ba520aa2bac2d48868808721942a4854d0382126c19c85c70b9e1c34354852f02ba19141f0840507f60c4c73d8c971abe339c6b28beb089e010c2888f1a83b7153442e82c51c86076c73b498790ba13f42a6493fa1260d0c10f8e1090d3153402d838690cb21742a68645077e05741d787970a920fec9408e1521f91c8e5d78bc717711bbe10183008c9f0b1c327433982ba21742a6833909fb0ed4633433980522d142a685c702ba00a419c84fd037623da19cc02906722d1227ec3bf075e21743d94339867221742a683af02ba0efc3d943398a92171c27e857d070a1bbc19c854d10ba09ac7bd8581036a2c8a27eccd702ba15242e3857d0b860e0c2a6802909fa0bb41628f6b00ae34b44ba44fd867605742a483830b8e15f427e81b50a9a37cc42e83690376348c8f181bf03062c8c2c18dad18ad13f62e182c5069e44ac66085ab0abe13f42c046458b8e2192176c57d168e397c2c7859120ee08e42c241eb9c06468c456415d83d605742a682ed10d20eec3228723127e1c0c7098e7f22b634fa49fc3610b9e2aac2748a8e8e4729a42878a6e8c8b28242878a0e85db07ac434815d0b8e0bb429c894712723a1449241eb82ba2a440ae8a99005207ac130821f10ba153400e815d0c8a24ec49c89251bfa251a322ce6d03d705742e38a4b127d05762e3815d0c8a17cc0f590750e4525fe4bf8509130d1916322815d03d625d2322c15d03d61914391c5b30b961c0c34b89d3071a1c8a4e9c95312af143c4a64645867615340bc84ab185a0dcc648415d8c8a0cf40ae81eb0b66171c0168de70b96274c4ab49e1a0d631aa4abc7011b4e0d7c2a6854904760c346c3895723f231fc2c4858109b241dc6db80cb1b962f9a4e9c6451bce0984114802d10ba07ac2d985cb0e02369c19e895718fe16242c084290e91191601489e102ba07ac2d985cb0e06384c65389d30c8a04743a38c02994f00a44f0815d03d621a4601c5b30b961c3435487031c263a2c57e892d0c8a489c2588b8785464be24f0c1eb0b6600a42e5870310ba153400e8e1313a6191408e815d1f621c3435484b1192d274e2d985cb0e1a1aa42b9c929121a249c64e893682bb057419e85b30b9207ac016802906be171c186895723f235420aec15d0b6617243818e1303d615cc5c3892c90d315341e383b510ba3a1c3cf45738052057457e910f228505762d985c90e06384c0ae8645023a1d1c2d985c90e06384c42e854d003a057434b81eb25120e345fe8cf8871b4124175c1f50585057642e854d003a0bac24f85b30b921c0c34b81eb124e057449b42eb805221742a6801d03d64a4c50c907314490076014833702f212ac6168771003a0bac2c341eb83d621a42d985c70a9215346c383bb0afa0bb42e587031c2645d44f08ce5071a15cc8bb84e90a1e274a2b9c5730a1e141c4f145738b8227644f28ca70ae527862e381eb0a9215341dd857d078e0ed442e849f1c0212f43cf8129223a077c2e0858306ba48da1c6c5490b8e15341dd833d1b62338c1c685f285db00a46cc41eb9d22171c4f08b45067a15341768229005a15246c38de7061a07ac6018aaf0812365475d8bb69cdf05cc7374e918a9a27842a48d87067a178c73685c70be61bbc6e5838c9cdf1bbc19e85290a560ab41148262871b0e341c58bb69cdb0cf42f193150b8e379c18681eb1b4615242a68d87005a300c7e4876c8a47148c2888e6e93c3171c52588690b66172c3818e1322ea39b44f08e6f8a1a2792736c5b30b961c0c70991750a1e14444f54a4b8a92361c2a68029061a0acc7378bb701ee4c8a434c5c7149621a46cc8e6d1d1f17cc6d84e6d8a9a0eec2e385491b0e0acc7018e8e9b3315242a683bb1b0e380c747927d248521a65258a950b8e0c342a48d870a9a07ac434833d005a0984601840901a62eda601c35f19c6366473648698b8e0c342a48d870a9a39bc15981bd1d1d07ae18685491b0e1534434833d03d6338c5db80d304c121a618685491b0e0acc4344a4b8a9a21742a485c700523a4452583bb076a0f1c2be879f0e8e127470185c1204215b46018582949728f42878a4a9d2300a42578a949d1f0c3c9628bb69d1b15dc2a546578cae1a22696cce717d6085c69641eb847615242a683e1080a10241868d8719ce341c6b281eb17d51fb62e087ec9d0f) (ReplayFast.packedGroup 6 0x1c6434b8e2305850e86151914885b31bf40d9c6a91d3d04663cb8e60806f00dc08c810d00660b6419e90030bc5046608c906f10ba36544f2803a82330ecc57e403785b200b408c81b3006d046619e82d90bc600cc08c85f285b3217419e803301663714130905304521d2208cc33d0166063c42e87310232045c80a403780662aa416c8037004a0ecc1d091a703960364842860285b343e407f82d88e6300cc6ca8cb485b343e496883b9092d00ce059885d05b200cc1c281bf036a413411480df083e414c0e9858085b30e140df81b505b241342a2822925a22064867403390ba0e140df81b5209a391c413803324711a8632a8d92883b10743508ae90f962d6c8b88b6d0a121cc23e5c6a115d2142c398d22516f11a863508b848d071f2c08e8e7f0d06384c73886a30e623cda3e5c0b3067a1f2c0c746a194c21a8473e8e130d462c0a350cb1716fe2c6c35082a313fd1a865bf8b1b06861a8479b8b170d3237e473f811d03c60a6416c8e508d43078c58b821f047a27fc34f86a116b639fc08e8e4a962f2dfc58d834306d62e6c3518e130d2e39fc79b811d043e078c7288fcb017e2c5a728cb5b1c9714447254b0396fe49b458d46a196b62dfc58d834314c21a0c73886a102ce2c0c285929916f12c5e58b8b6c8caf0a848ba81e70cad2dfe0e1841d96062dfc283841d16f1392e3a38b6c9c931b3c40f4e4790ba2c8a721cddd0119058e07b81629907320c49e4e3b9a36350c10a8c048527157c149901e9baf13ec7ca4c91872610d41a6921301492f9651482a313412ed604a8f48907b34445f2434f837e037a199c3331bae08dc41e85e30b8a0ccc1628c9107160d3a251c12f094520f60e1912b033e0b145da8e3b037e20f271dd305058a3f145a24e2f9c9a016a0f5c5c703d63f7270ac5bb230d38462c48da89be3078c6f890ca9c174a6c2f14dfd857e0d149014df3853e079c8a44dc1893a16f41efcf65097a0ed41ef856c9b4b15d44174c0fa3b6303c3444da383c6016a68ac2a103ee449c8ba4ceb8c0a47625dcc33f157d09a6320826923dd1bbe68a8ceb07ea0fa45dc45a58b5216943774ac7947639f45634d9996862bdc1a18ac49b2b07bc0f6803a9b131ecc0a443318efa0cc26b4c5ab1bb2045c4094d5f80d6025c22a8e6a9a7f1024962460996f22a940fb898a8a7705ec28c4445854e2e6a0bdc337084a18240bd853b088934b62c2840f200121a6434858099f34c7437e4ce7893a0ed41e3882299ab062c3a34c0981ca302265bc2a1054e223a653c2a70542271a64bce5121312e9e14f8e52900b037475d414f996e20140a9814f174d21c6758858c8cb3162c11045cd955243b2233c3e917b510860718fe50cb1074e233859280d301a40e94053810e126c029427790e20a8c43c41d383a609dc2e641b3806e02cc21081b2992340a4937832898ff4aa401d81ef0a9131de71f8442974b2e9466a44998b1616d428a849898eb0b6402d44f989f22cba2fec5fd1b21045608a85aa98e7109492d4c6b89fa3d92633c1e30a99317e8be85332149315e1dc83bb152930fe27e8fac984f127c8ac9178981f18148f74c0791aa0a8c28e4c0388d211c20fdc1d503f52f9e2a3854900c20e1a5e3c3b3078a1e5a5ddd27d0021264621585f5083525fe4c8850d130525f64bf850712f92e9624e86b91041292e2d482c70ca319445254b55825e30b425f4b4d883e1102328c12f0ca12c5e2848b7896072dfc2878b5a87470f7421183b107452bf621192d0894312847d4879e95ab29742868a4e957f0b143d5489788ea3692449cfb9084a17d2276c8930a1a225a0f5c1eb09da46824fec9fd0a1a27c246ad1af11a92ace591858280df4c040374a999c7e3bac07dc0fb089129a65d5803a869f0d3c6604a4b98be1f82504c0b1210d2796116869e904f2c8c0024445888a16042c280ad104d17d62fa858093a7108c01d493fa232047c44748d5a20a2c1228cc3370a31106e926841a8d7b129435e448989123862434c41f08ce11022fecddd0bf921965d58583046e00ea41ecb230b06160411a8e548a331094868860902f205ec28c47cf9c92391c56a473b8e7618822fdc1790bf604bc6168f96859b069c0a482cd101d1f0e70690fa8e7708dc3eb46bda1a23ee42c48e628ad7087c2c142cb859615aa322cbbb247917ae2f58c068c7b00dc6134603867a1cea250c4a124390bee2bb82fa88af065c22b41cf807e073a293c63d187d106e3e7841a881f03743e1439b823a130219cc5b3153d09a62d086f51c2646020e3c58b1b6505765fe898480b7057419c804305da016c835854d076a39743cb931e80b70ce4021805b05da15345578df31cba15240ae81c71a4609a45a2833d19ca37cc57580af1ef602ac1cd85810d7a2c8a134c2ed067239742e3833d04c2178c29482291c15071e19c85c700860bb40ae854d0a92071c747405b80860bb42a68aaf02ba170c19c82c5066a3dac02d80d384d2034c13542ed82ba010c176885d18ea1532202d041093e3eb435c8b5486db410424f87f885db103c02183390b8e153455792cd05664b1418982ed2476235c73982a30b5e1d0c5ea8c7707ea054c25888e085db010c557833902ba101419c8043081e2abc2a685c70b9e1c0c0ae854910ba4b34189870d0d520db429382ed0e12181434b92c50566)) (q (ReplayFast.packedGroup 6 0x210c1c78d031bae35a421780a6839f054c0cdc18118e103865e1803f19e6024407c80e11956066c924413d827a03c4621413d81ee2f0c683801901fe34141118cff039e356c392813c839f088c67f81cf0186032c00c80c90ec633cc07b8bc301f203fc68286df205a183411f86ab19e21654686857f0dca340a111c1cf0186032c00c80c90ec633cc07b8bc301f2088c816824319a615146854223839e030c065801901921d8c07b8bc31a0e03fc6828d5b02a631c408584cd09961314782867f014e34020e7c0c301960064064876319e603fc6828421085e006407f8d050866340c21b8cff0732375c66492e303fe030c06580c90ec633cc07b8bc301f215fc678826f047e03f4112866f0cd618440e7845f033715145db40fd862a0c5c67e83731c55034e06180cb01921d8c67982a10dd9029e6798cd3094e3a947ac401981fe341468480190a6a341a00cc0ff1a0a342422880f9088e34040788c4301ee03f45e18cf3007e00646818433064e029c14d8f1a803303dc5e180fd19e60d0407f8d0508a203e4070801908fe1b3430d86ed047e034a00cc0fd19e603dc5e1809100d603fc682845101f2038406580c7018610bc21b857f19fe33c41cc907704de00643378e570ce6184431390710dbe129c0cb8ca10296018466481111b11006611f826f00d6088c7eb81cd0032334c40986e91812065c0cd8cc9022232821a0cd0d068211ba253cbc3176e18546694447888e11be07e8cf288bf492436d444781fe34142ca8d0d1a1615746ee4327978600fc0328cf3012203fc682845101f203840648433014e11fc78d823b047e1b2c5db8cf1182202048008cc9064e33f207cc0ff1a0a341c1fa83ef07d22f0c67f8d011a1603e41ae8cf308431654686434181fe165468242e99a160d74680413d89963402069c57f19e102be32191d08067034c22f8033047604f428c8b6b0b6e02bc46a8345003e41d42f98c0705da46145b085890aea43945d5858321e60f143f6413d88be034c057803305d204f416187531c4a434434d858919d504f609e82e981a602bc01988d516d61cc41a085b712fa0a7c34a81f5230904f6069845f015e00cc61984ed08de04f484f87c281a7108428e842108be00cc64d8519094e0ba4661926b0686034a174c421015e0ba2210c45f085e02bc019844711aa2dac4be8523084246a2291c97d006608ec05782b30bd21cc44be803323ce079c22f9075066e2e3405788d5053e08ec41385d5131e151c2a480611f12219439d8589067e148c343482792fa00cc05788d5053e34bc30185750b162d82301c29f05b216622f4c0af11aa00cc1a1926b23cd111e22f8425006608ec28c82e1088d148e2d09184884310848f3450583ce49e2210c1e7053e06cc2e591310b42460434486670cf6498c10e8247049e319401f8420836706cc386445f806630bc22f81e71529117e54a8033015e2bfc617829f168a117c548850513f22e6c5ac4505866e0b140bc82f7065e0cfc10f8ba688bf00cc0578aff185e0a7c5a2917524823cbc34489f9067e19ec19b817924220cb2176c5b9068a162c8c240af815e117c019823b0a462a4428282ec8a4702bc48e4447a4fe111c3d94379884a34b2057c0af06f200cc11d8519084a17044c8437988be02bc291851909da0de42d88425017e172c2fa821f0e06140c34b81671f2232f2291c0af1c1a117c01991ef0dee1c1429185cf22622e02291c45f237a00ca22fc45f20862b5228eca0f0a1a282a22fc0af0676147441d8b570a32117a28ec0af0066410c5ab90d10b12303c4bf44ed92a614344a744a794d6143453740af92fa02bc82191a8815f479c01981e716d60df43e487310666326a019c0af0a4600cc291851d0a3217a425389b113fa0b0e86885890585129e67a80af0376209c4fe84a706c21c046d387090c0a16bc28e85230a3217a4276806d13d6317c30185c3084a26462528c16904f410c0574523815e148c88a8826923b383c413cb5713ca1c0c7098827123a27e2413cb45260a2a4402d850583c61f2454a40af8a0a209c5a286a1104e27e4057882713ca264438149e596ae0d845ac49cb831e087c88449919c262d5c48eca951b4639f2350c179045e1a82413c0370a0914de76c85371d311f2e23a8ed88e53081c92b803a8a0b02bc253851d0a4614642f489cb13fa0d0c7068da8894f27bc28689fa815f02bc4e587cb19ea247429185190bd2129c0f192d70c061c444fe44a78a4614642f4844513f902be3e58037015d0ba653b850d14f5034e54f850d155502be6178b5901a62a4405790e5169207dc394802d104d02be0698a9114c22d6493f8c2f05d214143b684a7015d0ba65ac80d3152230bc1748505a49a14544f242e981a6298493f876d05d202be05783c885d3169c2d48399246a37fa069ca6124fe00b44fc82e90b520b24057803b0a0a034c54a450594c243944c840d3a4fe298401d8db1067a1ee43b683970a0a4724247816701a6078c855821f0b09034e2a485d519c63562057c33d015e07bc06942e98b7e298419e89ff05d202bc0694a61998e4aa42bd8b4693ff07b40f782e893f327e45b38acc93f3143466d49e599a22bfa413c349068a30ca3e5c51d006e2d12398cc1315a5180e4fc850d13d9111e05883c5088d17a64dd850d137d0b0e2db83490bd2) (ReplayFast.packedGroup 6 0x33240c9818481ff003408940f990b2217c682853d1a1103de36f80e31ea9029e35a8639079e005c09c406f87f6342a029c033014e341407c8bc31a0e03dc0298ca100de00340c08cc91e1a377c30986df01e103e607b80190acd01be00c83ef07ea33fc5e1805f0111014e07b8d07014e341400c806f07de0fd467f8d0b178612e40ac805280df341c0538d0500de340407b800d0996342429a815711c901be07b8d07014e3414257800d07d2127408c80f90a6a34246f1818902ae38e42668bc318861cf4037803f025e33fc07f87970b5504660538d0501ee328408c8de3178504660068fc70227377c7868181199103e668380a71a0a0fa407b84af001a239427881590d5e3f1c5e140f79a160f8468380a71a0a12bc0068019093a1a4c07c8d011c0204bc0948f6509360eb45e18fc71bbe1abc27885351a1206240d28181188633240248f0d1a06328404f8d8901ed01be370804b086e01ba07cc3fb1ec903de2168f9501b6207c78784d281c34bf421883932162183a053cf65014e006407084610929038607084071786029c00c86b11a02341c681800d009203c60c48c4281c3123c053c019014e34042319188814f341c0068f65087e0edc21c8c431a06378c5e1804987da01161ca8455218e1b7a006c0190296003468280e11786341c6ad8153034231c471c85c5008a01240e58e0f11ee12743e090ec8093003468280e11786341c0a98c7103163712022c0e11786341c0a98c710302012467980e11786356c0d0800d1a0a03c42428019014e1d64678826f0a7a34242978d0702a631c40228c4301c601940a58cc92532115c6818ba106e9029e0068d0501e214f468484870a5e012467980e11786356c683815318e238e40228c4301c6019467e90a321ea09cc05340f18032052c0068d05008a310c0708bc31ab60684683815318e201246798e390b8a042c0e5818106d233240788cfd214605ac3e08cf11afa1f6c3498d0d1fce334c5db81f881e303845e18d0702a631c400c814b1ab606840c08cc9039638e40858045188600fc071800d1a0a0d5440c86711a0636f468485271922348c67f404981c22f0c6ad81a1001a341400c8049090e12143b38f4d001a341429e8d090a5e03845e18d5b1a0e054c6388e39008a310c071806519fa428c87a8279014f029c28084d91992115c681404981c22f0c6ad8d0702a631c471c85c5021606840228c4301c60034682814b00323ddc0c08cfd214633243e087671afa33c434980491fce334a070c00d1a0a03e4040c40b1a1501167278044801b00340a58f03001a0116070818918e10036022800d1ab62f0a022c08119fe052c00c8bfa801b06840408cff0296006400681491e1e008463880451a0e054c5e183fd010d011662181a1029600347878c71008e03dc0a4802f01e2008407384750032340403580451a063e1c1f080871a2d01160d0814b1e1e31c402381a7199205240818035022633f40ca8e4119e20a0c1668044822706840a4802f06f637b43a8400d801a342a087c28908da18aa006c08119fe0034638814b0032126c070c0e11785003607b808119fe310c0a580191a16126c088810f0136027404f8cc919e2340c5e1803f01ce11d47f5800d0c3a3434734835d1a02345c4214111978600fc23a8399072e340c6808d171f0d043e02f8f4d023103de0408cff1886052c00c8bfb178600fc68383f502a631c407f80f71a1503fe5d083971a063e1c68040f78032052c0408cff17f62f0c683815318e2356c71c85c50316017c1fa8c43007e03dc1fd8d011f0e340c04f8797021e16aa07bccf3188615146698bb704d620aa040c14b003202041f083f1011a2f0a040cc43086e0e9423a80f701fe02040678f4d02263a5a040c0f1178610dc0a5808104763de431186d10e1e14bc1c288708103052c7a68cfd01e22f0c03280e70122006479086190d560ad475a826d05061b0c0408199032a34243728ca11992340c088845d034d044e67e809b013a027c5e78cc919e2110c18b87e481ff03dc5e18cf3188603fc21b861d0d8e1bb42ca823f1a1a33c42bf86ff1a0503fe5e183a5029639a430886db176e0384638805d01fe1b846808d5b098e421207fcc710216356a07bcc4301ee342a07cc14b014503de0a58019011a100c68387251a0103c622984511a1a1ef468440ef886e1242051c0190119011604882390afe08ec68680a30502180200cc045003103860a98d0681a710dc90a8f20814f073c683404581fe34140538cff008a03dc5e192fd0c1a1ad431c86e11a02132c65080e11e1a33f466492ff0335011607b80a719fe03fc6828bc301de340437086b70c3601141c883230196031c064874d188610dc06940ef8996356a053c0ff1a0a029c229844f05d23432053cd07014e04f40778bc301e2356c0a982ef1c7231c2077c13d0b4e16a4061805701de135c1cb877d0f2e389a077c0ef1886015c09e85a70b5203e407f8d0501860bbc08984cb246e34040ac8c71008e3e1c68183990efa389a078c0a71786038609e80f90196031c064874d18861b7c306863901c232847868cc9064a06fc88640e1827a0bbc0898f53038a48ba053c13d0b4e16a407c80ff1a0a032c06480c319fa03c462180f70ec62f0c67982731a0e03840ca8199199232842658d01039e1b7c30686b503fa))) (q (q (ReplayFast.packedGroup 6 0x40e8801a8027064c01f8c71020a34040048d03002618ec72c86491abe05b413684f71a1206943a684731a1a09d413d8cf304aa33c2009c193007e31c40068782801300fc0218c4300260144004801719fe10f41fe80a4802f004c0278cc900f6342401f8c71020e010c6218d07001a3c9431886390daa3bf4650400980f634246838d01007e31c40278cc9020e010c621800d00ca002467f401380f634240278cc90086310c68384130032004c68284610876005c680930301e101ee01f8043188601ec21e84c1180214fc019407b88d600fc638804f1992041c0218c431a0e003400c807f19fe01ec05a92b5004a2f0c7928367085a18c405b84f31e7101ee03f8cff007e31c40278cc9020e341c0068f250c62332404f8019041e08a403d8cf080ff010c0048c4280f73d1c67e87450b05004e5e180eb0025013e021804b8306310a021cd07013e00fc638800d00fe2f0c07180431a020fb436f804f19920d9c025800b021633fa027c07f1786003468380431a020fb436f860f0ca6104c03d8d09007e31c427d800b1b6e33fc1c8804e8087104c03f807b1a122f0c6838043199204fc0054043873a038c01f8c7106ce010c0898cfe80ff341c01f8c71001a0064050839d018233fc259800b080236ec03f809b194203bc66480e51ef903be04f819f0fa203bc5598235254d03be3c7809f006a008408b8b88818300649a340a1807e028467f8111001502866808d070182021c650803f18e202840058dcf1a11021e683803f18e2003400c815b010e015c67f84c1264d0306040800a81431b546f0885e8137056c051407f803211a424b929b1b8901ee5e180e30025005e07a801587fe342a009cd071a0600fc6388bc3008200340098d0507ea01f430986af0a6a00fc638800d096213c2009cd07178600642308013092a00fc6388041001a0052009cd07007e31c45e18041001a004c00ac42f087610e46218cff07e603da009c52f1a0e00fc6388bc300820034009807b0c261abc00a8fe119fd005600c827f1a15004e5e18019002609fc314925119d20fe415d8d011886030407f8cc8802714bc683803f18e201040068cff07e612cc96f400b801a005c00a806101422f0c0058cf3002649445ef823b01dd004e00b85450029002e05080f9014201fc11d8bc3002e0054030803f18e2004c0838cc901360414650800b020634140738047001a006407b86df085e10cc3088d0307321ee46eb81d71a1233c4228810f1ec6343467e819d1769028600b801500323bfc68540159a16005400b80191b95005600a807f9786003407c86f08027003400b807f0226004c5e186f10476005403080a119e603be11f8eab19e1028600c92c2802b08ec0508019002a40141204013802e00649a38012814b0e6462e84d88027341400b8d0700fe044c01f8c71008e0034009842f014a048c31886370c8e1b5c0778d090a6a13c2077c399007e31c46eb92e3199213cc7c68195034633f2052c07f002e0e64009842f00ae12bc07783c88027341400b807f01ce00fc6388047001a029430e8635024612bc00980ef8812342a03fcd07002e341401f8c71008e003400c8d03086601fc5e180ef07c24c8a077c017001a00fc63880471a0a341c681843300fe2f0c00c8f87268e340203fc3f501ed005e6828cff002e0fbc68340179a0a33fc006803f18e2341c790861d0c6a039c2598f25002e03ba021c09f007e31c4023800d0dbe03dc21784d91bae13cc0258cc8802b2f0c669800d19e62edc9194009807e1d1c00c803f00fe10f460c87e91a0e4094006800901fa046426c8be109a634342c18c1d1d5a00540218141120d046625281830a0103f600c843d204a0e6404f800d1bae07fc9718cc90a5600b4114905719e2098407e81bb0f9e233a004c019087a409401f81c300fe30643f4800d037a060c94c8be104c234340048ead18ea241a03fc7471ef5004e7bd8c4301ce0464680844f0032015c043815b1a02027c00680191942134c235820f04da004c0cc8cfd0ed601fa08ccd0107d2341a089c3e10732006408981190c52341208cc47507c200fc62280f882270f8400c8439264603e2025c03f18e2041c306860f0c8e186c0b68019032e06546848cfd08d61dac3a8804a82230e6402b840718c5042e2798db681cb3cc431840c188c214bc04f8019033e12b413680c1033a33f4146807f80fe160a060cd070122118404f801901820394679816f02131d9c2c140c188b601ac73580c11cd213cc42f8db719fd03fe2978d0701e300fc638810708b6003436e84f31b6e33fc032c85f23d23c9202fc3f31a0d00fe01f80f080a70fb4683404b99e238b4679403f82c22f0c01f804b19fe017c029800d037a060466480ff1942042c71c929900ca341408880f901ee10cc681809f103e04c207ccd0501f22f0a032c1bd01c60194297800d0a7a36dc6848d071a06012422b84f71a0209b43a084630e9103fe006819301fe14f46848f0d0c76192497484f309ee36dc68140ff8212064c0068ec51a0a2f0c006860d0dbe03e61fa8d068097012c07181611785012e683801901f232840c080ff0096014c00683f301ee3b2441b842f1a0a340c230853d1c7217145df929909b2134207fc085178503e6029804b001a03fc35d861f01f20294680842f086a340c26c84f30302) (ReplayFast.packedGroup 6 0x3ac0098ae481d702a40728a1a81530034019869300662b2c24f800d0fe2171452585aa801b00cc0068ae5015203a60f180a2815303a401b8acd001a2b9456080a901d62b8c2d885c90e1218140e38ae681d3286c0068ae51582254c05480e901d62b8c4df82a10b6217243818e13137e460415e87090cce086410e81f300f2232c0768303157103b646585b10b921c0c7099181057a45ba075c00d15ca02a42e787031c26286c0068ae50152173c3818677001a2b9405181e301d2170c4a980a905a20af46158add0a162b341e08037137e0a8444b8c9281d300340748ae4801b03ac55c8e371c1e0032075c0eb22e2254c537836901c22b8c0fb8ac101522b3424784770416346a054c0a901d71fc48b88c3f1595039e153925e8153039c57280eb001b16f424e88cb0fe2254c054800d15c503ae50d80e715ca254c0758ae314de34544df812702562b2a075c62501c1039e56084ef1196039c074ca6f22e2016c0f187c91435039e8b8805b0fe230fc97985c5093a208425d8b97058e07542a281af0add039653780e38066030664c80a2801b29bc0fb855102960304187820b0019030653780c115720a9c069c2ed15cd03060098ac100f200cc00985bd0296034c24e84c1258a0302070ca6f157215d41538ae70a92078c8a48a1a81a72e740a5906112a62b0403c8e0f093a16f4060d173159a29bc4a98b9d15821fc40548ae3091e07dc23b8c8d179102de2c5917e816b360473f40a581ce034a051cfcb00b501261dd90508087012445880a70085012605a88ad009222cc5ce80a322e2029445240b58b7a012424e88b30e5e029c4538479173a02a445785b50c96145428b90d509aa22ac3c782ae815315d470a85d7097617bc1e383b50ff20c2a053d1710091029623b88a68087010c024c8a90092144445340138af6004a024c033009222a2051c72f0b7a12747b2882f0d9e0ed42ba8823115e22842f2834918d6227a050d059093e3e5c0c38faa81370d84906870c8087010c98b88a48087026c38486050085026e1b088b28087229c23b859d0086228c014850f115901267e08048810f134c7ab855d073d021693d8548810731046238213172502062a28deb1b2901fe6a88d4d07da2f8a03ec5b5230901ee7108eab193d01be6568be280d7171494240658462457202fc1bd0a31014e5918f9880a3171c5d8805a809f424402d404d81e607b40f7817d085600ea025c48b1c31012628488aa808b3f040194043854e21ca020c33d0166272c34f403f868a4612013c96d09c225a200dce030065006676b870c802b1a8c862400b8a92019c3f480551e2e151c1fe8015013a033c06890390b260cf4689931b00164bd40a1866080171f149468bcf0b520af42d3833f09ae1344099851500161f546a0886a802b151c00c876d002a075c2c14015802a151c1dd8f17039200ca00ac0670a8e3c5c04183b9075e00646ca90250eda075c0e683bb07fa1fa402a801324b62f8423687b31e4e0c3400d8dd70a3e0cc400a8a731aa5006e15984d3010a3ffc62c8d21004e34ba00cc0670fd2151c1dc83fd1e2e05042698e5b0bea169c235811b20ed005e01780350289002e0058d491ae100561af8d531632343c26f8d6a80272e74004c82f006500060098001001201bc67f40099a0e004c1f0803f18e2002c5e1804100020024681800d0966038400a8d048027002c5e1801319fe017c0098cff00020024681803f18e2003400c8d07098212cc4708017085e06f42188f2d1a09005e006803f002631c467f8d070966002c0048d03002e34241c98bc300820e9c35686b30d56185c1a686df0096332200bc01319fe002c5e18001007e31c400684cb0986059468384bf09660fcc470401380120004685835d0b01002e00080c10002002c2018d0a801700fc6388cff0012340c0058d050862341c25983ef002631dc5904013807e1302005c001001606f46da400b8002100405140019a02000400580130102021a009cd011786014c01f8c71001600246818d01001a01144218c430d7e185c93280e91ed233ca005c00b000234041f080871a2d002e0058c431a0a000400b80eb0025005e0048d031a02210c35f86170016310c000803f18e2003493280139dfa2f0a000cd010012340c6508001002e006c31d86c5082a210c1f0801300323bac669804309ea3322021c06b0012340c04b803f18e204141ca804d0bee00fc638804d1c62186c00681830242310c0f280a8803700246818d011942000400b884307c20e5422a8013007e31c4082806b012e003400c93091e1a4bfc16b8cc919fa3bac669804d082e1b1c2fc81d11c2e33c200bc0091a060e5422a93330d6d004e6508d010012340c01f8c71001a2f0c0208013002e210a009cbc300a63402000cca10012340c680800119fe10d40098c42802f1aec35f8ddf0c2e0a743c14013807e31c408280091a06115400681831992341c0c983e51e4a029c318400199420004682842f1a0200640098c43002e2f0c203846509a5005e0048d03001a012468340139942000468280091a06340422a803f18e200340c18cc903263da46798dbf178601040748d0707da01f4053860c800310bc01f8c71020a00246818d01072a01ac04b800d003210cc2188c4319fe40940c18cc90326004c0768cf304aa09746838cf119a6)) (q (ReplayFast.packedGroup 6 0x12748b88f650d9e006c43e8889076a11dc0a288870b7a20bc2ba88851046179443b834918d621d20a2cf65076a22248b8887d262e006c3a3872b00b60d8438487130c0a17040e38884828321fc0a0851110f90506010887f1f8214244404021804200ca09fcb9d1eca13f46e04021910645c4287887c802f008400b413d8b661902057c44b015d04e624e83a282670cdc2fd412fa57e0e22002c58f0009049601c8dd4824740bc6f7412187c2363a07bc2fb1d1903b62f68e0a804f15d42a5401b804e2564076801b067e01342de875b12e20d0c4a5833705ee0b144b5832902423d9424e84bd025e3c14810879e81db006c0138c8312b1009e821804c8037048c013801b10f5009e026892b004e04944b4849d097a383c08e895924060b048b0894a804f24ac0a5802712e203b44b4811f0a1225ac7d28fa301ee252a076c12312da24ac49e82bf009a16f424e84d50266069c6a08fa301d904960918124804f24ac49e802712d2047c28a892b12e21cdc7044027804e24ac49e82bf029601342de8f65093a12f408e856d24060e5c576895906ee3612013c14b23fa009c0a58a7d02570e0c18540278296048c02685bd12561314265856d097a25a4013827c8247048c0e189588247048c0de887a8247048c19b894b12e224ac0c5812a824725c44958123129604e408e82d28273048c4a58971125604ae3a38969024f047c169412386d20134732814b061625c48fe812702560b8c912832b12d60604091412b9256053c08e818105a6167c4a5412786d20134732814b061624ac4b882e7024e0474095813905a6252a09cc75b02630d643a4412b8a4a0bd432e4127809a16f4393896b02471d1c09040ed8a2e25aa026c0ed12de368c49580ed12de259c091895900b61d6c285896b12e216bc1be80fd1296013448a4123925625bc076805b03c6048c4a5837d12e1048e4b780ed1256016c0f183330f9224f2090c50912d103b6076896d0066141c1e08fad12d503b60148971006e25bc07689590b5e1d6c1b0874322fe048438684750b12252c354901917560cdc892873a8243264c4ac411b9122234c282887a82232bdc15189dc821f00dc02d4103951e040c08d8a83021e2a3402d83610e06384c088410f969e24f42f685110a16043c5428a871b623eb40e189ab0a8a0acc185836e823724f48b880371356079c08d8a75088a299c19b8117151a046687f8032822f16bc07e4103927a2a3c0818117182a046408dc0371356079c8218a8d06fa00cc20c8a66823324f45478103022e29d401b89ab03ce11145338c15150a017c59a41179506043e2888e031509040e547893d02062a342d785cb0e06384c087805b150604460f18e7d14ce0cdc28582d505a22a1c08e82bd02f21044756832e821f22e401b8c1513562a140f38c7c8207410c49e8103021e2a3c53a830b05522a2c850907524cd043e2f68a890a1a30545424103950620bc5a740ff8e8e00ca024c04914ba03fc507807125921c0c34b802d14be00341c68a0e81ff297403880ff0206296a07fc0710aa216c407f404980e244540198071021e2904514811114b601240168a3512660a9c92f86fd0d5231b4741410f821e283c52f8a2900e21eb408b822d094200ca08bc583209a162414c8b5e821f297c08781170b1228a41158932822f28a40388f99183a160c006821f022e1a5c3518e831265045e0888a5b0b8628a403887ad063a424c0b382bd0b560cf4059818f0227128c01941118aa228a452f811314ba46d4380870d1b4e1aa40888a0f21f6162408b926d0019045e7cc8070822700cc52f8a290222283c8718113173a28d2089c71d0c0a071c8b88a408223297c51489332142043e038833f157e31b2085cf65006501c60388a29021e296c5f289a114be16d42c5922105da31b450780b9858a3f140194071926601c451a80b914ba17bc3d7407193420a840878a5b017229741f080710a921534703810b060a0c245078d8700864b140fb807917822f2c2498d10821701c42a4810f021639e46c3410b800201c40878a5b03ee283c4c3803280e30f840878a5b017229747108d9703f604442498dcd00e200040fb8a0f0cbe1762038c3e102223734249810f1c42365c52d80b914ba0c141848a0f008607dc085854500e104461f089a10542043c52d80b914ba04441828309141e010c04581f700f22f02088c10f13420a8452d80b914ba383c28d8a0e821f02e452e85750b762ccc2a4854724b647ec2d584a5020e49d2085c3e100f2153c5e640fd8b961c0c38486770c0a03d66cd81f523b102e605c8a5b0b62268452f858b01f902e64d08a5f017216bc2e587090c0a15348288a3512660a8492f8a4101ea3d9452940b981722904083c3c1006502e652f85af085e041c2c1858918ae28d40f580b8820f0f5c02d4105875e4142081c03700b607bc0f68a5f06c21c046d387ad22d2106c10385150ff2434c2c4926881ff172c3808da714b6297c852851500a207b40f78037083645a207ec641126503ee24e83a30ff103e624e865081bb037421640f782ce2fe207ac0bf18e61514756905881e70a84151896481e332dc13b40ef846e193a076c2b112b103ae4c78c7e811b420c04692c501f5039615080e183ce2fdc8c040d392a62ae41538a1b015229bc0728ae501c2034c571400d801a) (ReplayFast.packedGroup 6 0x34ec855869703c61a8c43681d08107000c42d81fd0006024c04a87b501061fdc85581e70edd020e001885b0a320742001c1cf01da000c1088207010621843c687cd00920d1415f8b2d0ec9020e10382110106000c28387870f8e1e9c04782bf165a1d82047c7c7068a2142007c11f1bf9000e0198747030e000c11b808f0226454a001c187058a0cdc1978181030e0cdc1628329040e020c07f830722ba023c0488095001e38842c18585034e11b461184db056e022c0568c49189a2e2c001815303fd003e0c38337058a0ca407f82e7060e447c19782d7001e02ec04880950306000c6188c3d0b1a49146248b8b029a035207fc2c5066e0cbc048809501fe312a041c18702f2081c29d833702660b1417b822b065e0d6c1728307046e4644373924501061d94287875c8107024404185d50bc5020e3858225010504ce0c3808f006605e42558337093e04cc5aa81730b0d08ae1628093012e024440e817906b60d646658c3908521d32108c811030e0844283880a8423204429d8210844b0a0c7544187844a081c049822b030e1de498887748457081c3bd87df01260254115422d812a19dc7cd422b8f3a42ac113c1e70ead089610387950ff6024c04a87b71cce1dca0ffc72d05461ce20c3c091012a07fa07fc18701fd088e3ef8d3b0f3908462878800840f04fc0194053815605c41178b8f00a62eea076d2d9039e03b43ce877521fe0cdc111879a81db43fc0de83370422081c08f81f90a1203b43f54207866e024404a8cd5100e1e1410387e68447024c04880951f3619d47388fcf0f6d084604880950e721cb439982079a761a6c33d8f9a83ff3e6c0f2d2171e3d073e0e181cf03ca410c0fec507109507e67df8d3a83cb410c42d81e5006e07420f2c7b50f221dbc0498091012a079c32b87d9260a42ac3fb41d18a1e20ca0e7d04310b5073603f80328397367c2cd8cfb0dd507262208449016206a20e2c35506ad06fe28788f080ff127425e81c9035e06fc04e8e03039604fc19e849d1bc612ec2f1812900fe1f142e081c51bfe1c4c73741c9835e06fc04e8e03039604fc19e849d1bc612ec2f1807f0f8a27840f68e3c838b06bc19e849d0b824c7c0e482ce80ff0c442f9929900fe07141c0803d09de2fac03c8c96838b0d7c188811d038a010c0ab8e8505ba22fa03fc35f062229cc0e6803f008623740ab807f0d06381c6728d52839b0d7c53981c59c7229f20dfc49d097604a419e81cb16aa380c0d781cd037e0d440e78771038a3c441a981c31d124a320e7c49d076a12ea0e6c33d003e07141cb92370b4e203c0d68768827f3d947018747035e12742de856d072e04a48218db10bda465c33f92d7027d072e0c087468393376472241a58dde20f41088213186e119c391415199662fa40a88d6483130c3c6b3409d835e380c54d81891eca0ef41d68693039602743cf4189893a12f40d2904101f205cc19e8529055a0624757826a834b069419e87471eca0eb4349809d01f208b460e81c90b0a11b46e39299030e099a0d2ce8f1eca380c0d7849d208616f43a3856d07f60c2c2ee402f806200bc0d241cb8072072204ec09d2082069a0e4c22d034d071601d877d258d06be24e8fc5058e0b243a386cf035e027c3dc803b073a4bdc84241af9f8a0b1c16487470d9e171424e85810b0a0274114803b1eca0e5c82a84d708e6051c3a4858108e6060477941a9813e274a0d3c583108216120d2d1970075042e5e3838681ef03dc08541a3877e0ebc3cb83d90aee05dc5c440f7877600ca005c5c507b203dc2bb90ef002e0ebc1df81770016376c3b691cf018612520d0c06100aa10320cfc5c1191d066e61a808c83334b5465c8262832f12bc0194195940628720c9c349005506162548f4082c34b140b0417d838600ca0b7d2d9006505b686b91ee82d7006c15091f282cb245c151895a82c34184260415b9b3a1f5c0d4858282b316d4424414b82ae052c82188c08297052c006873502b200cc2838c3f119105660ac83690296003446888b5007a0d7c2988d7a82b3056c0ac803e82b700840b2815b02c105960a5803282c3052c006847b07c212740b09173091d058615381571a5617546d8888d05b236820adc14b06d221c20acc57b02ad052e0a588c50a22142c46386fb1191055e0ab88c519b2233c4688157118a05640b0803f0e1218146d985890b02143c00681c7119a170402d84a5253235a47b2815a82c3055c462931702b71444463415991a20d84467415791a2233c0a5800d0a0e1af4464414ba2e2231c7e0814a829f16cc822414b8a12232201fc043007e23a40a581e300b6028c47080330a123f04471414b804200fc47487c91172046c35288eb0b5e0df4461833311a603f4153836b1772224208dcdf90e0a4174168403f807e046c70788b8823700fc02185ef0042046c4488d1519be239a08dd115007f234c021811b057e23ac1a28021054e2cb444883450b6e00fc1b585890d463e642c18697198a230a08dc14f0296010c08d83371185053e469814b112222e42df804311d6046c46182c50042053c473858b0c05053e2ba92d7010a496c755913511c643fc28388e48237046c475414b8042010c46988eb0296078c222802d1185052e96b802d11ce1c444614149867e089a0a2c349236d05062978032804300843958141262e)))) (q (q (q (ReplayFast.packedGroup 6 0x2962e1833300360acc0b581e719ba05cc2ba8af7014a16242b581e71b362e9c33c833f0cca33040f99262814b096c698833f0526330204dc33301360ccc00d8173056605ac08a89df15f209a40f38cdd023614dc2a286790dee349c1798da108a6029208ac33306c21c0c384870d0cee199c3548115067e3a0c6d489c50b12044e0898582822b0b142e18cc1022a07cc2af821924c6078c3bf805b0a9a0f14432409b9476288404d899883072664563837d137105ce159816b1a5d053e6518198826b151c5cc83bb16c504be8ec898b0dea19dc8a64113843e453207fd1f123ca272205ecdfb0065028605e8b7d0142004c59c40bd94b203fc05e91df13ed03fe0508b3901fe04d42e587031c26044c5b2827105a9044e0519017104903fe0508b3916ee143498b8b64817b00dc8a180a1013a2ce2050c0bd16fa02842e787031c2603fc08981e3225e2962089c0ff131a02f45be80a10b9e1c0c709805b14b245d409740ff954e263405e8b7d0142173c3818e13029e044c52c805b006e27dc19980fe829f2c544c680bd16fa028438385ce825f00dc4fb411383c602f45be80a10b9e1c0c7098a591cfa0ccc57040bd817a15d44178b7708f626348218633162903fe8ed8ae0817b410c05e40d58f1e0f6c6cb40bd94b22c544c682a7017a240c03c80a101d22ddc2f680d508ee2d4c0cd85e317ba0acc86f82530b0503564818b15131a0a9c0748b7700f2167437b8665043a079c06a40ed866e43fa074c47b1db102f64c68b7b014202f45bb920b20862a9c58a81f7054e082c67b800124fa372205ec98d01420f84297847b017a27dc1508e370566350c2479171006502f623d852f16f6263405083e11c6e2c5415380bd1a863ac4402852d18de2a9c65c8e04817b14bc1f08037091d02ee6128d44814302ec0508b7d09c60a42050c98d0176028455380bd16ca13745bb85ed19be2dec52c8d1501ab4b644fb40bd9c0602ea050c8532416028205dc98d07c2214c481915509de13ac5b28b7d16ee410c2f685bd1eca2c5466f8b7b19ce0a9c5708bad09fa2a9a050c28716ee13745d28b6481270e7404f83f901261c4c2a440979a8a085468e409388724b2a048caa5131634544fa405f812223c402f88dd0e96024c01489050a0e240404ac4250142127c05e83b111264c7c39481df017d024e02f817d11b9024602f88dd0a1e070c48240839cfa052a02fc05f2462017c48091710a1223ea02fc90b00be055c912890500be055c28c81be80bf221c1a1804305822cb444d805f0d0623c202fc043068611141538e8303c61a9c288854d0c0a23ec1dd925f007d000e041800300be1c0c2e585b1063e16842e78361012e016c0f180ff03721eda041c00300be1c0c2e585b1063e173c1b08093012a020c3db809700b6078c01680ba8107000c02f870306c21e5202fc0d5010619dc02f8091012a3e6c3ba40838d2e19dc02f8091012a34ec08980831f361de2041c0e90226020c07681e31f9503b621786971a7612bc70982d5023a04ba074c1130d2e34ec0418e1301d21de4076912f035e1eea074c677000603a407f411382260354001808300b6384c33b81e3225e458407f87768227020c1e080831c26044c0f1839b05a904ce20f886882273f2c04140d580fe020e06a81130d2e00dc3d18d3b0105044e08981e302e604cc0a741738cee017c04880950f0a091414f875e829f1e043ba85090f0e1a5c69d853b0ef1044e34b800300b6044c099c091045a017a06ac511085e1a5c33b800300b6078c07f87850f4a34ec01687e6812f000c8779171105a138c422405f8006025c2e580030b5e1edc00185af0b661f7406a813300bd05360d780328267000c2d783330ff503560fc8003012e173c08e85af09621d1c42240bba1561fea04bc05f012e02ec3808da70266162406a87990f6e0514016879a81ab02ec38186971a7600b406a413381761c0c34b8133029904be3f1812f0fcd053604980950f321edc7cc83210f3504ce38186971a763e6406a40ff8122025412640bb80061c0c34b80bb0eee03fc02d80a302271dd43c28d3b0a121de429d878681ff1c0c70981e3225e1dd205dc7030cee024404a824d03c602ea076c1e300b6000a05dc003014605f204bc05f0e0619dc048809501761d3c07680970ee903b66f380490a1e00dc3d140bb8e060ccc34b8d3b0cee1d54076877903ce02ea076c6971a76035601b80290fc6143c00640bb81220254124405f8f3a017c3bd8091012a02ec3818677044e093202fc05f0006206c06a8abf067e15e46d440d581761c0c34b82228177000c1b0881a80bf1e743df80030122025405d877b029e19e434c824d0446078c02d80a305ba201c08f85090e72017c40540bb80061efc2d985cb0e061a5c11186a11016142403f8806812f0a84125408f80e2482c0214083805a1f8a001c0030106212c28588330a1245c441f4083811e19d473881cf0006205c0418093012a21bc7e787f702f620cc28885eb107d023e001808f0f22073c7e68816811f073c04b86a10006023c42540978006073c40b809701221fdc047884b10de0d0c05d8833016610948688c5b18d2113205dc00300fe144441f408f8006142403f883e8107000c42d81fd039e000c0418791011e1a843fb408f839e000c40b87b501061e4442d8093012a) (ReplayFast.packedGroup 6 0x4f44dc83432142006a09ecdb1007e17b40e641258b1616d490f410f815600fc896810f138a29d47d085ed0299043e00d858b054e166436986fc8157162c110803f024a44b4087858b015629d4162801b23de1bd437986771b4e4534808821f0291049608780ab024a006c2c5803f23de0a840f381030dea1bdc3798e130cca369c8ed82d124c6404455882bd03e60cfc89d41258b16180c00d410f821e162c2da803f142a04448218a2082230a8c960410f807e44b432c8a208157006c2da81f70b1647bc37b86f30d221b8c6d392010ab242942d183cb0a2a074204ad043007d02060558abf183e136a01fc095007e020400587090c0a1c0c33b810f0222078c00d8115a3de07d48dd411180b6028c0198a3321a2162401491d91441043e00d80f383ce03ca040c095007e2174087808103c6028c02b8e2f13aa1ecc4eb4081812a043c01f808113be16bc00d800b0e1a1aa43818e1305a2060c15e8333138a0a5c74181f303f1043e01f8081012a038400587031c26217408781e303da0772040c095007e266451d8111021e46fc070885d03da36541c383dd022a15140408125084620c208ac3dd18a21b642c48e6305e1044601f809501c22174028857d03da151c0d7810b145e28c2026c0a303c603f201fc103012a00fc00d8707259100fe026809502064b24088803f144206e44e2403f8e02369c3818697012a04543e481e300b6028c01b89d5107206ec01f4115933228ec0168a1505d60512088c13d2592162438185830b0219dc709821f22ea46ec0f1805b014610945194095947207fc04a807f09f102560ff8b29012a047428584f91f622cda04ac095022227740ff8b29238a0b5428586891c262cdc33d86a3048e04546cc821f067e12da0ffc1ff158a025483a85f3244a2cdc2849171165d07fe5a1809515ee0d0c34181ff13b902560e18b3d1052141c2878033166e025459441ffa4d601320fed26b003507e619f806a820b171c028857d0209077616882bd070d073e75581a6838f078c07a419d80163632069c0491cfa034a081c103140d066660a93170af9061e1a28f0682df15ec6fd4167a5221e7a09bc033161a2894020833d030e000c585800b0e1218143818697101205bc58286a1156a0df40f18137043e08a47c8816707a61d220b7d295006e0102089c5d5181501064e3818700062c2c00587030e1219dc302895d23de16240898a248007000c0cc8b088007000c2c58b0c8007000c585816f008105fe2df8dfa8083271c0208ab512ba47bc0bf86f48083000c58580ed0065000e586818705ae200c0058da90e120cfc3028041062a0b1400187ab138d000e878819d016e45f413982a508a2000c1a54041830e002c38486050082271c8f7895c80832ad40c3800b0e061a5c5868a2506fa3a140f1811d0082016a0c3c1a3161229dc0c381f712b9061e0e78afb03462c240c38af1161a071c37b86e30d2229dc2dc84770c9614542c585570ab2168c1e581d1a1d60b7a0e7c1a3161200dc4e38a7712ba3454512417394ee289415f818703462c242e38172837f0cdc39d41a383322c2c53b81a3144a06e63e481e3196a016a0d1ca25138e06645858a770b66172c3818e13197506666d28032830f061c0098b0a830f013c0f18a770f9228920bfce1323b628920b9c551161615f489887031c261164168416b995e281204bc097181504160428eaa80af38cc02d40178b8e015c04d400b8b9616c41b0800b1eca005c43584fc802f002c1b09171262e101405080170a162caa00bc00b0b9e0d84277850b1c0623ca005c5cb0b62173c1b0800b02d62e02005c00b067a05f42e785cb0b5a0d8400b8e7302860a2c68c810501c21fe2082c4a91b2a043a070c1ef20de016a00bc361006605cc050850907b2002c1b08847009e005c0828d948017173c2e585b106c2171c005817d0b9616842e7836102d605cc05091430a122c344f882a3130a294407082d921de16741fa8b3082e7173c1b08d5d192a39ca0b5c5cb0b62173c1b0890916de357428480a08237068c82840038d3a000a005cb8300162e0207dc1e3023619e437b80f50476078c079811b0e3603ec0b985830b1200a44b2816b190a0b140a441738476078c07980fb023619e410f8eab1d5a091c02e8061005205ac19b84110bc603fc2a085090a1611242608afa81f738847c4803301f63aac02e8061098103ee0f1811b0dee160c2c48597006616140b9847501f505ce2128fad12ee0eec00d40fb806621740d38173141203ea0b9c1a70b061614236885d03c6164c98680d902fe452c0b580290066459c40f416b92ca0df44a440f384d2046c2c486790225029605180328007000c316409b8b860b1417c833f06660acc04d85771a5e15bc708806681370b1417e8fc31752026c2e18333058a0be419f82fd1f8602942a68173098e0acc6d580671a522f541f683eb1925029604d85c306660acc16282f9067e0bf47e18545098e36ac0338d291a4e2f141f183e51ba2350a033c0f313a20a9c49140578136019c199801f00ae016c2a683c51c5e080c3f640678ac6170c1628f892076019c0ee8d5680af0294199815f05660b142af85c30ac6080c42e858102d64a045c4854d1b6e015c6ac4173858a386c69f416b9f12019c0ee8bc48137026c052ca39014a277208ac36b15ed)) (q (ReplayFast.packedGroup 6 0x267c01b925f147d002603880091a7e3f141b4800f008600544988079054e2924272801b17b900267e28009003101c600780190b7e05bc611919c801f003c701800f008f06f4019400f80e214bc01980a9008e003c03880190aea30542878a92801f01c429780a1001e02e4019400f808e003c07480a080e3003c0508019008e01c455085ed19be03a632c8aa280e301c4054c0b9014101c601980190bda011c1b48ff2801f006403885ed1b6201c40548047014226bc074800f13d103a600c85ed173a337c6e04071808e02840e689af00e202e629c8dfc815302840548895008e22f46f98020815308ec054803711d902a644a842f00fe23b428888f480e326bc4f4800f1129011e1b480190b7e011c038920b02de005405480ff112a0acc48d8079017227a4272851117ba066c4f140b98f1231aa054c07125b20062038c047039a00640388013002901c64f9836901fe03a2023c04700e20054048c013003101c60388091067e481c0968c150065024603880a1054608ec00c85bf06d20acc69a834301220cdc5c682c5101e0ca42a3854902ea08dc40a4071814200642bd8575002a01c405c8343012302a44a882d9232501c6151920704b611ec2c58b72808f0064905852f014216fc0b7801500e215d40488047131216d42c5811101da2542023c2a303ce01e410e86630cd2199c70986fd0d4e0b5492f8df5023e011a048c65911fd01c64178018808f384c33b824f05aa011c289401980e2024400c80f31286257c2d980a1025f061c73a40f38122006403880f314f24b243818e1300e202445139175139200dc016805b03c604ba079c0a1054e024400c83610e061c2438686770c0a1aa474d80f314da00b44d780f503ce2832079c2a70c5e024200cc0f30122002c3818e13006e00b402d81e3003204be0388a271cfa2ada00cc09100161c0c709803700b6078c09782a7003104be4988e7d12a100660488019001503ce048800b0e1a1aa403880f31392431448d40f38122002c38486050e0619dc079812f038e016a097c09100161c34354807101fe03cc1b580f7867e03da079c0710122289c079895e81ef217400587090c0a1c0c33b80f523b2078c2c4854d00ae2ec47178583178e170c0df8dad250901c6038802901ed01c609a802910ba04bc0488071027e26f419989af0f92078c02d854900ae2ec47178d870efa0b2c5ff413f825e00a4048807101420d843818709006619dc30280a30182078c07d8115128501c600a8071012104d6014812f012204d409f801500e307ac0388931197e267a09fc091014204bc09a83610e1218143818677009e078c4988115133d04f671080dd834e400406e8d2c826b00a404880a106fa02960f180a4825f024401b805b03c602840168029025e0df4565412f806e0124055c50f147d0246048813d00fe2d8a048c09115be02840558029162627d409e8b51025e11dc00a8135083a162c2da8110826b15dc09a412f93ea02ac0148b13054602840488adf19f23682055c13d22d90246050813d16a2024400a8477025e10742f2916d16c600a4055412f827a21346438b62812304f403d809120a22abc1df8eaa812304f403d821f014227d420e858b14ae04bc5898333012101ee2c281a70732109c012807b0a9904f601b89f50142213409e909121de0ee44c581e3083a122409f82a10b16166437a86f71c26199410c860901be2b7c73e8a56827b00dc4fa80a1109a05242a6813303c604f456f907502fe2c4c2f9804b01be2a941d08a5681bf0cdc16284db0652203c11a817101bd05fe09e8adf066e005401b89f51b860ccc5ba8aa514ae11ec4c582a1099245d209ec1490a9a078c00a803713ea04f419d8dc316ea11ec52b898b0542132473e413d806e05242a681e313ea04f40504149806e27d405083c102922b7c019802914ae474c09ec13d14ad05261e09075109a0ecc1e281bf067e00dc4fa925513160a8401985f11626096c0fa8ba6827f12045a6413d96260a8c5cd410f88ee0052081c57b02fd02ae8b0916a812b2174724405380a60aaa01fc00b0d820fda00dd27d1d2d005601f9043007e0054417801b0aea00fa00dc0ab15ea005401f80ab01da2b0c00d813d13b5006e04a834303fa006a04ac0ab168200546d2803e803700fc0558a371b4a005600a8103006602ac51b849d0d721e842508866802b040c055803f002a006c7078af480370254081801b0d7200cc00a87ff021e143c2508aee8037127401940158156005400d8ac3021e143c593851910c5006e0878033020600fc96b857521ca018460a929706da143c55d4015803600540f18033020602ac01f81e725ae06bc4ed4015803639f47098014821f00fc08180ab167600cc87283c1078e0ed4592836d14fd040e04a810315e6043c01f813f034615d460a850f15dd04fe39f810382062cfc087803f0aea00cc2878c151655040e0a48103068a00fc0198049057e04fc4ec8b2d00350526081801b068a33441538e830d4e1814299859c821f02ac0199171191102ae01f9043027a02ac57c80ab13be28ec00d810f03ce079407a410fa41a1bf2055c10f0156064c00d40ab821e02ac01f8149137244b44e2834517e90526087803f02920cd487f81cc82930b5c01f801b005644541c0410f815600fc09e810f20862712087c0ab021e) (ReplayFast.packedGroup 6 0x3e0138029004e010401b805b03de01947d0800f0a7e05a2007c003008200dc19e805b03de07b40f18d19001e002c3818e130a161424496897305aa04740b34065808200dc02d81e300ca0104013803700b607bc0f68fc902450106013800f00161c0c709804100b6078c036806525020af41688929126e045c486406da44a45840834065801e002c3818e130006142c4968e7d1299011619b82ff1e450106013800f0b8e010419b8065090e40648778bb103e23aac0224065801e009c02085c700ca0244036801681230b1400f85c70a922f9c0ea809b00db06f418940658082007c2e3857d1762003c19b82c517ce075c022c06500210106007800b0e1a1aa42b9800f008a03ec007800b008a1c3435480411e3e2592020c027001e16bc048894901460104284806d0006357443c4091801e002c38686a90b8e03dc8c640459226248c4c98910804f003c00587031c26171c01391b9014a034a013c00f0092002c3818e13066600340528e7c801f003c0e180910091003e013800f10ba00dc016805b03c601141308c97043e057405089250ba224e2050c63f0f92249c05080f3028902862c480f5015502460718944809b4c5c00e400f801e009e494893b19320242007c00f128e16bc04881e3004d011600e86930141003e2d98045121a0134007892e808b03043f78985001f01140074107800630ec91540ff9bce00ca07ec4ff000503a601180250472069a05fc99b1446285c64e8a46808b00cc02280bf0bfe03a207ac5b30c16367a079c5b30e321c6c38f86970d221aa48c681ca817f00cc02280bf068a36a42c4862f054e434494440e98b66182c38b40bf803e213c0bc83d31b2608d43a440458066489402282d701d200cc05f85ff063502fe34b86a3017d03a656d851115a2109401b8d2d012102fe05f851112f633ec56840bf930a33ec56d40bb854e482474140b983d2103400a40af85ee000a050cccf0776016c7d68e210356073a045c4db1bed01c62848984803706f400d801d02f9006e00e809103c6006c11d808b0b9e01c438187010e1a008434b8da70d1e1aa40508925126e24a42d990fb21c6072c2c480ab9f32249a050c5cf0e060284054c11f16d24462050c7c91281022e00a8091003a078c27784e30c8a1f2445d4071802a024400d85c70622078c2e787031c2601c403c80431cfa00b40ab407181162faa00dc5c70622024405480ab003635ac00a85450b9a401a00dc01d015602440f180a1026e006c05780b9140a28b42e787090c0a1c0c33b8511022a01c451140b9a2321a1408f88b6815f24fc4cb40a1803a02ac2e787090c0a1c0c70986770122078c07a80a113e222744d291011369028600e80ab0b9e1c0c33b87090c0a02440f180f50e1a1aa400a80af135a2654050811f111502be3e483451d062432055c5c7003a02440f18015194a235c08b81208153022c048401d9c0645c404885c7002a01fc00e8029091e02ac2a280a903ae0764045830f24b6160c6bc878f02761592055d171003a00a424785c7002a1304556830f015d007603f91710122171c00a8311003a123c05584c1155a02be83090068157123c1888015076a151405481d703b2022c92d8583034e30ac6bc846d1bc902a61e381f0803b01fc8b880911eca0ed41e381f1012215142e3831110ba075c0ea808b0566160c0d392511a5e162400e8c971b52019a050c2d521961a34277870d06c222fa048c0910006016c05180370a12028405489ad006600a40b981b3128102a605480a30122000c28480330b5e028c014812f02e502a6051809100061424050870d0d52016c01b89f1006600a478f817281430d8419c85ca8123016c2a480bf084a00dc29d828f03be1294868855b112501c6284800302f60b0c4a44027927603f4487401b8b5e16cc54040198a0e000a007c5090005002605783d48007006c001800f0616002478080188013024400a801b001200640388b11000623640138b0f09d611ec050858b0152257c8fe8cb0815317542fe865a80e3024400a80090036000c46c8027161e13ac00c8cdf1c2a4b5c045895f00f2044a013c0190006006c0078ff48007006c0048003037a2c3a001c01b00120064701850d0005006e8218018801f0064821800f00122034635400f803200244af8091002a006c46c8079001e289c001811f09ca47f431e8b9f1fce348c2a6401b801200649058b0f060e003c58885bf0122005423d801b1c06050c00180a109ba05642c58d650a2a021c6b6401b9bd20062007c0190aea0a1c00c8009001e000c048801512be15d451385bf11b201e408f91fd174604347f38d23004d003e00480190aea16fc60a8dfb22c900260508091002a003c00c8009141a0da41a2801b1c06292449882a7214229546d28575009211ec26e80bb1b21006e004836900323fd40078049003629247b283c10155006e00791408013003c3d480090b520b1c164801b0a9a24c415380711492144451f87cb039101c68ab87e08037003c00482c70b521ea45e38a3f003615142888a490d020c643cf401b8f520b1416482c70032152404288130f2e161412b83b50231002600d80190012482c083800f00320024905919c8037006400483070a9a43940fd8e1a8013003c0388015008600242a681e312620a9c03c821d0cc619a433b86fd01ea))) (q (q (ReplayFast.packedGroup 6 0x2ae21480028153148400140a782f2000a04cc4a50005020604c8080814b217443240a3806e01b403f80a18a22018202fc04d0a22012a000c00100bd0276000841c813700046c540958002057a048c00114e5022e0008abc810b00045a5407b80022a5a037c00113cd01b60008a4480cb000458040618002293a02ec0011539016e00089ee80b300044fd40578002273a02ac001140101460008792809f000458f404d80022d72025c00116e100fe0008ace805b00044e0402580022b6200cc0011365005e0008954802300044bc400f80022482006c00112c5002e4c1800180220034000800f14a200b4036800b0e02369c3848605002e293450c8037147a162c87887fd22fa467c28a813708ea1fcc024400d801a003e00c8010801b00fc0008011006e016c0f1802d002e003c1be8ad7009600340148025026d012e01f8017033a1c243028001005a004401b805b03c60df4564871515ad00fe0008011006e016c0f1802d002e06743818e1300fe46c2000c1970002002c3808da7002200dc0168017005200fc288808a807f000400587031c26004401b805b03c600b401f809b09ce02a201fc01100520cf42e38ca88003004400084af01fd00060088017006e016c00785c704c20c34128804d000215f42b4400187c20134007803f002e004401b805b03f6171c186800103ee0674384866704c2096412891a503c608ec016804b054e087462786f109ce45140ca8343142501360088017006e016c0fd85c7061a0004007803f03ee078c016816b15020df4532404b8022005c01b805b03f6171c1868001001e00fc0fb826104a200b41af8d250c7e0a9c540403f8022005c01b805b03f6171c186800104c20964128802d06be003c538806f18aa354c2be85450816100c6a58d4f07523532012c2a7016d0046008804d02fa171c0088017033a1c2430287031c2619dc02881e3041600b4007830d0002045402b89a303ee2652008c04b005a005c42e80511cf234b401282e106f2107c7c48011067636bc0dd8fe715d602c40568797038a0e2c7304011802e01447c4802d004a0de4696841f0b8e0044011808500c2017402c90191ba615f42448aeb07fe0364243852d21fa42a2008c02d002e014401282e11cf221742e387971d56160c008829500d50096016801700a204f4016801700a234b4012885d08561eca012c04b02fa005c028802d004a037402580332536012c2e3801700a200b40118dd3007e49f402a81e31cf2002c3818e13001e32a4189809b1cc249cc15e84e705a228948d881171339012e01680170b8e012c01280a31aaa066406e404b90ba0194051402d812a013c04e802d10ba02447108f89008a05c4025807b046e08d4755876d091a01540e081a107a211c2025c02d008a00a442e8337077204cc0258487041a037c80c8ead02b502762e3802d10ba025402783370bc638842f9837f037e008c07c8032812b0cdc00b85c7005a0254082857d0022160c04282950fad022e5218a47142e1ff4511406d802e003c5058a1905b6293202bd12f1cfa269a01fc0d91f664c3a013c2a1054e273200ec2a71351006e42e80c901b208d455940178b8e217400d85c3237e046c00e805b004e4c7c8f685ab25023cf46ca87d3034e339475580a100aa03a400b8333062643f46298ef10171009e00e801b00da002c3818e1310ba046c2d482c5004e1e5c1ee803f25ea016c0f18015001e171c8fe809b062613bc658403f80360b1c00e805b10ba046c03680271bce07c2013c2c5057a0054005870d0d521c2430287031c2619dc070802900b6078c00782d1022a02fc0738996803b006c036885d0236003c2e3801d004e008c1e280e100ae01640f1844908ea021c2d482bd106a120c05083cb18f6005400587031c260b44053864500f200fa043c09d0b8621742d5808b010d02862c8820521ed022e24585c3028e131c2418ab3164608d475e40878916001442e811b0b86021c97d82050ac60994241408790ba022c2c18745010d009e2e3801b00da027442e91bf001e028405280270a9a38bc5e387f90076360c11980ab098e19842d290d90c9902ae42e854d178e2ecc119811b002a458c2bf80ab0286051c26291fd090638d43f98555034902ae33085a509a606c41b88362814b02748df885d0a8a029416387970352179a052c85d023602742a28a990b8616ac5c481d725ce160c2ae80b90906051c0d685a4813b00148df885d0a8e02144c780eb02161fe492d8203018a05dc5d48bd10872130c33087f307560c4a036c85d003601b42a384fd006501b604e805b00da02948ac8032814b027402d806d00aa151442e801b0236339424780b880db027402d801b029a025403681ce8143157c1018a68813b006c00e8032812b3884717401d8272025200dc09d003a00cc00d809d809e2c1c0ea87e88137171c0ab8e7d008501b681d8e210f650196710881e801f003c0328019813a06bc00e400f8032016c036800f0a5e25d4048c17900890066007801900da003c297851880db003c2978033262e024402d81e300da003c00e800b0e06384c73e8956812301b40078693078200542a684e91be101b600785c700ca01b401b86930782305400e854d0afa170c2838c27000501b694e800e80cb05040074041899e000a013c85d00a238bc02b80ef0fd9) (ReplayFast.packedGroup 6 0x2f600289b68167001476f40b1800a343a056c00521bd02ae0028fb281530c1c00040a78bae0002051c5d5000102862f68000813f174c000409d8b7e000204dc5bd000102662dd8000812b001449d4093800a04da048c00512b5022e002835e810f001415c4085800a237a040c005145501fe002892880f700145164071800a236a037c575000101b600289a880d700144b040658af60002030c5db0001017e002899680bb0014489405b800a274202cc005111d015e0028a8080a700144a44051817a0002020c00500160104014404d800e0134019404f858a203c28480a6809733bc10b8d42808b050400280010016012402283070086012c027805100a501560008051009e012c0058045060e0014000804300a724bc06292d9056624341518d4280a30004027804b00160114183804300f20a9c000800523fa2f6c96c82b2809f000402585ed1c3a150c28a8633163a24d2026c82f0001012e0028001008a002c1838137000a24a4021804b018a01e48fe8c048097000400285ed1c3a150c24c8a2a808b00140058041837a0c2a01fc0010bda2152012c33d000a076c0a74017802e1c8400b802517f900b600085ed19be160420785f503a61972012c0050002007c4918067002617b466f89651db2088423a8589003616041e080710159007e96c8000803711242208e3f0f1e02e2009c0130001005e0038984802300141598d38801f043c521400d81c21c8a005c0011cca00a2002d0430001000e0868d228003001c0be800d00be000c00080ab00060014006801b1b6217cc000800f0a22049404e834301460044351800a80231a5c79b81c1036e087c723858280170d0c741800a8003003c0018005001a0214036803f00de36c42f9800105a5000e001800f826e00340074003801a005c001801b068649ac008401b804a144401f4017803600360018037001a007c030400d806e000c006801f00b5003601b80170006003473e8e130d4600b400fc509003d0036020801703ce00341a182a3193a096c35181910d2e4a3a020c037009e012c02a8509015a16042c48220805b00dc00b804b026e327402d40178006009401b8003011600b4151801705b2142402085988003047c0de800080831624071401180161444008401f815a01042c2828f0bea077c00f402f800e0502014c0070065007e04c911c80370284036400f8a220192003c74722e23d940078e0300364c5c00385450052062400f80e88053003c98b80070136007e0e183110125006e00d9317001e001c7018fcb0006007c014848f013600ba00fc00f00024c5c00f402f800205841878150803f001c1af83110122418453e401b800e38e200ccc6101b22e42007c00f1c062e742de8007093a0f7a007ce030b7a410c0038cdf0aea067c2f6874720d2151c2a4802f0e25001e36785c5035e12748bc89868007001c02e85090005001e00781e30d02014c42e854d078e3f2c00183370032472c09480068033003c0f1885d0a9a0f1c7e58681000605d4003400f90ba003c00c83c1033204cc00d80b28033014c007801f000605d442e849d06321b24003400f800600148b8850b00ca01b402683a122c201ea004c2a30d5219f47d78d9a800f00ec11b85830b0a11b406b4005813e014c19b80b100de0acc04a805700a2015406180050efa0b140408019061a0c94035400580a60cdc058806f001e027c05490ef0566001c00280c702e20d6c0228081061a00240448bb6800b014c058806f00b2027c00280510262006c1b2400780a6027c02a82b3012a015c0038019061a01ae1a28d24800f014c058806f00b2027c06180a900a201ac101807f000e021c22440c39c423932054c053066e027c02a8057012a003c04e90a105da0cfc05480188163142c00140ab8a22016a04fc1c300b3000c029805880bb002c025805300b60cdc150809f013a16d42c58033005204dc8c282ed067e0174054c2c5065240a4035409f800600cc285808510ba006c00287488007029c001401f803e0cdc2f1809f01b644ac1bf81bb06560b342d485a701963b3c2c0409f81b644ac19b846908d60dfc0dd832b059a438200fc0ef10ba02ca001c003013e030c06680cf01a2007c05880290fe9000e19b85e3015602a400185a906560cbc1468748800714fc00140a9815203ca055c3370bc603bc07580ab016211cc2c040ef866e08d4987832c81d717cc059c1b5069d020661682ff0a9901fe1d983c50c410166283805880a707346f380b302e2014c614835901023a5c60d405380fe1eac0e680b3058a029c6f380530e363e642c48509009604dc87d805c80a737e40e680a3057a02cc6f39123003e014a059c07f039a379c00f833701d602cc6e2818f037a441c2248c2d0efa3ef2075c0ef0a1603aa077c0ef01e7026400140ef839a379c32a40eb8a120212058c0a70161032e06d80cb01a2300a074c3bb1afd024e2ef800101d236e45f68d6b01a6054c6b0853d1902118c1cb8de51ade12e404981811ac603f427b8ccc81d3359c9628bed017e35aa073cbaf01a630da071c0ad0b0100561e6801481c30fa400a40df88fa005206ec3e7002903661f5801481a70fb400a407780ee0052064c3f3002901e603c8014818b139400a40c187ca005205fc3f5002902de26e80148007140400140b18a06000a056c4250005)) (q (ReplayFast.packedGroup 6 0x342c5807d0032079c83a8e1e80330044026800f19ae0274006401180220cfc007858b001a01040438019023e03ac37c901080230054007858b001a013466b801b00da00e4150816d096a12c4008854519c1006e007858b001a021c00c811f010603ac0f385990a121bd40578e1300c100660038cd700261544006801903c6079c02c80c500f2002c0238c0d186e47fc8d64019801a005c0b68058802f001c66b8013018a01e40058047177a47fc7c4903b0cd900560068d15019200ac16b90750179003e0048007001e024c00a8659137500560649074801f001c3888092801b00240098007002a0134031806f0f62005c0068029018e298c022800f00360f141d9803b15da061200bc0070066005c026806f054e00740118019010e010c04580e9019e02b4080810880330054026806f0032298a011c0350099008603c8021015a4c8460640219a8e390c5ee40158aa2007400b82a7009a00840328015004600946a34023800e013403280e9019e03c40398285001a082200ac017054e00740118cf703ee00545098087008647f40454015800e013400e8017054e00846a38551005e012406a8d3d002a00b49868d330afe347c32c834700d201dc06f8bdd00aa00d66e88dbf0a99008e0178049003e335a010c04d002e0a9c01780490aa200742c48065005a160c3c79029004249f4071402199ee154c69e401d800e005c01e804d00ca00d40108a51003a0314024808f013203b450f4021807a013403780170042021c2b080070042021c026806f00ca008c5268019016e0122011c659002d0086003803d002e01340378065008603144ce8659149900760038a5100ca02da00cc0170136284405d8475007d005e0098007007a017c03f82a1009a01bc0408cd7012601ec42b86f70de619946d390a50a2a005c10d80f5010e010c06280970f16008a00bc03d00be01fc026806f01020a8403d88570dee199400b81e30dc6162c2da8cd700ea01e410980430ab2021c1e5820b01cd005e01e805f00fe0a84026806f043a086403c80f5010e010a005c04d00ca002a004c04d01f200040048db1121900260008009002d0006003804d01f2005c01e806f0002024c48c898120ea16d42c58111129d00060038041010e00840268001007a007403280c5023e078c726806f19ae005c07c8033011a03dc0258027003241d405980b5122100660038041002e0134037803d010e335c000801d00ca008408f80c5011a00cc0f18e4d01ee012c013858b01f2178c83a82a30486014c73f86890c0a165c0c680188097001c0318c790006030200ec04d00ca001c01e8cd70082021c010800103c60134031801d023e031428880ef18f2000c2a6401d800e024c0288973021e3b62000c00700020b5c00e4001802e00f4000890d001301fc02582210b1624d2000c007001214440198017007a013407c805d012a02240488021023e0b5400086890d16031430286070096055403580c30bc6162c07b818b0b2e0364645405d800e002401e8cd7009a03e404e82a3121e41d4043805c813b42e416a84b1096a33842a28d388013001c00b803d012625040288919125e2e6c4a78337058a002437e8e290096260201ec03d0099026e508834501010266003807b1426005c5d68a6301e600ca04bc05f00fe0a84045c07917b9022604380948017058c00540878152002a031c09f0015012e037804a80bb017400b802100c62432041c05f023e0162031c911024e2462030c0830085012e003804a80a32e1c049404b81320142023c079173e2e5406280da807b002c0518db0807301b40f38094806b0a8c153890c8063001c0494027804e247c151806a804b39e47fc400d801a007604d801d00c2011c095400d813a014401c800d00de2bb4011c0c7006500360318023011200e401880b9004a00d4006809d0f2e00cc0508c210a86029c2a280ed03c202ac18084c50b5500d604c806f0ae100960318023011202e45a380310c8601bc00682010016028c0198c210a86083c6008e34801b008c006806301ba022401a8b47004a012c0668f2701490096006833f004a008c01c85e10fae03e48794025a0ea003603180230112022c02580b1007a018c01180890116012c06b800d2552190c66b8096801b018c01180dd0112022c0258545004a0032025c0d301f602fc0708bee804b32e406b80b1009600f406b8cb925aa021c5de8bd317ba08f401280bc810f036469e821719d9012e01e804b180900f606280b7007a06f4065400d8a8a022c03180230112002c051800d010e034e5f88d7301a635da006c08b00c6008c0448b4701fa03ec03180230112035c006803719ad03f604580bf01c22fbc043c0d7001a021c1418cd704be0f0a07dcbf301b235d206ec0630046022405c40c9800e0072060c0fb01822f7406e8d3c818303040648bd881f72f5c69b80d31a7103e6051800a80c70704014400d80c6003461b40f781423d9c07b40639c761c8c069806281ef2bb42a1401d814200ca000c10300010016002801c804f001401340ed81da000207ac00502d503ce6d28000811f023c00040f1800a40c2077c00502c9019e002806681d7001407840e9800a2012071c0051d2d036e0028ca681af001464b40d1800a32da067c0051d6103360028dec8197001458c40c78cba000201ec0050079) (q (ReplayFast.packedGroup 3 0x3a003c00711f1002600389ec800b001c56b4003800e00cc00f8007000a021c0018009001a335c033800b13e22274009811f018a003e63c8de30115002e003800d00060024002808703ce002c34486a705aa003c08f8f1f0125003e003800d00ce335c02688fd013a0212005c67b0c0a0452002c0c9000600240338005136a016c5d6907513850016003800300120034033804d19ae079c68a8a9f013a015a001c00d0002003c2c585510022004c0028087000601f419f83430016013c0a5400b818a0082001c007009a018c66b8013001a0344005811f008e005c0018c66800b004400a8019053e001200cc0c90022) (ReplayFast.packedGroup 2 0x13005206f4026806f000600140008007006e23ba003c003009a01bc0028511000d0006001800d000201c41538007009a335c44c81e701390016026806f00060014018803d004e002a002c00d000201e4014804d00de000c153800b007a002407282c101da0012005c00d0002047c062803d19ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30009 : (runProg 6 (evenMask 217) (s30009,get4 s30009 0) p30009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,(R Z5312 u127 127),Z954,Z954⟩,⟨Z1851,Z6866,Z1851,Z1851⟩,Z3328⟩,⟨⟨Z166,(R Z4760 u84 84),Z166,Z166⟩,⟨(R u7 Z1149 7),(R Z5442 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R (R Z7135 u28 28) u52 52),Z2057,Z2057⟩,Z3547⟩,⟨⟨(R u71 Z370 71),Z4881,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7590 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3858⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5152 u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1643,(R Z5846 u127 127),Z1643,Z1643⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7801 u52 52),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5340 u90 90),Z1044,Z1044⟩,⟨Z1902,Z6894,Z1902,Z1902⟩,Z3378⟩,⟨⟨Z247,(R Z4785 u90 90),Z247,Z247⟩,⟨(R u56 Z1195 56),Z5481,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2117 121),(R Z7217 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3614⟩,⟨⟨(R Z461 u14 14),(R Z5071 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1473 u61 61),Z5653,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2429,(R (R Z7650 u28 28) u52 52),Z2429,Z2429⟩,Z3895⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5201 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1703 65),Z6745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2941 57),(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4584,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5366 u90 90),Z1082,Z1082⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6957 u52 52),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3428⟩,⟨⟨(R u7 Z317 7),Z4813,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z5525,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7283 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3658⟩,⟨⟨(R u107 Z523 107),(R Z5092 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1554,(R Z5701 u127 127),Z1554,Z1554⟩,⟨(R u80 Z2500 80),Z7717,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z4020⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5233,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u114 Z1755 114),Z6807,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u121 (R u107 Z3058 107) 121),Z4322⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4671 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R Z5410 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z7018 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3506⟩,⟨⟨Z334,Z4839,Z334,Z334⟩,⟨Z1369,(R Z5565 u127 127),Z1369,Z1369⟩,⟨Z2255,(R Z7518 u108 108),Z2255,Z2255⟩,Z3756⟩,⟨⟨(R u80 Z583 80),(R Z5122 u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1602 u127 127),Z5763,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2647,(R (R Z7752 u28 28) u52 52),Z2647,Z2647⟩,(R Z4159 u84 84)⟩,⟨⟨(R Z859 u113 113),Z5258,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1818,Z6838,Z1818,Z1818⟩,(R u126 Z3203 126),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4432,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5316 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,Z6877,Z1860,Z1860⟩,Z3339⟩,⟨⟨(R Z190 u84 84),(R (R Z4767 u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),Z5447,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,Z7153,Z2069,Z2069⟩,Z3568⟩,⟨⟨(R u1 Z398 1),(R Z4897 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1439,Z5612,Z1439,Z1439⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7594 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3862⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5167 u84 84),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1650,Z6717,Z1650,Z1650⟩,⟨Z2825,(R Z7825 u52 52),Z2825,Z2825⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z5345 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z6898,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3385⟩,⟨⟨(R Z272 u14 14),(R Z4789 u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u56 Z1202 56),Z5489,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7238 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3619⟩,⟨⟨(R u78 Z473 78),(R (R Z5075 u84 84) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1495 u125 125),Z5661,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2438 107),(R Z7690 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z745 71),Z5209,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u50 50),Z6757,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u121 Z2963 121),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4631,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1099 u54 54),(R Z5374 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6971,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3443⟩,⟨⟨(R u71 Z321 71),Z4818,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5532,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2232 107),(R Z7322 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3670⟩,⟨⟨Z540,(R Z5102 u84 84),Z540,Z540⟩,⟨Z1566,Z5712,Z1566,Z1566⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7732 u52 52),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z4042⟩,⟨⟨(R u80 Z803 80),Z5239,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1760,Z6813,Z1760,Z1760⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u118 118),Z5420,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),Z7044,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3515⟩,⟨⟨(R u7 Z340 7),Z4847,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5579,Z1375,Z1375⟩,⟨Z2259,(R (R Z7529 u28 28) u52 52),Z2259,Z2259⟩,Z3764⟩,⟨⟨Z615,(R Z5128 u84 84),Z615,Z615⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨Z2658,(R (R Z7763 u28 28) u108 108),Z2658,Z2658⟩,(R Z4171 u84 84)⟩,⟨⟨Z885,Z5269,Z885,Z885⟩,⟨Z1823,(R Z6843 u28 28),Z1823,Z1823⟩,(R (R Z3233 u61 61) u64 64),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4443,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z5322 u90 90),Z971,Z971⟩,⟨(R Z1869 u108 108),Z6885,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3353⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4772,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5454,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,Z7158,Z2078,Z2078⟩,Z3575⟩,⟨⟨(R u65 Z424 65),(R Z5059 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1445 u84 84),Z5627,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7605,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3868⟩,⟨⟨Z705,(R Z5176 u84 84),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z6727 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2864 117),(R (R Z7844 u52 52) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1060,(R Z5353 u90 90),Z1060,Z1060⟩,⟨Z1925,Z6905,Z1925,Z1925⟩,Z3412⟩,⟨⟨(R u78 Z291 78),(R Z4797 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1229 u84 84),Z5509,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u46 Z2149 46),(R Z7248 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3635⟩,⟨⟨(R Z490 u90 90),(R (R Z5080 u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1499 u125 125),(R Z5671 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 Z2455 46),(R Z7696 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3990⟩,⟨⟨(R u71 Z751 71),Z5215,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z6775 u108 108),Z1743,Z1743⟩,(R u57 Z3020 57),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4647 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5381 u90 90) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6985,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3449⟩,⟨⟨(R u71 Z326 71),(R Z4825 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5541 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z7393 u52 52) u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3696⟩,⟨⟨Z555,(R Z5107 u84 84),Z555,Z555⟩,⟨Z1581,Z5730,Z1581,Z1581⟩,⟨Z2613,(R (R Z7737 u28 28) u108 108),Z2613,Z2613⟩,(R Z4130 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5246 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6822,Z1788,Z1788⟩,Z3102,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4751 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z5426,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z7097 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4857,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1381,Z5588,Z1381,Z1381⟩,⟨(R Z2264 u43 43),(R Z7568 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3825⟩,⟨⟨(R u78 Z628 78),(R (R Z5137 u84 84) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1633,(R Z5788 u127 127),Z1633,Z1633⟩,⟨(R Z2663 u113 113),(R (R Z7768 u28 28) u52 52),(R Z2663 u113 113),(R Z2663 u113 113)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5276 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,Z6851,Z1831,Z1831⟩,(R u126 Z3306 126),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4466 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5330 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1895 u53 53),Z6890,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z3372⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4779,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5465,Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R (R Z7168 u52 52) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3593⟩,⟨⟨(R u65 Z431 65),(R Z5063 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5637 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),(R Z7616 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3882⟩,⟨⟨(R u7 Z722 7),(R Z5196 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R Z5361 u90 90),Z1070,Z1070⟩,⟨Z1951,(R Z6922 u28 28),Z1951,Z1951⟩,Z3422⟩,⟨⟨(R u7 Z306 7),Z4801,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5514,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2171,Z7273,Z2171,Z2171⟩,Z3645⟩,⟨⟨(R Z515 u43 43),(R Z5088 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1541 126),(R Z5686 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7708 u108 108),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3999⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5223,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u114 Z1750 114),Z6799,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u57 Z3033 57),Z4314⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5396 u90 90) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3500⟩,⟨⟨(R u71 Z330 71),Z4830,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z5549,Z1358,Z1358⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7499 u52 52),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3749⟩,⟨⟨Z574,(R Z5115 u84 84),Z574,Z574⟩,⟨Z1590,(R Z5737 u127 127),Z1590,Z1590⟩,⟨(R Z2638 u52 52),(R Z7743 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5251,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),Z6832,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z3119 u122 122),Z4363⟩⟩,⟨⟨⟨Z161,(R Z4755 u84 84),Z161,Z161⟩,⟨(R u7 Z1143 7),Z5435,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),(R Z7124 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3530⟩,⟨⟨(R u71 Z366 71),Z4863,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R Z5597 u127 127),Z1389,Z1389⟩,⟨Z2332,(R Z7586 u52 52),Z2332,Z2332⟩,Z3829⟩,⟨⟨(R u78 Z635 78),(R Z5146 u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1639,Z5830,Z1639,Z1639⟩,⟨Z2700,(R Z7789 u52 52),Z2700,Z2700⟩,Z4199⟩,⟨⟨Z938,Z5293,Z938,Z938⟩,⟨Z1845,(R Z6859 u108 108),Z1845,Z1845⟩,Z3321,(R Z4418 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4429,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z5313 u90 90),Z958,Z958⟩,⟨Z1854,(R Z6870 u108 108),Z1854,Z1854⟩,Z3333⟩,⟨⟨Z185,(R Z4761 u84 84),Z185,Z185⟩,⟨(R u71 Z1158 71),Z5443,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z7141 u108 108),Z2058,Z2058⟩,Z3563⟩,⟨⟨Z387,(R Z4882 u127 127),Z387,Z387⟩,⟨Z1426,(R Z5607 u127 127),Z1426,Z1426⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7591 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3859⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5155 u84 84),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u80 Z1644 80),(R Z5852 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7808 u108 108),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4494,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),(R Z5341 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1903 117),Z6895,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3380⟩,⟨⟨(R Z268 u14 14),(R Z4786 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 Z1197 56),Z5483,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2119 121),Z7220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3615⟩,⟨⟨(R Z462 u14 14),(R (R Z5072 u84 84) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1475,Z5655,Z1475,Z1475⟩,⟨Z2431,(R (R Z7683 u52 52) u108 108),Z2431,Z2431⟩,(R Z3903 u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5203 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1706 u113 113),(R Z6746 u52 52),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u57 Z2946 57),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4586 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5368 u90 90),Z1088,Z1088⟩,⟨(R Z1972 u110 110),(R Z6961 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3430⟩,⟨⟨(R u71 Z318 71),Z4814,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5527,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2226 107),(R Z7285 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3661⟩,⟨⟨(R u107 Z529 107),(R Z5094 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1557,(R Z5707 u127 127),Z1557,Z1557⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7723 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z4022⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z5234 u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1756,(R Z6808 u28 28),Z1756,Z1756⟩,(R u121 Z3059 121),Z4330⟩⟩,⟨⟨⟨Z88,Z4702,Z88,Z88⟩,⟨(R Z1124 u118 118),(R (R Z5411 u90 90) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2010 71),Z7019,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3509⟩,⟨⟨(R u7 Z335 7),Z4841,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z5567,Z1370,Z1370⟩,⟨Z2256,(R Z7520 u52 52),Z2256,Z2256⟩,Z3757⟩,⟨⟨(R u80 Z589 80),(R Z5125 u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1603 u127 127),Z5766,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2649,(R (R Z7757 u28 28) u52 52),Z2649,Z2649⟩,(R Z4162 u84 84)⟩,⟨⟨Z864,Z5260,Z864,Z864⟩,⟨Z1819,(R Z6839 u28 28),Z1819,Z1819⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z5317 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1863,(R (R Z6879 u52 52) u108 108),Z1863,Z1863⟩,Z3341⟩,⟨⟨(R Z191 u84 84),Z4769,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1167 71),Z5449,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z7154 u108 108),Z2071,Z2071⟩,Z3569⟩,⟨⟨(R u65 Z415 65),(R Z4903 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5615,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7595 u28 28) u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3863⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z5170 u84 84),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u80 Z1651 80),Z6719,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u56 Z2830 56),(R (R Z7828 u52 52) u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4510 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z5347 u90 90),Z1054,Z1054⟩,⟨(R u117 Z1914 117),(R Z6899 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3386⟩,⟨⟨(R u78 Z287 78),(R Z4791 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1203,(R Z5493 u127 127),Z1203,Z1203⟩,⟨(R u121 Z2126 121),(R Z7244 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3620⟩,⟨⟨(R u78 Z479 78),(R (R Z5076 u84 84) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1496 u125 125),(R Z5662 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2440 107),(R Z7692 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z3980 u84 84)⟩,⟨⟨(R u71 Z746 71),Z5210,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u50 50),Z6759,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4643,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5375 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R Z6972 u28 28),Z1977,Z1977⟩,Z3445⟩,⟨⟨(R u71 Z322 71),Z4819,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2233 107),(R Z7356 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3689⟩,⟨⟨Z546,(R Z5103 u84 84),Z546,Z546⟩,⟨Z1574,Z5715,Z1574,Z1574⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7733 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z4044⟩,⟨⟨(R u80 Z809 80),Z5240,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1765,(R Z6814 u108 108),Z1765,Z1765⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4708 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u118 118),Z5421,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),(R Z7051 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3517⟩,⟨⟨(R u7 Z341 7),(R Z4848 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,(R Z5580 u127 127),Z1376,Z1376⟩,⟨Z2260,Z7547,Z2260,Z2260⟩,Z3787⟩,⟨⟨(R Z620 u14 14),(R Z5130 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5773 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2659,Z2659⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z887 u50 50),Z5270,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1825,(R (R Z6844 u28 28) u108 108),Z1825,Z1825⟩,(R (R Z3234 u61 61) u64 64),Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4450,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R Z5326 u90 90) u127 127),Z973,Z973⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,Z3355⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4774,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5456,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),(R Z7163 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3579⟩,⟨⟨(R u65 Z427 65),(R Z5060 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5630,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z7607,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3875⟩,⟨⟨(R u7 Z716 7),(R (R Z5177 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z6729 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7845 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z5355 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z6906,Z1928,Z1928⟩,Z3413⟩,⟨⟨(R u78 Z293 78),(R (R Z4798 u90 90) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5510,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2151,(R Z7252 u28 28),Z2151,Z2151⟩,Z3641⟩,⟨⟨Z493,(R (R Z5081 u84 84) u90 90),Z493,Z493⟩,⟨(R u126 Z1530 126),Z5680,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2456 46),(R Z7701 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3995⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5220,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u114 Z1744 114),Z6794,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 Z3022 57),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4648 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,(R Z5390 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1987 7),(R Z6988 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3489⟩,⟨⟨(R u71 Z327 71),Z4826,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5543,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7491 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3708⟩,⟨⟨Z561,(R Z5108 u84 84),Z561,Z561⟩,⟨Z1582,(R Z5731 u127 127),Z1582,Z1582⟩,⟨Z2632,(R (R Z7739 u28 28) u52 52),Z2632,Z2632⟩,(R Z4131 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5247,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),(R Z6825 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z3106,Z4351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4752 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z5429,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z7102,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3524⟩,⟨⟨(R u71 Z363 71),(R Z4858 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,Z5591,Z1384,Z1384⟩,⟨Z2295,(R Z7578 u28 28),Z2295,Z2295⟩,Z3826⟩,⟨⟨(R u78 Z629 78),(R Z5138 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u80 Z1635 80),Z5818,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2665 u113 113),Z7777,(R Z2665 u113 113),(R Z2665 u113 113)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z917,Z5285,Z917,Z917⟩,⟨Z1833,(R Z6852 u108 108),Z1833,Z1833⟩,(R (R Z3315 u120 120) u127 127),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4467 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5333 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1897 u53 53),(R Z6891 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3373⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4782,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1183,Z5466,Z1183,Z1183⟩,⟨Z2083,Z7203,Z2083,Z2083⟩,Z3594⟩,⟨⟨Z436,(R Z5065 u84 84),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),Z5645,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2426 u43 43),(R Z7623 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3883⟩,⟨⟨(R u7 Z723 7),(R Z5197 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4571,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5362 u90 90) u127 127),Z1076,Z1076⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,Z3424⟩,⟨⟨(R u7 Z308 7),Z4803,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5516,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7274 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3647⟩,⟨⟨(R Z517 u43 43),(R Z5089 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5688,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2488,Z7713,Z2488,Z2488⟩,Z4002⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5225,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u114 Z1752 114),Z6801,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u121 Z3046 121),Z4315⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4667,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R Z5398 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z7003,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3501⟩,⟨⟨(R u71 Z331 71),Z4833,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5550 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),(R Z7508 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3750⟩,⟨⟨(R u80 Z577 80),(R Z5116 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1591,Z5745,Z1591,Z1591⟩,⟨Z2644,(R (R Z7744 u28 28) u108 108),Z2644,Z2644⟩,(R Z4144 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1802 107),Z6834,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R Z3120 u108 108) u122 122),(R Z4366 u127 127)⟩⟩,⟨⟨⟨Z162,(R Z4756 u84 84),Z162,Z162⟩,⟨(R u7 Z1145 7),Z5436,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),(R Z7126 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3531⟩,⟨⟨(R u71 Z367 71),Z4866,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1390,Z5598,Z1390,Z1390⟩,⟨Z2336,Z7587,Z2336,Z2336⟩,Z3830⟩,⟨⟨Z641,(R (R Z5147 u84 84) u127 127),Z641,Z641⟩,⟨(R u80 Z1640 80),(R Z5831 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u114 Z2706 114),(R (R Z7792 u52 52) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4203⟩,⟨⟨Z940,Z5296,Z940,Z940⟩,⟨Z1847,Z6863,Z1847,Z1847⟩,Z3322,(R Z4419 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4430,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z5314 u90 90),Z961,Z961⟩,⟨Z1856,(R Z6874 u108 108),Z1856,Z1856⟩,Z3335⟩,⟨⟨(R Z188 u84 84),(R Z4763 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R Z7143 u52 52),Z2061,Z2061⟩,Z3564⟩,⟨⟨(R u1 Z389 1),Z4887,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z5609,Z1427,Z1427⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7592 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3860⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z5156 u84 84) u127 127),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u80 Z1646 80),(R Z5868 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7821 u52 52),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1047 u53 53),(R Z5342 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1905 117),Z6896,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3382⟩,⟨⟨(R Z269 u14 14),(R Z4787 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u56 Z1198 56),Z5486,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7227,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3616⟩,⟨⟨(R u78 Z467 78),(R (R Z5073 u84 84) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1485,Z5656,Z1485,Z1485⟩,⟨(R u107 Z2432 107),(R Z7688 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3915⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5207 u90 90) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,(R Z6754 u28 28),Z1712,Z1712⟩,(R u121 Z2956 121),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4587 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),(R Z5371 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6964,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3437⟩,⟨⟨(R u71 Z319 71),Z4815,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),Z5530,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2228 107),(R Z7287 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3663⟩,⟨⟨(R u107 Z535 107),(R Z5095 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1560,Z5709,Z1560,Z1560⟩,⟨(R u114 Z2602 114),(R (R Z7728 u52 52) u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z4030⟩,⟨⟨(R u80 Z801 80),Z5235,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u114 Z1757 114),Z6810,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u121 (R u107 Z3060 107) 121),Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4703,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u118 118),Z5418,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R Z7020 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3510⟩,⟨⟨(R u7 Z337 7),Z4842,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5570,Z1372,Z1372⟩,⟨Z2257,(R Z7522 u28 28),Z2257,Z2257⟩,Z3762⟩,⟨⟨(R Z596 u108 108),(R (R Z5126 u84 84) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1604 u127 127),(R Z5767 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2656,(R (R Z7759 u28 28) u108 108),Z2656,Z2656⟩,(R Z4163 u84 84)⟩,⟨⟨Z869,Z5261,Z869,Z869⟩,⟨Z1820,(R Z6840 u28 28),Z1820,Z1820⟩,Z3231,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4440,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z968 u84 84),(R Z5319 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u108 108),(R Z6880 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3351⟩,⟨⟨(R Z192 u84 84),Z4770,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1169 71),Z5452,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,Z7155,Z2074,Z2074⟩,Z3570⟩,⟨⟨(R u65 Z421 65),(R (R Z5057 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5616 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7596 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3864⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z5171 u84 84) u127 127),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u80 Z1652 80),Z6720,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2851 u53 53),(R Z7830 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4511 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z5351 u90 90) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,Z6900,Z1919,Z1919⟩,Z3388⟩,⟨⟨(R u78 Z288 78),(R Z4792 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1210,(R Z5502 u127 127),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z7246 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3632⟩,⟨⟨Z481,(R (R Z5077 u84 84) u90 90),Z481,Z481⟩,⟨(R Z1497 u125 125),Z5665,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2451 u127 127),(R (R Z7693 u28 28) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3983⟩,⟨⟨(R u71 Z748 71),Z5212,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R Z6760 u108 108),Z1740,Z1740⟩,Z3018,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5377 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z6978 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3446⟩,⟨⟨(R u71 Z324 71),Z4821,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z5535,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2234 107),(R (R Z7360 u28 28) u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3690⟩,⟨⟨Z548,(R Z5104 u84 84),Z548,Z548⟩,⟨Z1578,(R Z5716 u127 127),Z1578,Z1578⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7734 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,(R Z4046 u127 127)⟩,⟨⟨Z811,Z5242,Z811,Z811⟩,⟨Z1771,(R Z6816 u52 52),Z1771,Z1771⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4343⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5423,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z7066 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3519⟩,⟨⟨(R u7 Z344 7),Z4851,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R Z5586 u127 127),Z1378,Z1378⟩,⟨Z2261,(R Z7548 u108 108),Z2261,Z2261⟩,Z3789⟩,⟨⟨(R Z621 u14 14),(R Z5131 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5781,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u113 113),(R (R Z7765 u28 28) u108 108),(R Z2660 u113 113),(R Z2660 u113 113)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u114 Z897 114),Z5272,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1827,(R (R Z6846 u28 28) u52 52),Z1827,Z1827⟩,(R u126 Z3302 126),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4462,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R Z5328 u90 90),Z976,Z976⟩,⟨Z1893,Z6888,Z1893,Z1893⟩,Z3357⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4776,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5457,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R Z7165 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3589⟩,⟨⟨(R u65 Z428 65),(R Z5061 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5631 u127 127),Z1447,Z1447⟩,⟨Z2401,Z7613,Z2401,Z2401⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R Z5193 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6737,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2888 56),(R Z7848 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4560,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5356 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6910,Z1931,Z1931⟩,Z3415⟩,⟨⟨Z296,Z4799,Z296,Z296⟩,⟨(R (R Z1231 u84 84) u120 120),Z5511,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u46 Z2154 46),(R (R Z7253 u28 28) u108 108),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3642⟩,⟨⟨Z499,(R (R Z5083 u84 84) u90 90),Z499,Z499⟩,⟨(R u126 Z1535 126),Z5682,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2459,(R Z7703 u52 52),Z2459,Z2459⟩,Z3996⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5221 u127 127),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u114 Z1746 114),Z6795,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u57 Z3029 57),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5392 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6992 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3495⟩,⟨⟨(R u71 Z328 71),Z4827,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5544,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7494,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3729⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5113 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1584,Z5733,Z1584,Z1584⟩,⟨(R Z2634 u52 52),(R Z7740 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4135 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5248,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),(R Z6829 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3115,Z4352⟩⟩,⟨⟨⟨Z141,(R Z4753 u84 84),Z141,Z141⟩,⟨(R u7 Z1139 7),Z5431,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z7116 u52 52),Z2030,Z2030⟩,Z3527⟩,⟨⟨(R u71 Z364 71),Z4860,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,Z5593,Z1385,Z1385⟩,⟨(R u46 Z2304 46),Z7581,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3827⟩,⟨⟨(R u78 Z631 78),(R Z5140 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1637,Z5821,Z1637,Z1637⟩,⟨(R u114 Z2694 114),(R Z7778 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4191 u90 90)⟩,⟨⟨Z924,Z5290,Z924,Z924⟩,⟨Z1836,Z6856,Z1836,Z1836⟩,Z3318,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5335 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1899,Z6892,Z1899,Z1899⟩,Z3375⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4783 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1191 56),Z5471,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7204,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3611⟩,⟨⟨Z440,(R Z5066 u84 84),Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5646 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2427 u43 43),(R (R Z7628 u52 52) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3884⟩,⟨⟨(R u7 Z725 7),(R Z5198 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6743,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z35,Z4582,Z35,Z35⟩,⟨Z1077,(R Z5363 u90 90),Z1077,Z1077⟩,⟨Z1957,Z6947,Z1957,Z1957⟩,Z3425⟩,⟨⟨(R u7 Z315 7),Z4805,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5519,Z1235,Z1235⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7276 u52 52),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3649⟩,⟨⟨(R Z518 u43 43),(R Z5090 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5691,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u80 Z2489 80),(R Z7714 u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z4004⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5227,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1753,(R Z6802 u108 108),Z1753,Z1753⟩,(R u121 (R u107 Z3047 107) 121),Z4318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5401 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z7016,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3503⟩,⟨⟨(R u71 Z332 71),Z4836,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5559,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,(R Z7512 u28 28),Z2253,Z2253⟩,Z3752⟩,⟨⟨(R u80 Z578 80),(R Z5117 u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1600,(R Z5752 u127 127),Z1600,Z1600⟩,⟨Z2645,(R Z7749 u28 28),Z2645,Z2645⟩,(R Z4147 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5256,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),(R Z6835 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z3121 u108 108) u122 122),(R Z4367 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4757 u84 84),Z163,Z163⟩,⟨(R u7 Z1146 7),Z5438,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2049 56),(R Z7130 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3534⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4867 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1391,Z5600,Z1391,Z1391⟩,⟨Z2339,(R Z7588 u28 28),Z2339,Z2339⟩,Z3832⟩,⟨⟨Z644,(R Z5149 u84 84),Z644,Z644⟩,⟨Z1641,(R Z5837 u127 127),Z1641,Z1641⟩,⟨(R (R Z2717 u84 84) u120 120),Z7798,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4206⟩,⟨⟨Z942,(R Z5297 u127 127),Z942,Z942⟩,⟨Z1848,Z6864,Z1848,Z1848⟩,Z3323,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4431,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5315 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1857,(R Z6876 u52 52),Z1857,Z1857⟩,Z3337⟩,⟨⟨Z189,(R Z4766 u84 84),Z189,Z189⟩,⟨(R u71 Z1163 71),Z5446,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,Z7147,Z2067,Z2067⟩,Z3566⟩,⟨⟨(R u1 Z392 1),Z4896,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1430,Z5610,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z7593 u28 28) u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3861⟩,⟨⟨(R u78 Z683 78),(R Z5165 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u80 Z1649 80),Z6713,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7823 u108 108),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1049 u53 53),(R Z5344 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1909 117),(R Z6897 u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3384⟩,⟨⟨Z270,(R Z4788 u90 90),Z270,Z270⟩,⟨(R u56 Z1200 56),(R Z5487 u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7236 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3617⟩,⟨⟨Z470,(R (R Z5074 u84 84) u90 90),Z470,Z470⟩,⟨Z1487,Z5658,Z1487,Z1487⟩,⟨(R u107 Z2434 107),(R Z7689 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3955⟩,⟨⟨(R u71 Z742 71),Z5208,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z6755,Z1734,Z1734⟩,(R u121 Z2957 121),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4588 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5372 u90 90) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6969 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3441⟩,⟨⟨(R u71 Z320 71),Z4816,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5531 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),(R Z7290 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3665⟩,⟨⟨(R u107 Z538 107),(R (R Z5101 u84 84) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1563,Z5710,Z1563,Z1563⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7729 u108 108),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z4031⟩,⟨⟨(R u80 Z802 80),Z5237,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u114 Z1758 114),Z6811,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z3071,Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u118 118),Z5419,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),(R Z7043 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3512⟩,⟨⟨(R u7 Z338 7),Z4844,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z5571 u127 127),Z1373,Z1373⟩,⟨Z2258,(R (R Z7527 u28 28) u108 108),Z2258,Z2258⟩,Z3763⟩,⟨⟨Z599,(R Z5127 u84 84),Z599,Z599⟩,⟨(R Z1605 u127 127),Z5769,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2657,(R (R Z7761 u28 28) u52 52),Z2657,Z2657⟩,(R Z4170 u84 84)⟩,⟨⟨Z875,Z5266,Z875,Z875⟩,⟨Z1822,(R Z6841 u28 28),Z1822,Z1822⟩,(R (R Z3232 u61 61) u64 64),Z4383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4442,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5320 u90 90),Z969,Z969⟩,⟨(R Z1868 u108 108),Z6884,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3352⟩,⟨⟨Z194,Z4771,Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5453 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R Z7156 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3572⟩,⟨⟨(R u65 Z422 65),(R Z5058 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5625,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7603 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3866⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5173 u84 84),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1659,Z6724,Z1659,Z1659⟩,⟨(R u117 Z2863 117),(R Z7835 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4535,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5352 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6903,Z1924,Z1924⟩,Z3390⟩,⟨⟨(R u78 Z290 78),(R Z4794 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1222,(R Z5508 u127 127),Z1222,Z1222⟩,⟨Z2136,Z7247,Z2136,Z2136⟩,Z3633⟩,⟨⟨(R u78 Z484 78),(R (R Z5078 u84 84) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1498 u125 125),Z5670,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2454,(R (R Z7695 u28 28) u52 52),Z2454,Z2454⟩,(R Z3988 u90 90)⟩,⟨⟨(R u71 Z749 71),Z5214,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1741 114),Z6772,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u57 Z3019 57),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4646 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5380 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6982 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3447⟩,⟨⟨(R u71 Z325 71),Z4824,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1282 u90 90),Z5540,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2235 107),(R Z7381 u52 52),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3691⟩,⟨⟨Z550,(R Z5105 u84 84),Z550,Z550⟩,⟨Z1580,Z5725,Z1580,Z1580⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7736 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),Z5245,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),Z6818,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4731 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z5424,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z7090,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3521⟩,⟨⟨(R u71 Z361 71),Z4854,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z5587,Z1379,Z1379⟩,⟨Z2262,(R Z7557 u108 108),Z2262,Z2262⟩,Z3823⟩,⟨⟨Z625,(R Z5136 u84 84),Z625,Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5782 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u113 113),(R (R Z7766 u28 28) u52 52),(R Z2661 u113 113),(R Z2661 u113 113)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u114 Z909 114),Z5275,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1829,Z6849,Z1829,Z1829⟩,(R u126 Z3303 126),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4463,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z5329 u90 90),Z982,Z982⟩,⟨(R Z1894 u53 53),Z6889,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3359⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4777,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,Z5462,Z1177,Z1177⟩,⟨(R Z2081 u120 120),(R Z7167 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3591⟩,⟨⟨(R u65 Z430 65),(R Z5062 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5636,Z1461,Z1461⟩,⟨Z2404,(R Z7614 u108 108),Z2404,Z2404⟩,Z3881⟩,⟨⟨(R u7 Z720 7),(R Z5195 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z6738 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z7851 u52 52) u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4562,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z5358 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R Z6915 u52 52),Z1937,Z1937⟩,Z3420⟩,⟨⟨(R u7 Z304 7),Z4800,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u120 120),Z5513,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2160 u58 58),(R Z7261 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3644⟩,⟨⟨Z514,(R (R (R Z5087 u84 84) u90 90) u127 127),Z514,Z514⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5685,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u46 Z2465 46),Z7705,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3998⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5222,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1749,(R Z6796 u28 28),Z1749,Z1749⟩,(R u57 Z3031 57),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4655,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R Z5395 u90 90),Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R (R Z6997 u28 28) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3498⟩,⟨⟨(R u71 Z329 71),Z4828,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5546,Z1341,Z1341⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7497 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3732⟩,⟨⟨(R u80 Z573 80),(R (R Z5114 u84 84) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1585,Z5736,Z1585,Z1585⟩,⟨(R Z2635 u52 52),(R Z7741 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5250,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z6831,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z3118 u108 108) u122 122),Z4362⟩⟩,⟨⟨⟨Z160,(R Z4754 u84 84),Z160,Z160⟩,⟨(R u7 Z1141 7),Z5433,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),(R Z7118 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3528⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4861,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1388,Z5596,Z1388,Z1388⟩,⟨Z2310,(R Z7584 u108 108),Z2310,Z2310⟩,Z3828⟩,⟨⟨(R u78 Z632 78),(R Z5141 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u80 Z1638 80),(R Z5822 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u114 Z2695 114),(R Z7787 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4195⟩,⟨⟨Z926,(R Z5291 u127 127),Z926,Z926⟩,⟨(R Z1843 u52 52),Z6858,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3319,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4474,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z5339 u90 90) u127 127),Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z6893,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3376⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4784 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R Z5472 u127 127),Z1193,Z1193⟩,⟨(R u121 Z2115 121),Z7208,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3613⟩,⟨⟨Z456,(R Z5068 u84 84),Z456,Z456⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5652 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R Z7639 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3886⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5200 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),(R Z6744 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2940 57),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4583,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5365 u90 90),Z1079,Z1079⟩,⟨Z1963,(R Z6955 u108 108),Z1963,Z1963⟩,Z3427⟩,⟨⟨(R u7 Z316 7),(R Z4812 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5522,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7281 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3651⟩,⟨⟨(R Z519 u43 43),(R Z5091 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z5692 u127 127),Z1553,Z1553⟩,⟨(R u80 Z2490 80),(R Z7716 u52 52),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z4010⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z5228,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u114 Z1754 114),(R Z6804 u52 52),(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u121 Z3048 121),Z4319⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4670 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R (R Z5402 u90 90) u127 127),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z7017,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3505⟩,⟨⟨(R u71 Z333 71),(R Z4837 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5564,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z7515,Z2254,Z2254⟩,Z3754⟩,⟨⟨Z580,(R Z5119 u84 84),Z580,Z580⟩,⟨(R Z1601 u127 127),Z5761,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2646,(R (R Z7750 u28 28) u108 108),Z2646,Z2646⟩,(R Z4151 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5257 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z6837 u52 52),Z1814,Z1814⟩,(R (R Z3123 u108 108) u122 122),Z4371⟩⟩,⟨⟨⟨Z164,(R Z4758 u84 84),Z164,Z164⟩,⟨(R u7 Z1148 7),Z5441,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R (R Z7133 u28 28) u108 108),Z2052,Z2052⟩,Z3546⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4878,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1392,Z5601,Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7589 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3854⟩,⟨⟨Z651,(R Z5150 u84 84),Z651,Z651⟩,⟨(R u80 Z1642 80),Z5845,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u117 Z2761 117),(R Z7799 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4208⟩,⟨⟨Z943,Z5305,Z943,Z943⟩,⟨Z1850,(R Z6865 u108 108),Z1850,Z1850⟩,Z3326,Z4424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30009 ok30009)
