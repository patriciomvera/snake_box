import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 7305703374689027883040) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1117021359777448042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520195) (lf 1053942375477051446) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962027) (lf 5682263782215928414216) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 900799099506311300) (lf 100064886702104) (lf 8781559999676346351658) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1117002666804314136) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 9150593969139103825978) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 8191264170624869285896) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 1080958477629521964) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 105558753935400) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 9150566955237920948296) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 7305586274501646270484) (lf 3449251) (lf 3449251))) (node (node (lf 4093911067) (lf 981894679258415176) (lf 4093911067) (lf 4093911067)) (node (lf 12550856863) (lf 7379562415175108132908) (lf 12550856863) (lf 12550856863)) (node (lf 15504007331) (lf 9150621011627589025888) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7453232285785140805654) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3539307) (lf 8191291205416773091360) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 819749693805658136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 8634103147273783115830) (lf 13490512069) (lf 13490512069)) (node (lf 893029) (lf 7305586267904576503816) (lf 893029) (lf 893029))) (node (node (lf 368653) (lf 126450682494987) (lf 936856486981271620) (lf 368653)) (node (lf 7449485359) (lf 1053962166686400536) (lf 7449485359) (lf 7449485359)) (node (lf 7583965257) (lf 8633977051981774651456) (lf 7583965257) (lf 7583965257)) (node (lf 1728691) (lf 5682272791614206427148) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 12013723795) (lf 12013723795)) (node (lf 1396146124410372118) (lf 119852807913512) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 999920078253801626) (lf 126450683002964) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 7305631310497920057364) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 125353386082388) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 1053936877918912556) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 909801899774525448) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473729) (lf 7674728322658879438870) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3473779) (lf 7674755351953225105444) (lf 2483200005)) (node (lf 32438613270563) (lf 1035927976698888216) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646729) (lf 900822185693216826) (lf 1646729) (lf 1646729)) (node (lf 13503521126143666798638) (lf 7674566185375712411656) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187975) (lf 9328820264) (lf 8191291228506517274698) (lf 1187975)) (node (lf 62126769446959) (lf 1117021358502264856) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023607) (lf 6125039685380314759180) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 102263641784378) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 1080983764853276712) (lf 12953526455) (lf 12953526455)) (node (lf 15101321423) (lf 1117019159478976596) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 7453277320681902964756) (lf 3440925) (lf 3440925))) (node (node (lf 6510092321) (lf 126453166162006) (lf 6510092321) (lf 6510092321)) (node (lf 14161633475) (lf 8855491092258906521644) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 101165808181280) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 6272640667264605274138) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 3441021) (lf 7674728331454972461094) (lf 319495)) (node (lf 8633913990596238000266) (lf 105558753935384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7315480645) (lf 1116994970223018042) (lf 7315480645) (lf 7315480645)) (node (lf 1974385) (lf 7305703361494888349704) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 864785695515344940) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1026920777309929512) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685190164) (lf 1026930672914825288) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1711434936395595836) (lf 882806691430170636) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1269787) (lf 105562176667712) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 7379517379178834346028) (lf 12550758555) (lf 12550758555)) (node (lf 15101304993) (lf 1117019159478976598) (lf 15101304993) (lf 15101304993)) (node (lf 3424553) (lf 6051225692985136201750) (lf 3424553) (lf 3424553))) (node (node (lf 6644097059) (lf 1080987064931844192) (lf 6644097059) (lf 6644097059)) (node (lf 1026930679425286276) (lf 8486367065097252634678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131956832239816) (lf 107764488560708) (lf 131956832239816) (lf 131956832239816)) (node (lf 3359067) (lf 7674737332057157451802) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 909828290536620064) (lf 155659)) (node (lf 11611185285) (lf 102258474024984) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 1008906378532274230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458690218) (lf 6493920521460625080328) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 106507) (lf 109960223064088) (lf 936849889374634032) (lf 106507)) (node (lf 97318390243469) (lf 128649974677528) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 9150611983537613340730) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 5903624713299868942348) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 837769595309211702) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 1080969471201902632) (lf 12416606373) (lf 12416606373)) (node (lf 12765696389844702937114) (lf 8634103157169387765832) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 5903651739295679725588) (lf 3383707) (lf 3383707))) (node (node (lf 2214764557) (lf 1035937874518523976) (lf 2214764557) (lf 2214764557)) (node (lf 1499311) (lf 8486367059599694495788) (lf 1499311) (lf 1499311)) (node (lf 1876069) (lf 9150621013826612281444) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 7453250300183650320406) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3309935) (lf 7453232293481722200100) (lf 1335435)) (node (lf 1035927981061849222) (lf 1008900880973791256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 8855473083357955145782) (lf 14027399367) (lf 14027399367)) (node (lf 15906726117) (lf 5903651732698609958920) (lf 15906726117) (lf 15906726117))) (node (node (lf 94567664820362) (lf 131950455947288) (lf 936857586492899398) (lf 94567664820362)) (node (lf 11879702699) (lf 1035951066443415576) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192721) (lf 981890277923520576) (lf 62128917192721) (lf 62128917192721)) (node (lf 958549) (lf 828744804203675660) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 1053942375476805639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759362191382) (lf 128649974677544) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15034196186) (lf 1026940568519524436) (lf 15034196186) (lf 15034196186)) (node (lf 3277079) (lf 6125057704176870785044) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 131950724382804) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1080958476085805100) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 765688910319009804) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 8781559988681230073878) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 7453250308979743342630) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 864793387331960856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7181393995) (lf 8412616119798322495546) (lf 7181393995) (lf 7181393995)) (node (lf 16175194347) (lf 828752500516749320) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302667) (lf 123154362794024) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 900814488306286632) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 7453205258689818394636) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819742003734659206) (lf 1008908580441292858) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1080987063388209192) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1026940568519524438) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 999900282278887444) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 136348502523990) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778560579) (lf 7379535399074901999670) (lf 6778560579) (lf 6778560579)) (node (lf 16175128805) (lf 909815093914058784) (lf 16175128805) (lf 16175128805)) (node (lf 3244369) (lf 7453250302382673575962) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 3383707) (lf 7453277332776530870314) (lf 1368199)) (node (lf 33538393350187) (lf 1026926274868150296) (lf 33538393350187) (lf 33538393350187)) (node (lf 1495254455284219916) (lf 1053944574500323386) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1657386792527724592) (lf 891813890416492552) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3288473609) (lf 94567328809004) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1116992771199516712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 1117002666804412488) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023663) (lf 7305793435686459179020) (lf 2023663) (lf 2023663))) (node (node (lf 32437673615379) (lf 1035933474257109003) (lf 32437673615379) (lf 32437673615379)) (node (lf 499771) (lf 8855256905078282829868) (lf 499771) (lf 499771)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7453178242589612261398) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 1053967666459263076) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 900819986804178998) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 936859781019861066) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 6125057710773940551712) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 7305793446681575456800) (lf 548883)) (node (lf 1368103) (lf 5771690008) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1116992771199778870) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7453151213295266594824) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 9328836632) (lf 7453376415266868084784) (lf 1155211)) (node (lf 792728653582860428) (lf 123151745466392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 9150639005135377612858) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 6493920523659648335884) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 100064618512438) (lf 1812127763) (lf 1812127763)) (node (lf 12349489316) (lf 981894675969933352) (lf 12349489316) (lf 12349489316)) (node (lf 122610379350219) (lf 8855473093253559795784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 828747003763834900) (lf 3260681) (lf 3260681))) (node (node (lf 1279055281267048460) (lf 1117002667811340360) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1441187618913386528) (lf 900814489246040108) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 107598678076771388835266596) (lf 8855491124144743727206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 7453277321781414592534) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3441009) (lf 7674638258362913259556) (lf 1597603)) (node (lf 22542605918217) (lf 1080958476085461016) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 9150666024534118629430) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 7453178234893030866952) (lf 15906676909) (lf 15906676909))) (node (node (lf 253963) (lf 100064618266664) (lf 999910180299456586) (lf 253963)) (node (lf 11745452199) (lf 1035953265466703896) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353743) (lf 1080969471202066496) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 6051225687487578062860) (lf 8121147447) (lf 8121147447))) (node (node (lf 10000416900) (lf 1080963975187660854) (lf 10000416900) (lf 10000416900)) (node (lf 12416639127) (lf 123151745466408) (lf 12416639127) (lf 12416639127)) (node (lf 53332690001951) (lf 1026943867054456916) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490073) (lf 7674584206371291693076) (lf 3490073) (lf 3490073))) (node (node (lf 1302679) (lf 119855827861590) (lf 1302679) (lf 1302679)) (node (lf 6644359235) (lf 8855446056262632734764) (lf 6644359235) (lf 6644359235)) (node (lf 15504007367) (lf 720658412006014998) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 6493974574551758274586) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 8781442903887011250214) (lf 11074117765)) (node (lf 129204227498147) (lf 981886979388424216) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 9150485882748046737466) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194319) (lf 7305658325498614562824) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433735) (lf 128652189450280) (lf 1433735) (lf 1433735)) (node (lf 62126769446929) (lf 1053936877918584872) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107619411) (lf 9150611986836148224064) (lf 6107619411) (lf 6107619411)) (node (lf 2039993) (lf 828753600296828940) (lf 2039993) (lf 2039993))) (node (node (lf 819742003734659206) (lf 1053944576446644282) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 1117018059967332392) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556703776) (lf 1117012562409111638) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162407) (lf 7674737328758622568468) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453079184) (lf 1080983766665396314) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042054213) (lf 8412553067204515938358) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128777) (lf 792724801734443046) (lf 16175128777) (lf 16175128777)) (node (lf 3424597) (lf 7453277323980437848090) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134926016521) (lf 109960223064075) (lf 936849888971980842) (lf 40134926016521)) (node (lf 33538124898317) (lf 109956800512024) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465223) (lf 8412697184591615311930) (lf 5436465223) (lf 5436465223)) (node (lf 16175194289) (lf 1071957875511640072) (lf 16175194289) (lf 16175194289))) (node (node (lf 5436219409) (lf 1008900883591462956) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880016) (lf 981886979388424232) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12618104419007622332438) (lf 1035937872303800392) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 7674755338759085572108) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 109956800512007) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953542839) (lf 837764094328520748) (lf 12953542839) (lf 12953542839)) (node (lf 6778806307) (lf 9150612001129799385178) (lf 6778806307) (lf 6778806307)) (node (lf 3326251) (lf 8191075027137100775446) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 1053968763756265483) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 8486403093894271664182) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 6272523563778688778248) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 7453223284083444187168) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 7674737335355692335136) (lf 1138821)) (node (lf 56628540153895) (lf 126450682626072) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477224663142154308) (lf 8486511180285328752694) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7315742765) (lf 6124994647185017716744) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155085) (lf 123154631229464) (lf 8191264192615101841456) (lf 1155085)) (node (lf 1062946280693858444) (lf 131948912230424) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465225) (lf 8043681241621995257920) (lf 5436465225) (lf 5436465225)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 981884783385329718) (lf 10403094675) (lf 10403094675)) (node (lf 12349374612) (lf 1053952271081603112) (lf 12349374612) (lf 12349374612)) (node (lf 122610245066907) (lf 9150666034429723279432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 6051252713483388846100) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 119855827861588) (lf 2214846487) (lf 2214846487)) (node (lf 1441187618913386528) (lf 94563772039212) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15906676901) (lf 666607519493423112) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 909828290805055524) (lf 1409359877)) (node (lf 1333091880732508168) (lf 100061195714584) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13490495625) (lf 8265006138411358617658) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929871) (lf 828750301493461000) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 109960223064104) (lf 7674737355146901635140) (lf 647199)) (node (lf 16040452263) (lf 1053968763756265496) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 1026926274868330560) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040055) (lf 828747003226963980) (lf 2040055) (lf 2040055))) (node (node (lf 47830836387863) (lf 900822189115768890) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282290327) (lf 131948912230440) (lf 12282290327) (lf 12282290327)) (node (lf 12913153249393488019486) (lf 1117015860944044116) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277083) (lf 7453232284685629177876) (lf 3277083) (lf 3277083))) (node (node (lf 53328528793625) (lf 125353386082390) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 101165405528090) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 6272631660065350516762) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 936849888703545382) (lf 13221798021)) (node (lf 129205167022243) (lf 1053944574500093976) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173196812426) (lf 1026922976333430842) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 7231889363602151653384) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 136348770959400) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 900819985864507432) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119860928987282) (lf 9150666030031676768320) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007725) (lf 7453250294686092181516) (lf 1007725) (lf 1007725))) (node (node (lf 18143619751945) (lf 1116994971229945914) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178115550791936065562) (lf 1080992560946429992) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321425) (lf 1053967664244621398) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 8781559987581718446100) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 7379562420672666271798) (lf 125907571876035) (lf 125907571876035)) (node (lf 16711983305) (lf 101166479269930) (lf 16711983305) (lf 16711983305)) (node (lf 3359063) (lf 999900282681540634) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 9060024344) (lf 7453376411968333201450) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651596) (lf 1026930672914726936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989323) (lf 8412724206189379584058) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 8781532959386884407304) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 1035922479140667403) (lf 14026940557) (lf 14026940557)) (node (lf 3691405331) (lf 1053944574500093992) (lf 3691405331) (lf 3691405331)) (node (lf 2031840) (lf 8412697192288196706376) (lf 2031840) (lf 2031840)) (node (lf 3252619) (lf 5903633724897170210836) (lf 3252619) (lf 3252619))) (node (node (lf 981886983751221386) (lf 109960223178824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1581239) (lf 8486340038001930223660) (lf 1581239) (lf 1581239)) (node (lf 15369789635) (lf 9150666044325327929434) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7453223278585886048278) (lf 3522861) (lf 3522861))) (node (node (lf 55528088969251) (lf 1117019160485757030) (lf 55528088969251) (lf 55528088969251)) (node (lf 98530627489893313900199942) (lf 100061330178102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245323) (lf 7305541231908302716936) (lf 131407546245323) (lf 131407546245323)) (node (lf 3440993) (lf 7453232291282698944544) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 7453277327278972731424) (lf 155653)) (node (lf 10773348921001831055364) (lf 1117024658043895920) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007486189767) (lf 1080963973643927606) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411765419) (lf 5903624711100845686792) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 109960357789828) (lf 102263641554968) (lf 882806693846089776) (lf 109960357789828)) (node (lf 95119232770189) (lf 123151745450008) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 8486529196882861523002) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 8781559980984648679432) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1080958477897957420) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 1008911876090232872) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 8634085142770878251080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 7453160227091591118868) (lf 3482023) (lf 3482023))) (node (node (lf 1812111373) (lf 1008916276754251848) (lf 1812111373) (lf 1812111373)) (node (lf 1532087) (lf 864785692092792876) (lf 1532087) (lf 1532087)) (node (lf 15772442819) (lf 9150639026026098540640) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 7674593214670058078230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3162479) (lf 6494001601647080685604) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 864785690750451736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 8855464076158700388406) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 7453160220494521352200) (lf 7315693613) (lf 7315693613))) (node (node (lf 95117487743109) (lf 126453166161944) (lf 999906881764573252) (lf 95117487743109)) (node (lf 3154468903) (lf 1080983764853276696) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 8855337980866691924032) (lf 7584096337) (lf 7584096337)) (node (lf 135255098540210) (lf 6051207673089068548108) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 1026920779927552054) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289702) (lf 123151745450024) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 990912328639266970) (lf 128649974693972) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3358995) (lf 7453205263087864905748) (lf 3358995) (lf 3358995))) (node (node (lf 10805829787) (lf 125353654517844) (lf 10805829787) (lf 10805829787)) (node (lf 106115221553312) (lf 1080958476085788716) (lf 106115221553312) (lf 106115221553312)) (node (lf 56631493189671) (lf 666609718516678668) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506497) (lf 7674737329858134196246) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 8781559996377811468324) (lf 4630683653)) (node (lf 58827831877675) (lf 1053942375476805656) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 900822185827434554) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 8191075019440519381000) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302673) (lf 9060401192) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 1117024657037197336) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906933904) (lf 8412724209487914467392) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 6272613637970259607564) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 102263910219834) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 1117012562409111592) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 1080992560946430036) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 882806691967041556) (lf 3473693) (lf 3473693))) (node (node (lf 53330676293657) (lf 128652189450326) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 9150638997438796218412) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 882793496149786656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 828753601236353050) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 3473789) (lf 7674737338654227218470) (lf 581639)) (node (lf 8633913991695749628042) (lf 105558888153112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5033730061) (lf 981886979388653626) (lf 5033730061) (lf 5033730061)) (node (lf 62129856716849) (lf 7453277314084833198088) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 900814492534374444) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1035927976698888232) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641470535) (lf 1035937872303784008) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 909828289194442764) (lf 1941725) (lf 1941725))) (node (node (lf 3959676955) (lf 1008911878707740736) (lf 3959676955) (lf 3959676955)) (node (lf 102816283967642) (lf 819749695819005996) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890896033) (lf 1080992560946430038) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457321) (lf 6125012669280108625942) (lf 3457321) (lf 3457321))) (node (node (lf 6644129827) (lf 1117015861950873696) (lf 6644129827) (lf 6644129827)) (node (lf 1026930679425286276) (lf 8633941017687197483062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136354878750920) (lf 111063023394890) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391835) (lf 7674755346455666966554) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 936849888300892192) (lf 286731)) (node (lf 15369347237) (lf 105557411561496) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278150) (lf 1035927976699150390) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071986469458493610) (lf 828743704423596040) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 221195) (lf 9060384792) (lf 999900284157935664) (lf 221195)) (node (lf 130304007577765) (lf 131948912214040) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 8634112156672061128762) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 1116998268757737512) (lf 12416606357) (lf 12416606357)) (node (lf 12765696388194831515674) (lf 8855464086054305038408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 6051225691885624573972) (lf 3178761) (lf 3178761))) (node (node (lf 4093911061) (lf 1035937872303685643) (lf 4093911061) (lf 4093911061)) (node (lf 1499295) (lf 8855301941074556616748) (lf 1499295) (lf 1499295)) (node (lf 13134604257418382426180) (lf 8855491123045232099428) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522871) (lf 828759098526138390) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3342703) (lf 7453250307880231714852) (lf 1597579)) (node (lf 1035927981531652230) (lf 1026915279751708696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646791) (lf 9150620988537844842550) (lf 1646791) (lf 1646791)) (node (lf 15906726061) (lf 6051225685288554807304) (lf 15906726061) (lf 15906726061))) (node (node (lf 94567463469188) (lf 136348502523928) (lf 999907981276201030) (lf 94567463469188)) (node (lf 11879702695) (lf 1053965465221333016) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 1008911876090396736) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 7231799293808627335180) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1053942377423388726) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 131948912214056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1053962166686400596) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 136347495596039) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 1116987273641639980) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219110) (lf 675621316220600340) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 6051252716781923729434) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 828759099599880230) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 900822184887795736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 8486403096093294919738) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 7453223270889304653832) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433739) (lf 125353654517800) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 94563637493800) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 8486529200181396406336) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 828752500785184780) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86871553228934) (lf 1026922978950807610) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 1117015860944044072) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 1035947767908483158) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7305793440084505690132) (lf 3195173) (lf 3195173))) (node (node (lf 105563922088080) (lf 136348770959446) (lf 105563922088080) (lf 105563922088080)) (node (lf 55531042021443) (lf 837769591886659638) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711999717) (lf 936836691275677728) (lf 16711999717) (lf 16711999717)) (node (lf 3342673) (lf 7674611231267590848538) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 9059893259) (lf 8781442906086034505770) (lf 1630343)) (node (lf 26941055131661) (lf 1053947873035026456) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495254454881517580) (lf 1080966172667199546) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16175194349) (lf 909828288926007304) (lf 16175194349) (lf 16175194349))) (node (node (lf 5435957257) (lf 94567060389932) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880044) (lf 900822184887795752) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 65426780905495) (lf 981894675970048072) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023647) (lf 7453367388276404027404) (lf 2023647) (lf 2023647))) (node (node (lf 50031738740763) (lf 1053947874981527616) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575917) (lf 9150404810258172526636) (lf 4362575917) (lf 4362575917)) (node (lf 6913040483) (lf 8486529214475047567450) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 828750302432985110) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 1080989264223535204) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 8043681236124437119030) (lf 47833655337027) (lf 47833655337027)) (node (lf 59930564976683) (lf 936859781422514250) (lf 59930564976683) (lf 59930564976683)) (node (lf 3162463) (lf 6493992592248802672672) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 7453367399271520305184) (lf 548899)) (node (lf 30239321546787) (lf 119852807553048) (lf 30239321546787) (lf 30239321546787)) (node (lf 40136939708425) (lf 8634058111277509328950) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194667) (lf 7674512142180183867400) (lf 7584194667) (lf 7584194667))) (node (node (lf 1269899) (lf 119855827861528) (lf 7674737344151785357360) (lf 1269899)) (node (lf 1062946280693907620) (lf 125351037157400) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 9150666026733141884986) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 828743704692031500) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 100064886947894) (lf 5570224147) (lf 5570224147)) (node (lf 12349489300) (lf 1008916274136809512) (lf 12349489300) (lf 12349489300)) (node (lf 122610379350171) (lf 9150620998433449492552) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281669701644) (lf 1117002668079775816) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 175926223011888) (lf 8043681230626878980140) (lf 175926223011888) (lf 175926223011888)) (node (lf 13134604257418382180388) (lf 9150639029324633423974) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473723) (lf 882806692101259286) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 8191147092427720228900) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1116987273641295896) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 7379562422871689527354) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152620) (lf 6051252706886319079432) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 385035) (lf 100064886702120) (lf 1071967774337515594) (lf 385035)) (node (lf 1433771) (lf 1053967664244621336) (lf 1433771) (lf 1433771)) (node (lf 132506252353737) (lf 1116998268757901376) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1080963975456096310) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 125351037157416) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938719) (lf 1035951066443415636) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522841) (lf 6494001592850987663380) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 119856096297046) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9150593961442522431532) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 101165137092630) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 828750302701420570) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 882806693175001126) (lf 13221601413)) (node (lf 129205167038635) (lf 1008908577555300376) (lf 129205167038635) (lf 129205167038635)) (node (lf 981897982089117834) (lf 102260353433658) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 7453232278088559411208) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695879) (lf 131950455947304) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 1080958476085461032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151123) (lf 9150620994035402981440) (lf 5839151123) (lf 5839151123)) (node (lf 1007723) (lf 7453232280287582666764) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768341) (lf 1053944576715079738) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104750433446281258) (lf 1053968763756265512) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101321437) (lf 1035951066443415638) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 8191246162823429537812) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 1117012563684425818) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778691653) (lf 8486340043499488362550) (lf 6778691653) (lf 6778691653)) (node (lf 16711999689) (lf 792724802137096230) (lf 16711999689) (lf 16711999689)) (node (lf 3473749) (lf 8191147086930162090010) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134926082057) (lf 9060401163) (lf 999900283755282474) (lf 40134926082057)) (node (lf 26941055082509) (lf 109956934729752) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8634058113476532584506) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 7305793433487435923464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940489) (lf 1008900883859898412) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564863632) (lf 1008908577555300392) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950537) (lf 1053952271081717832) (lf 16711950537) (lf 16711950537)) (node (lf 3187075) (lf 8191264172823892541452) (lf 3187075) (lf 3187075))) (node (node (lf 837756402512576650) (lf 109960223162440) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581243) (lf 8043618180232095678508) (lf 1581243) (lf 1581243)) (node (lf 7181492323) (lf 8634112174264247173210) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 6272631657866327261206) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 1080990363466727526) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 8633977046484216512566) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 6493884492663606050824) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 6494001599448057430048) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 7674755349754201849888) (lf 1204357)) (node (lf 56628540203047) (lf 128649974317080) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477224663142154248) (lf 8634085132875273601078) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7584194661) (lf 6493929528659879837704) (lf 7584194661) (lf 7584194661))) (node (node (lf 3020038157) (lf 125353386082328) (lf 8781560002974881234992) (lf 3020038157)) (node (lf 1433647) (lf 136347495612440) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 8265042170506912530496) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 981884783653765174) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1080973869248479272) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 119852807929940) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 6125039689778361270292) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 119856096297044) (lf 6375612447) (lf 6375612447)) (node (lf 12953526449) (lf 981879282807242796) (lf 12953526449) (lf 12953526449)) (node (lf 15369543845) (lf 666607519896076296) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 999900282413105174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 936849888569327652) (lf 2483101701)) (node (lf 1333091880732491784) (lf 100061329932312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1712329) (lf 8412580091001303466042) (lf 1712329) (lf 1712329)) (node (lf 62129856897103) (lf 7231844327605877866504) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647215) (lf 109955994943499) (lf 7674755370644922777670) (lf 647215)) (node (lf 1958063) (lf 1080990361923141656) (lf 1958063) (lf 1958063)) (node (lf 1080987069898670280) (lf 1053947873035206720) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130791) (lf 7305604284502109274124) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 900822189384204346) (lf 47832447000599) (lf 47832447000599)) (node (lf 16577388711) (lf 136347495612456) (lf 16577388711) (lf 16577388711)) (node (lf 12913148743045081579550) (lf 1053967664244621396) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326235) (lf 7674593213570546450452) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293663) (lf 125353654517846) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 8634112148975479734316) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 909811794976522266) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 6493992588950267789338) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 3375485) (lf 999900283486847014) (lf 1105927)) (node (lf 6862972516324592599178) (lf 1080966172666970136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 1035930175722389562) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 7453250292487068925960) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 819749699241558060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 100061195714600) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287650685304900) (lf 109956934828104) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007677) (lf 7674611223571009454092) (lf 1007677) (lf 1007677))) (node (node (lf 1261025489527685140) (lf 1116994971498381370) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11585104749883086422042) (lf 1117021358502264872) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321377) (lf 1117018059967332438) (lf 15101321377) (lf 15101321377)) (node (lf 3326247) (lf 8191291198819703324692) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 1035951066443415563) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 864791189650931766) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712081609) (lf 101166881873968) (lf 16712081609) (lf 16712081609)) (node (lf 3408215) (lf 7453367395972985421850) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605869320014209030) (lf 94567060045848) (lf 7674737340853250474026) (lf 79791760605869320014209030)) (node (lf 90673421238057828838834188) (lf 1035937872303685656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731147) (lf 8486511182484352008250) (lf 7449731147) (lf 7449731147)) (node (lf 16174948529) (lf 7453376393276635529224) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805715081) (lf 1035922481624170540) (lf 10805715081) (lf 10805715081)) (node (lf 1499315) (lf 1080966172666970152) (lf 1499315) (lf 1499315)) (node (lf 2031816) (lf 8486484168583169130568) (lf 2031816) (lf 2031816)) (node (lf 3318163) (lf 6124994653782087483412) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 109960491614280) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581231) (lf 8633913990591875072044) (lf 1581231) (lf 1581231)) (node (lf 15369789603) (lf 8486529217773582450784) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 7674584207470803320854) (lf 3178801) (lf 3178801))) (node (node (lf 55528357437477) (lf 1117019159478976523) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 1008906378532257846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245291) (lf 7453115184498247565320) (lf 131407546245291) (lf 131407546245291)) (node (lf 3473761) (lf 7305676353091263610912) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 882806692772347936) (lf 286725)) (node (lf 11611185315) (lf 1117024658312331376) (lf 11611185315) (lf 11611185315)) (node (lf 927851487757353094) (lf 1116992771199762486) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 6051198663690790535176) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 109960827576454) (lf 102263909990424) (lf 891813893100847152) (lf 109960827576454)) (node (lf 130303739125925) (lf 125351037141016) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 8634103149472806371386) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1116987274648551468) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1026926274868150312) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 8855446071655795523656) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795))) (node (node (lf 4093861909) (lf 1008916277022687304) (lf 4093861909) (lf 4093861909)) (node (lf 1532079) (lf 8265006130714777223212) (lf 1532079) (lf 1532079)) (node (lf 15772442787) (lf 9150666047623862812768) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 6494019608349008805910) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3244399) (lf 828753601907441700) (lf 1597575)) (node (lf 819750800901554310) (lf 900814488306286616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 9150611981338590085174) (lf 110514274869385) (lf 110514274869385)) (node (lf 892973) (lf 7674521149379438624776) (lf 892973) (lf 892973))) (node (node (lf 774698310208405636) (lf 128651921014808) (lf 1071964475802632260) (lf 774698310208405636)) (node (lf 7449468971) (lf 1117012562409111576) (lf 7449468971) (lf 7449468971)) (node (lf 7583965201) (lf 9150485886046581620800) (lf 7583965201) (lf 7583965201)) (node (lf 991349) (lf 6272568601973985820684) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289686) (lf 125351037141032) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 999919527894007962) (lf 131948912230484) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 7674566191972782178324) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 126450682986507) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1116987273641623596) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 666609718919331852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 7674755344256643710998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3539315) (lf 6494019617145101828134) (lf 4630814725)) (node (lf 58827831894059) (lf 1080963973643681816) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107553867) (lf 8043681238323460374586) (lf 6107553867) (lf 6107553867)) (node (lf 13503516619794991923246) (lf 6272631650169745866760) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 5771689995) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 819749693805658152) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080987069898621072) (lf 8486511185782886891584) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2039929) (lf 828750301761896460) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 981886982677020730) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136902151184567) (lf 1026943867054456872) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070927) (lf 1117021358502264916) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 909828289731313684) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919787536) (lf 131950455947350) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 891800695404544032) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539277) (lf 7453232287984164061210) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122439) (lf 3506557) (lf 828759099868315690) (lf 1122439)) (node (lf 1417261) (lf 981890277923356696) (lf 1417261) (lf 1417261)) (node (lf 5436383245) (lf 1008908577555529786) (lf 5436383245) (lf 5436383245)) (node (lf 1657386792662171728) (lf 7674638242969750470664) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5435957261) (lf 900814492802809900) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 1053942375476805672) (lf 132503030833297) (lf 132503030833297)) (node (lf 47834326425623) (lf 1053952271081701448) (lf 47834326425623) (lf 47834326425623)) (node (lf 1933532) (lf 936849886958714892) (lf 1933532) (lf 1933532))) (node (node (lf 3959644179) (lf 1026926277217255488) (lf 3959644179) (lf 3959644179)) (node (lf 4362575931) (lf 8043600165833586163756) (lf 4362575931) (lf 4362575931)) (node (lf 15101206689) (lf 1117021358502264918) (lf 15101206689) (lf 15101206689)) (node (lf 3522857) (lf 6493947550754970746902) (lf 3522857) (lf 3522857))) (node (node (lf 11208532131) (lf 1117015862219309152) (lf 11208532131) (lf 11208532131)) (node (lf 125357547602052) (lf 9150449851752004452406) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355549855944) (lf 111063023444042) (lf 136355549855944) (lf 136355549855944)) (node (lf 3440987) (lf 8191264180520473935898) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 999900283084193824) (lf 548875)) (node (lf 15369281669) (lf 109955994943512) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 1053942375477067830) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 7231790284410349322248) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 9328820248) (lf 7305793455477668479024) (lf 352267)) (node (lf 130304007577741) (lf 136347495596056) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 9150620990736868098106) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 6124985642184786214924) (lf 1007667) (lf 1007667))) (node (node (lf 3422724115) (lf 864791193073483830) (lf 3422724115) (lf 3422724115)) (node (lf 12013838485) (lf 109956800512040) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825607806998102042) (lf 9150611991234194735176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 6125012668180596998164) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281669750804) (lf 1053952273296474184) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 864793395251757214) (lf 9150449846254446313516) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 13134604257418382426148) (lf 9150639028225121796196) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 7231916392896497319958) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3375473) (lf 828759099465662500) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1035922479140667416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 8855491097756464660534) (lf 13490512009) (lf 13490512009)) (node (lf 16175177957) (lf 6272586614173472079880) (lf 16175177957) (lf 16175177957))) (node (node (lf 253969) (lf 136348770959384) (lf 1071965575314260038) (lf 253969)) (node (lf 1450159) (lf 1080987063388209176) (lf 1450159) (lf 1450159)) (node (lf 123709085573321) (lf 1026926274868314176) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 7453160222693544607756) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074131) (lf 1053942375476805643) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957927) (lf 136347495596072) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 1080983764853276756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7305649324896429572116) (lf 3326231) (lf 3326231))) (node (node (lf 1302683) (lf 136348502523988) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 8855419034664868462636) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 936830094205911060) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227975) (lf 6125039693076896153626) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 7305703377987562766374) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 102260219002904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 8633977048683239768122) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090799) (lf 828753600028393480) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695883) (lf 126450682626059) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 94563771711528) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933443) (lf 8634103152771341254720) (lf 5704933443) (lf 5704933443)) (node (lf 25233924212) (lf 7231862344203410636812) (lf 25233924212) (lf 25233924212))) (node (node (lf 100065692762246) (lf 1035930175722176523) (lf 100065692762246) (lf 100065692762246)) (node (lf 33539064487963) (lf 1053967664244621352) (lf 33539064487963) (lf 33539064487963)) (node (lf 193520556818512) (lf 1053962166686400598) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 7674728321559367811092) (lf 3227941) (lf 3227941))) (node (node (lf 123156108132496) (lf 1035947767908483083) (lf 123156108132496) (lf 123156108132496)) (node (lf 5704851525) (lf 837769592020877366) (lf 5704851525) (lf 5704851525)) (node (lf 15504023753) (lf 936836691678330912) (lf 15504023753) (lf 15504023753)) (node (lf 3375445) (lf 828759098794573850) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 9060024331) (lf 882806693443436586) (lf 1122313)) (node (lf 59926672416811) (lf 1080969471201902616) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 1116994970223034426) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 936849886690279432) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288604689) (lf 94567328825388) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 102260219002920) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672326) (lf 1008916274136924232) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1958111) (lf 7674728317161321299980) (lf 1958111) (lf 1958111))) (node (node (lf 50031738707987) (lf 1080969472745799744) (lf 50031738707987) (lf 50031738707987)) (node (lf 532541) (lf 7084387488397454164012) (lf 532541) (lf 532541)) (node (lf 7181475939) (lf 8634103167064992415834) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 7305631311597431685142) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 1117018060974129252) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 8265042165009354391606) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 5460866824533992112136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 828752502127362080) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 123151745089560) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 9150566945342316298294) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 8191020976244990836744) (lf 7315742821) (lf 7315742821))) (node (node (lf 1400971) (lf 119856096296984) (lf 8781541988576371720240) (lf 1400971)) (node (lf 1062946280693907596) (lf 126450683002904) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 900825484228100160) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 7231790286609372577804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 82814444134824463330082835) (lf 100064618528822) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101167016476820) (lf 1026930672914726952) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510733373595) (lf 8855491107652069310536) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 7453178241490100633620) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 9060401236) (lf 1302559) (lf 1302559)) (node (lf 175926223011872) (lf 8633977040986658373676) (lf 175926223011872) (lf 175926223011872)) (node (lf 15369789637) (lf 9150666050922397696102) (lf 15369789637) (lf 15369789637)) (node (lf 3506491) (lf 891813891356016662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3482023) (lf 882806693040783396) (lf 1089541)) (node (lf 26940786647049) (lf 837769590141796376) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646789) (lf 864793388674187322) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 6125039683181291503624) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 102263909990440) (lf 999913478834339920) (lf 385031)) (node (lf 16040452267) (lf 1080989262411497496) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 981890277923536960) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238247673875) (lf 1116992772206690358) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388647) (lf 126450683002920) (lf 12282388647) (lf 12282388647)) (node (lf 105784551419033653416149022) (lf 1053965465221333076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 123154362794070) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 8634103141776224976940) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 882787998591647766) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 7305631313796454940698) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 891813892429758502) (lf 11074183301)) (node (lf 129204361715875) (lf 1026922976333217816) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053955576127045770) (lf 981886979388637242) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943847) (lf 7674593206973476683784) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 131950724382760) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 1116987273641295912) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 8855491103254022799424) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 828755799320117260) (lf 1007707) (lf 1007707))) (node (node (lf 13745439023113) (lf 1080966174210916410) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104750433446281242) (lf 1080990361923141672) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025212113) (lf 1117015860944044118) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227943) (lf 7674755343157132083220) (lf 3227943) (lf 3227943))) (node (node (lf 123158188531856) (lf 1026943869403299936) (lf 123158188531856) (lf 123158188531856)) (node (lf 6778560517) (lf 8633913996089433210934) (lf 6778560517) (lf 6778560517)) (node (lf 16712081637) (lf 101166210785318) (lf 16712081637) (lf 16712081637)) (node (lf 3490133) (lf 882806692369694746) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79790579942186610048679940) (lf 123154362793995) (lf 7453367404769078444074) (lf 79790579942186610048679940)) (node (lf 33538393350157) (lf 981894675969933336) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449747535) (lf 8855419042361449857082) (lf 7449747535) (lf 7449747535)) (node (lf 16175177937) (lf 7453367386077380771848) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805715085) (lf 1026915282369413164) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1026922976333217832) (lf 1466419) (lf 1466419)) (node (lf 16644833480) (lf 1080973869248593992) (lf 16644833480) (lf 16644833480)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 109956800512011) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953510063) (lf 8264979109117012951084) (lf 12953510063) (lf 12953510063)) (node (lf 15504023779) (lf 9150621008329054142554) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 6493992586751244533782) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 1080990361923141643) (lf 15235113123) (lf 15235113123)) (node (lf 56630151012419) (lf 8855337975369133785142) (lf 56630151012419) (lf 56630151012419)) (node (lf 109412288176133265261412394) (lf 828739306377019400) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375457) (lf 828753601639006240) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 8191264183819008819232) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 131948911853592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142137864) (lf 8855446061760190873654) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 925805) (lf 828744803935240200) (lf 925805) (lf 925805))) (node (node (lf 106501) (lf 125353654517784) (lf 891820490707484740) (lf 106501)) (node (lf 3288719403) (lf 1008926169741606936) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 8412616123096857378880) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1008906381149601846) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 1117002666804314152) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867210) (lf 123151745466452) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 6272613642368306118676) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 123154362794068) (lf 2080595991) (lf 2080595991)) (node (lf 12953526433) (lf 1008900880974118956) (lf 12953526433) (lf 12953526433)) (node (lf 1062975421309026468) (lf 101164197568520) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408193) (lf 1071957876451164182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 1071957877390688292) (lf 4630585349)) (node (lf 1400875) (lf 1008906378532012056) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 8855301948771138011194) (lf 14027399305) (lf 14027399305)) (node (lf 62129856897071) (lf 7305631303900850290696) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81605370723245044590002182) (lf 109960491499560) (lf 8191264204709729747014) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1117019159478976536) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 1116998268757917760) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836371475) (lf 102260219002887) (lf 47830836371475) (lf 47830836371475)) (node (lf 16577388695) (lf 1026940568519524392) (lf 16577388695) (lf 16577388695)) (node (lf 15101321435) (lf 1117018059967332436) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 7453250299084138692628) (lf 3375389) (lf 3375389))) (node (node (lf 4362346521) (lf 126452897726550) (lf 4362346521) (lf 4362346521)) (node (lf 14161600707) (lf 8855473077860397006892) (lf 14161600707) (lf 14161600707)) (node (lf 16577781927) (lf 909811795379175450) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 828752501724708890) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 3391869) (lf 1071957877524906022) (lf 73735)) (node (lf 8633859947400709554314) (lf 1116994970222805016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436432453) (lf 1053944574500307002) (lf 5436432453) (lf 5436432453)) (node (lf 16040911023) (lf 828759097586614280) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 819749699509993516) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 100061329932328) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650685304852) (lf 981894675970031688) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 958525) (lf 828759097855049740) (lf 958525) (lf 958525))) (node (node (lf 1261021641035644936) (lf 900825487650652224) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12550824107) (lf 1117024657037197352) (lf 12550824107) (lf 12550824107)) (node (lf 123710025113761) (lf 1053968763756265558) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375401) (lf 8781587009179482718228) (lf 3375401) (lf 3375401))) (node (node (lf 2886000675) (lf 1053965467167572064) (lf 2886000675) (lf 2886000675)) (node (lf 125357748953282) (lf 8265006136212335362102) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117024664420122824) (lf 101166881923120) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3424599) (lf 7674728324857902694426) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79174032212100) (lf 94567328481304) (lf 7674755355251759988778) (lf 79174032212100)) (node (lf 90673421238059478307602444) (lf 1053952271081603096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989319) (lf 8634085135074296856634) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 7674737322161552801800) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456905) (lf 1053936879865249836) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 1116994970222805032) (lf 1532083) (lf 1532083)) (node (lf 16644833480) (lf 8634058121173113978952) (lf 16644833480) (lf 16644833480)) (node (lf 3326211) (lf 6493929535256949604372) (lf 3326211) (lf 3326211))) (node (node (lf 2214813717) (lf 981894675969933319) (lf 2214813717) (lf 2214813717)) (node (lf 1581215) (lf 8855274919476792344620) (lf 1581215) (lf 1581215)) (node (lf 15772475619) (lf 9150612004428334268512) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 6494001593950499291158) (lf 3211569) (lf 3211569))) (node (node (lf 55528088969221) (lf 1080992562758418538) (lf 55528088969221) (lf 55528088969221)) (node (lf 98531217821735768226848774) (lf 1026920777310175286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307900137643) (lf 7674476113383164837896) (lf 130307900137643) (lf 130307900137643)) (node (lf 3490145) (lf 7453250305681208459296) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 891813892027105312) (lf 548869)) (node (lf 15369281699) (lf 94560953106456) (lf 15369281699) (lf 15369281699)) (node (lf 8486430125394151096454) (lf 981884780365398070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690250) (lf 6124985639985762959368) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1138699) (lf 105562176487448) (lf 909828291610361904) (lf 1138699)) (node (lf 130303739125901) (lf 126450682986520) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 8855464078357723643962) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 1116987274916986924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 1053947873035026472) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 8486529204579442917448) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567))) (node (node (lf 4093861901) (lf 1026930675532202056) (lf 4093861901) (lf 4093861901)) (node (lf 1532063) (lf 8412580083304722071596) (lf 1532063) (lf 1532063)) (node (lf 8634112179769926238370) (lf 8634112179761805312100) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424567) (lf 828755799991205910) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7305658340891777351716) (lf 1204363)) (node (lf 1035923583015338118) (lf 94563771711512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 8634112154473037873206) (lf 14027399367) (lf 14027399367)) (node (lf 16175177963) (lf 8191029983444245594120) (lf 16175177963) (lf 16175177963))) (node (node (lf 79174300680324) (lf 128652189450264) (lf 909835988728627270) (lf 79174300680324)) (node (lf 7449468967) (lf 1026943867054456856) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 105558888316992) (lf 62128917192777) (lf 62128917192777)) (node (lf 958565) (lf 6493929530858903093260) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 1035927979182309430) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 126450682986536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 136347495612500) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 8191075026037589147668) (lf 3227927) (lf 3227927))) (node (node (lf 1319071) (lf 128652189450324) (lf 1319071) (lf 1319071)) (node (lf 4765294659) (lf 981879282807259180) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 675616918174089228) (lf 65427854647335) (lf 65427854647335)) (node (lf 3547567) (lf 8191264178321450680342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 828755801064947750) (lf 9463472261)) (node (lf 58827831861283) (lf 1116992771199516696) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107521091) (lf 8265042167208377647162) (lf 6107521091) (lf 6107521091)) (node (lf 132507192090855) (lf 6493992579054663139336) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 9328836648) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 837764092583575592) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 8634085138372831739968) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 7305631306099873546252) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279781031942) (lf 1008908580172857402) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 1035951066443415592) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 1117024657037197396) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 936849887495585812) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454623) (lf 131950724382806) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899512387) (lf 7084387493895012302902) (lf 4899512387) (lf 4899512387)) (node (lf 9076870067985174806694) (lf 909815093511405600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 6494019610548032061466) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 3539325) (lf 7305703380186586021930) (lf 1237127)) (node (lf 26941055131685) (lf 1008911876090232856) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495254455284219972) (lf 1026922976333447226) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1657386792662171696) (lf 882806691161735176) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214731785) (lf 94567060373548) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 1080963973643681832) (lf 132504104607889) (lf 132504104607889)) (node (lf 65427317907527) (lf 1080973869248577608) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577847519) (lf 999900281742016524) (lf 16577847519) (lf 16577847519))) (node (node (lf 6107389979) (lf 1035933476472012864) (lf 6107389979) (lf 6107389979)) (node (lf 4094124077) (lf 8633895976193365557292) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976714698912) (lf 1117024657037197398) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162411) (lf 828747003898052630) (lf 3162411) (lf 3162411))) (node (node (lf 11476967587) (lf 1035953265466703883) (lf 11476967587) (lf 11476967587)) (node (lf 125357748953220) (lf 900819986669961270) (lf 125357748953220) (lf 125357748953220)) (node (lf 136355549839560) (lf 114361558327376) (lf 136355549839560) (lf 136355549839560)) (node (lf 3473755) (lf 8781559990880253329434) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 1071957877122252832) (lf 286739)) (node (lf 1026915284114751620) (lf 5637472280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1080963973643943990) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 7305577260705321746440) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 614411) (lf 9060401176) (lf 7453367408067613327408) (lf 614411)) (node (lf 130303739076749) (lf 119852807929880) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 8855491099955487916090) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 900819990092513334) (lf 5570207763) (lf 5570207763)) (node (lf 12416491669) (lf 109956934729768) (lf 12416491669) (lf 12416491669)) (node (lf 122610379350227) (lf 8634112164368642523208) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 6272586620770541846548) (lf 3227913) (lf 3227913))) (node (node (lf 1279055281669750796) (lf 1080973871060746312) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1581121) (lf 900814489111822380) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 9150666049822886068324) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391803) (lf 7305703369191469744150) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7453277329477995986980) (lf 1597587)) (node (lf 26940786663461) (lf 1053936877918584856) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399365) (lf 9150639002936354357302) (lf 14027399365) (lf 14027399365)) (node (lf 16175177901) (lf 828747002958528520) (lf 16175177901) (lf 16175177901))) (node (node (lf 385041) (lf 94567328481320) (lf 936859785516154954) (lf 385041)) (node (lf 16040468655) (lf 1117015860944044056) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595529) (lf 1053947873035190336) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147479) (lf 7674521151578461880332) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704458261) (lf 1053942377691824182) (lf 5704458261) (lf 5704458261)) (node (lf 12416639143) (lf 119852807929896) (lf 12416639143) (lf 12416639143)) (node (lf 53332690001999) (lf 1117012562409111636) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408153) (lf 7453223277486374420500) (lf 3408153) (lf 3408153))) (node (node (lf 14966579355) (lf 136348770959444) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 9150566939844758159404) (lf 5570617411) (lf 5570617411)) (node (lf 16040911075) (lf 936830094608564244) (lf 16040911075) (lf 16040911075)) (node (lf 3260743) (lf 6272613645666841002010) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 7453277330577507614758) (lf 10000375941)) (node (lf 129204361732267) (lf 102260353220632) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 8855337977568157040698) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 7231871349203642138632) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302663) (lf 126453166161960) (lf 1302663) (lf 1302663)) (node (lf 62125695639569) (lf 1035922479140667432) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933395) (lf 8855464081656258527296) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 7453223273088327909388) (lf 2040055) (lf 2040055))) (node (node (lf 100066162565254) (lf 1035930178205564986) (lf 100066162565254) (lf 100066162565254)) (node (lf 33539064422427) (lf 1080989262411497512) (lf 33539064422427) (lf 33539064422427)) (node (lf 193520556818464) (lf 1080983764853276758) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309861) (lf 8191237155624174780436) (lf 3309861) (lf 3309861))) (node (node (lf 123158188531870) (lf 1053962168901124186) (lf 123158188531870) (lf 123158188531870)) (node (lf 6778593349) (lf 8264979114614571089974) (lf 6778593349) (lf 6778593349)) (node (lf 16712081639) (lf 1071944680499691552) (lf 16712081639) (lf 16712081639)) (node (lf 3391829) (lf 7305703371390492999706) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852274697) (lf 102263909990407) (lf 909828291207708714) (lf 40133852274697)) (node (lf 24741897609229) (lf 1116998268757737496) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 8265123232001670463546) (lf 5436465227) (lf 5436465227)) (node (lf 16175194321) (lf 999900281473581064) (lf 16175194321) (lf 16175194321))) (node (node (lf 5436088337) (lf 981879286095626284) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 102260353220648) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248672278) (lf 1026930672914841672) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16510730462) (lf 7674737324360576057356) (lf 16510730462) (lf 16510730462))) (node (node (lf 85232590957989897410068490) (lf 1116998269764829248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499757) (lf 7379535393577343860780) (lf 499757) (lf 499757)) (node (lf 6778806339) (lf 8855464095949909688410) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 7453205264187376533526) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 1117018061242564708) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 8412616117599299239990) (lf 47834058006599) (lf 47834058006599)) (node (lf 58830516477995) (lf 6051162634893771505672) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 7305649331493499338784) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 7453376406470775062560) (lf 1106053)) (node (lf 56628003282983) (lf 125351036780568) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 893035) (lf 8781316786604770230280) (lf 893035) (lf 893035))) (node (node (lf 1663115) (lf 123154362794008) (lf 7674755358550294872112) (lf 1663115)) (node (lf 1062944631225090188) (lf 128649974693912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 900825484362317888) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 100064886964278) (lf 10134659219) (lf 10134659219)) (node (lf 11946721428) (lf 1035937872303685672) (lf 11946721428) (lf 11946721428)) (node (lf 122610245066955) (lf 9150639012831959007304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 7674539170375017906196) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 9328836692) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 8855337969871575646252) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789605) (lf 9150666053121420951658) (lf 15369789605) (lf 15369789605)) (node (lf 3522875) (lf 909828289865531414) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3506545) (lf 891813892295540772) (lf 872488965)) (node (lf 1333091880732508196) (lf 900819985864507416) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13490495625) (lf 8043645209526441345082) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929895) (lf 6493974564656153624584) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 105562176487464) (lf 1071971072872398928) (lf 385055)) (node (lf 1433767) (lf 1117018059967332376) (lf 1433767) (lf 1433767)) (node (lf 132505178546321) (lf 1008911876090413120) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986667575) (lf 6493947545257412608012) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 1116992772475125814) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388631) (lf 128649974693928) (lf 12282388631) (lf 12282388631)) (node (lf 12913153249393756454942) (lf 1080987063388209236) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 7305658332095684329492) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 123154631229526) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8855464070661142249516) (lf 14161584323) (lf 14161584323)) (node (lf 16040911047) (lf 909809595953266710) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 7453205266386399789082) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 909828290939273254) (lf 13221666949)) (node (lf 129205167055019) (lf 1035930175722176536) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173398212746) (lf 1008908577555513402) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 6494019600652427411464) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 136348502523944) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 837769590141796392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 9150639008433912496192) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 7231889365801174908940) (lf 1007675) (lf 1007675))) (node (node (lf 18143619768329) (lf 1080966174479351866) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104750433446215706) (lf 1117019159478976552) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123710025212065) (lf 1035953265466703958) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260711) (lf 8191264177221939052564) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1026943869671735392) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 9150422830154240180278) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175112393) (lf 101166210834470) (lf 16175112393) (lf 16175112393)) (node (lf 3539285) (lf 909828290133966874) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726475) (lf 7674728333653995716650) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651620) (lf 1008916274136809496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214727) (lf 9150566947541339553850) (lf 5302214727) (lf 5302214727)) (node (lf 16175177905) (lf 7674728314962298044424) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1035930175722176552) (lf 3959873587) (lf 3959873587)) (node (lf 1835208) (lf 8265123239698251857992) (lf 1835208) (lf 1835208)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 981886983952621706) (lf 109960491597896) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953510047) (lf 8412553061706957799468) (lf 12953510047) (lf 12953510047)) (node (lf 15772459235) (lf 9150639022727563657306) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 828752501456273430) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 1080990363735162982) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 9150485880549023481910) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288167125515646877738) (lf 7231754255613330292744) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 7305658338692754096160) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 8781559994178788212768) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 136347495235608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 8486529194683838267446) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194605) (lf 7231799291609604079624) (lf 7584194605) (lf 7584194605))) (node (node (lf 3020005381) (lf 126452897726488) (lf 909834889216999492) (lf 3020005381)) (node (lf 3288719399) (lf 1026940568519524376) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 8486403099391829803072) (lf 6510223433) (lf 6510223433)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1008906381418037302) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 5772050472) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867162) (lf 125351037157460) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 828750302298767380) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 123154631229524) (lf 6375596059) (lf 6375596059)) (node (lf 12953460897) (lf 1026915279752036396) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 909801899371872264) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7453367393773962166294) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 7674737337554715590692) (lf 2483134469)) (node (lf 32438747504683) (lf 1026920777309929496) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 9150449853951027707962) (lf 14027399305) (lf 14027399305)) (node (lf 110620845065368920025317422) (lf 7453205256490795139080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 9060384808) (lf 8781587036667273412678) (lf 1187979)) (node (lf 62125695688745) (lf 1080992560946429976) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080978823360086160) (lf 8412697187890150195264) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023655) (lf 6051252709085342334988) (lf 2023655) (lf 2023655))) (node (node (lf 47832447049751) (lf 102263910203450) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1053962166686400552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 1053968763756265556) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 7305703368091958116372) (lf 3391773) (lf 3391773))) (node (node (lf 6509830169) (lf 126450683002891) (lf 6509830169) (lf 6509830169)) (node (lf 15235342531) (lf 9150620983040286703660) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 747685507328426016) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 7453223280784909303834) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 3416479) (lf 7305793449980110340134) (lf 188423)) (node (lf 8633913991695816810634) (lf 900825483422728216) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436432397) (lf 1080966172667183162) (lf 5436432397) (lf 5436432397)) (node (lf 8855513644349823500462) (lf 7231916385199915925512) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957193) (lf 837764098019508268) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 1008906378532012072) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308434414017740820) (lf 1008916274136907848) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 892989) (lf 7453277316283856453644) (lf 892989) (lf 892989))) (node (node (lf 1261025489527668744) (lf 105562176651328) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12550824091) (lf 7084369473998944649260) (lf 12550824091) (lf 12550824091)) (node (lf 15101305041) (lf 1080990361923141718) (lf 15101305041) (lf 15101305041)) (node (lf 3408169) (lf 5903651740395191353366) (lf 3408169) (lf 3408169))) (node (node (lf 3422871587) (lf 1053965467436007520) (lf 3422871587) (lf 3422871587)) (node (lf 109964384813188) (lf 8412580088802280210486) (lf 109964384813188) (lf 109964384813188)) (node (lf 136355549855972) (lf 882802292242808880) (lf 136355549855972) (lf 136355549855972)) (node (lf 3490135) (lf 7453376403172240179226) (lf 3490135) (lf 3490135)))) (node (node (node (lf 900799099506311300) (lf 100064618266648) (lf 8191264189316566958122) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1080973869248479256) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 8855446063959214129210) (lf 7449731143) (lf 7449731143)) (node (lf 958563) (lf 7674755336560062316552) (lf 958563) (lf 958563))) (node (node (lf 14026940553) (lf 1053936880133685292) (lf 14026940553) (lf 14026940553)) (node (lf 1466531) (lf 900825483422728232) (lf 1466531) (lf 1466531)) (node (lf 16644833480) (lf 8855419050058031251528) (lf 16644833480) (lf 16644833480)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 2214813709) (lf 981894675969933323) (lf 2214813709) (lf 2214813709)) (node (lf 12550856879) (lf 9150422824656682041388) (lf 12550856879) (lf 12550856879)) (node (lf 15504007363) (lf 8855473106447699329120) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 828753600967917590) (lf 3244337) (lf 3244337))) (node (node (lf 10773096719422698307588) (lf 1117021359509012586) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821735768159698950) (lf 1035927976699134006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 5534689829625983565832) (lf 131407411962059) (lf 131407411962059)) (node (lf 3514795) (lf 828759099197227040) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p34393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eea896c04b2259484e04981af240948460f2820ea41f1744040471d808e443205ec71d01794836025910ca41710b40405209820a121406d5207899243a2902c1052407121c06d44e789ce138c87452018f521c2a8ffc05d011e1bec8f751fd8e6a1eaa894c05d2251464e8c980bca2d70a8c8b551fb820a47e604a82a901b5115e04b84568e2f017405e871710ae1c2c03c800523cd47de17280daa32b02f48ca814288b7025c22d51f580d20aac06d51f38e1e1daa894c23305b244a48b551ef88de01741d691eea3e301748f7c41507f51c6e05e871b0e1e01e2390c721017947b602e8157028547ae2f6844aa1f3152c87c46f980ba1be28f4c7170179479e8b7821e907b217c41e8694a3cb19ec17851e387660f7a8f0c05d046200ec03a519b8e1e1dfa8bcc15701ce08cc14f800e8eb3152c255400f80ba466c3f88759043a003c0029178a3370174389872b2335464e8c98220a3bf19ec17651dd84ca0ba28bec015017a45f437a51db822e0c4a3b7c7f10edd476603381b30295475e33890faa3ab045c0a447b38f321eca8e9c39b0ce20bc238cc719017943e605e84ab21f21c5a8c3c1e5230d4746268852d0a0d457e034915e8493023412451cf86d60b0c1cc478f90be1e3a3b6c8270ed9473607b828905d1467e04880f70512467a8e5c84d0f3d47260fb83168d931b24370884b10be21723b1c8350ec5459605e916500ed1b2e35284cb0d951c1638287d4a2bf0aac8af51c7898a153a3f1c85f0fc5471621484bea24f0b341c9484d909e213238fc71f01791f3e09583128f1b217c3e747678ece449c169470987261c243c651c38746470607a9162a37f122406d46ff81e61bfa0a4c06703620cc40a451bd873a03ec0e551bb849602f48be8768a373215c3b351b7809644aa8dac1dd0b4a088a3aac8470ea91c3e423870ea357018411991aaa367017c05e9195028d46c6434878ca35f040c8d6c56503a546663b4919905a946ae01c8074a2cf459c16a50e98d2a1b84874883aa35316348b9c69522e620028cfc05101491d4e046806103ba467c1258753234f21643b45193a3261d528c7c061233d1d46071827305a91bfe048804701491bee3d980bd0dfe1c82379c7510eb21bcc37d870b0f62463a3d6c71b01791be605e87170e361bcc37c870b0f5a463e8c78078a34b02f41fd871b2347211c3d651a18eb21fc43d8519f83ba087a8cec3ad09d20ffa8cdc07500060502883c04b220d0b5e16b80bca33321643be5197812e120c06d5191a32202f2393c8470e4d46563939193908e1c6a8c8c71d2242050216bc71f05ae1e0637d8780a31f001c1fd51638122458a392c8570e49463602f803b01ce055c8c5c075231302f48b2d1650e15461e15b8069065e08928c2c8270e71460e1978310a2eb45d43a85181833a05028bfc8570ea11cd642c87348f53215c3d4517d90b21c620bbc09302ed45ee06182e88eaf045c0a447298e52209c3ab5179828201d48bbc72522eb215c385517390d220ea8b6c09522d945c637d875880fb011c03e481990be20628b7c759017a1bec38f516d8566097a8b5c1dd043945a61699167817a1dec8b2c8570e2d458e02780a4a2c301a415b915f83ca0892041c0650105457603482b703ca089a419c6670e071c0c419407f809a01fa3c5c0fb00f905ee049817a8e0f1c1c3c541f183de07c435146cb89ba1f5436587058e0a214a8adc1bf0a9d456635686c6a2af059c0c64701909a1c043cf8392a2ab1acc1f984ec8f370bec18947098e121e6a8a9c54f0d5213243fc87d109b945463cd878390d21e0a8a7c13b0649453610c8322907f20fc34a47418e821f4642787d08e631c14398514b8fd21ffc3ca51498f9a1f8643487e0a28f141c8a2c6950fca213c41f514389da45063e687d990d21f6289ed13d0d450b7e17382df01b544fe33586e4a27b00b40178586a2771adc09d84eea2730acc12d51378d8e1534262c84d109e1fe225dc4bb018e131289ac6a90992136a899c01b005e0f7a898c363225f02540f382b304b944b603280fd00f944ae0328441010543d61dd90f4a2531d44893c8570ef5449606380d7039910160358404a2471ebc890c8270e51447e203911d8b6216ec351511b85fa0c4288cc6a70b2607ae3708805109e21820f4c1e903d61a8a88bc06b0916101288ac6d109fd441603281032209444e24a80daa223047426c510f8352151a886c0fb2217019403e510981f643f23f5c8570fd5075608b8130839f075406181cea20f0194882c43f0101440e2ae84870985440617880d503a143fe03280fd010143f60328439010143ee08083a105e143e642b87c6a1ef1ae435f85dca1eb025c2458452a1e7158c3724433890a01ac20f83b3080d01fe03280ff086601fa878c6e10726217442f879ca1df08341038032a1db1b54224861721d7141437087e121d321a442d50e783da096a872c6d50c2e11242fa50e38d4a1b242c690e19096200e42f8802a1bf1b843bb883510c5437636a84490a15436e25684b501b5436635286af0d95435e09381748d9b1a9436650d58d4a1ac43654c3d86da0da461e50d386da0dbc5c550d18c3e0b2433450cf8dae0bdc1b28352a19b07b4158822ca1971b5429684d10a09432624f90c2a18f0b2430f8276a18b086411b46c78d4a1b1a861c3f30831) (ReplayFast.packedGroup 6 0x46646f18de51dc600fc81c4041a4f20104078922d1cfe39ac07a81a7073a46b2879c2bb0ddd010607a83b9245a44a470880411c9601448ce805101ea069c0ee829d011a092c3b391990ed60e3c3aa81d3043a0c6c735925d1cfe498c879525d8cc63a0c15d925d071949fe1c781d28e9b0e9c1fd42018ece4664917803f84961dac3a6803f030e080430d9260a4fb1e94370527b834e072a91fc08d247e1d9c1358ecea44b470413292250ecd49e69168e3ea3330a748cc824a8083077414e82670082092a918c3b3244f108c1f1502988e611d474086ed1d0501060ee876b0e9a01027c0c1210625394e15d80da808301040ff43b987723fe47c092311ca608d49139028a4ef1f7c41d52758fc21412939c33124df06c40a75227a44e415a934c34b071e0e327c0c3b91ff249a47298f8120ad48a60e2849d05b13e060be8f3923aa3e049378267245149c62cd83b307c549be14e80ed02ae48a4936c1db007649ae12591f300e949a61dc8ff9246348b4918523f811a099c0ed876687730ee4769923f24d6394c11a902920ae0c3c9348ed2a4d74824934523f9da648fc934c1831e71499e198814ea47f415c769922904d60a7401f923ea4c31b8492dc7a507290ee61dc925b223e40a292dc2350e3a394a1dcd25b24c2415a1dbc3b9076e1a8a932c19f0ffd498e14780a4a4c30c6c19891291f023ce438e8e5301d2055401c925f80ea45dc8c0525ba0ae0e7492d525d86120d8a92dd05724ab1b441a4523f83b6092c907c76b0e9a07fa905c23124a9482607d91ff8092442a8f8c85d0ffa15328f6c30f1fe147ae08184bca31346248d551e9879a136a8f3c30f1e7946d620784fca33b099405251938b3e19848c6c6d10bc945e62ad856520fe11cc83e5129809e48fa88fc051247d1d9e14e8766a20301848f350c780c2464a434c06b223d219e23b91fe90cb0a7c89446f380c61bca431c19923191d66239875890c3023c8f5485f80c646d242dc47923392166080910090af0194907484f80d6482a03ec0fd00f9211e0359208907f06648f64835833245e2415c47123e11d4e151875280f3017403c407580ba01d203bc05d00ed01ee02e807a8beb1b4c2fa45f78da617da2f9c6d30be517c636985f08a1b1b5428645098daa1422282c6d50a09163e353858e8b231a9c2c8421d80c20872125c08d049505be045816e87f7018c1fd43f980c60fe21ffc06307fd0ff603183fc84470184111421f80c2087a110c0610441051e02f81468287017c0a1414580be05120a0c05f0281138635484e089bf1aa426f44dd8d521372126c08d0499112e047844a86a71b5c1a9450b8daa142a283c6d50a0d0d6e36b835a86b31b5c1ac43578dae0d5a1aac6d706a9136e35484da90530dac86345938d4e164a2c5c6a70b151636353858c904f213c41f4811909e20423eec84f0fb91e1e42787868ec3213c3b04805909e2012411c85f10b51efe42f87be8eeb217c3ba473f90be1cfa37bc8470ded1d36423874c8fff215c8f446f190ae1bc23d3c85710451e963d387a48f2f1e9c3cb47798f4e1de23b2c7a70ec91d1e3d387468e671e9c39947fd8ffe1ff23f4c7ff0fd11f7e3ff87de8fab1ffc3ea47c38ffe1f0a3dcc7ff0f711d163ff8744903b20d440e4813906a204a3e0c8350f811ede41a87b6900f20d440346fd90d21bf208ac8690229205e4348816901b21a440647998f3220aa3f9c7990fe51f2e3cc87ca8fe31fc4414474f8fe21d3a3f7c8270fdd1d2641387488deb216437a474b90b21d2a370c8670dc1217643286e090b72174370484590b61b82421c8630dc1210643086e08d2b211434a483b90861a52391c8410d291bf641d8694822b1c8c08a40158dfa005237bc6f700291bd637a80148de31bc400a5259856619241b98262a2d701848b551818222017c8c051d18daa47428dec1a7237944e604a9138a207040c8814453812e114a055c09101550896034822488ab025c22a4459812e1162116c069045908a60348228844f01a4113422b80d208aa131c09504c5096e04a825a84bb025412e425f812a097a873c09521cd098604a8260880f01ac203415180ce0542042c0650109029604880a481530244054414b80ce052a040c0650101435e04990d682eb024c0ba4173812605ca0bcc09302f110260358408881701ac20551178776445a87fc04b21fd441e07f9106a213013488450cd80d2433292bc2bb237d1d9e3b3824a8f17019c3c55255861e40ba929c03724a30c3c767524f9c7e49360bf8dfaa49738440c18dfa8eaf019c3ab52498b0600ca923c117029b019c0a65245861e40aa3bbc8350eed490e1878fbea483013c05351ab81d246aa0a7c067029d48fe07a80a78122029a91ec17f200548ee0bf8ed8a47303fc2168fe308e23f7a91bc17f20111df63be923582fe05f474c477d9d92060c791476984961da442c877d244a0b4a919c26b04ce3b3a918c17f1da51e2e023878aa45f3fc4764900903060c3c791522d808e03cc885522b8b360f8239cc08b0e7148a61879028a44f05f41878f38a44b0e3c0e552238aca130a910c30f1e81487e0e7921d8ac21b9290dc565039d0fd61d283f50b3e11b490cd091081b01ac206473982de1ce41265115881e445290bc55b039d1db631582948e731db439c5215a10e08cc73547bb8f32)) (q (ReplayFast.packedGroup 6 0x11c41d28de29bcb01440534de38b3e48621fbc485097901fe33a86e4807f48b401f90491f92396c14f808b046603a403f8f3d23aa3e240ce811122523ff4922815700c207648f0803b10c61c2c38686f508da1c948bf83a50286087c1fb859f081a41e203fcfc900fe05f47fe407f80fe41f407c8fc901d2022c14f80610122069c1ce849b1f1206740aa91ab0e161ffc6f19081090241fc2ae81d09bc711b415d80db00d61bb483c847d20fd01fe0748fc901160a7c030807f1ffa065c0ac91ab0e161ffc6e3c47508e64204376907e80ff03a47e4808b053e018404880f500fe126c7c4819d02aa462224dc1a724cd01fe6f2847100d641e201fd22d1ca600fc11782331c9638c4020830f00fd0a3e14786e484db03e4053407f830e38c201fc03f01f2394c916807f205200fc07c807f01da394c6e3849b23aa378c0ab843b0da23a040ee875304da4662740c2672359378e027819701f236f68ce80ed01f20774030829d011a092c8cc876b234e1984387871900f611b46ddc40f097d126e7ab80ed01f23a04028919d03ba1d4c8cc843b232509b62cf86610bc900fe729922d1bc603d401f822f0466392c7188e3f02fa0c3c708403f9bc603d4729922d007e126c6dd8dbd1c6247b40ee829d02b246ac385917f23720874125824d04d209b417b83552362211224dcde301ea00fc729849b1b8d3d6638587110e261ffc93187490f020e3c914449b832e03740ee80611eb2475424d8f59245e0994912c04f01553d6606192251eb205640ab92671e053cbe3ff87210e161ecc7974f59832e03740ee80611d023d64132924380a202aa01fc03f1f6d48be0cb80ed03ba018414e808d04961d4c7ac876b234e167c387871900f611b41f8840f081642ea912c17d1ea9378e72981dd00c20a74046922d0122378c11782331c9638c473f80510082065c0788deb0e3e1dbc912521783d2083a6f1ce53245a01fc6f190299c6240a48f6cf1523aa3da40ab8d9f248540a60ee829d02b246ac6cf870b1f7e46e402892249bc701fc7298dc71bc6006c027805102923a040ac81571e05378e0cb80ed03ba01846f191d52052126e0ab8fa5093646b61878f7889370a7404682670076092c8cc876b234e1c3c38c849b00f140a60ee8061061e367c0cb80ed208246747ac4f818da213ea7acc29d011a092c8cc876b234e1c3c38c849b00f5378e6f18f5782b2055c9398f029e5f01e4741c00707f1378e0cb80ed03ba0a74046809110f24894030876b234e1c3c38c91ab1bc53a066cf817d1e5d01fe01f807f1f6d39ee02391049ca70ee47e24de989d2051a6f2c4731bca06d483f4de588da11d406d82bb2101371e02083b91b8e379407980f91cfe03b40cb81dd00c20a7404690291ca537961dc80411b8e37a4076819703ba018414e808d1ca63d5c73f91d51c4604446f2846d03ba018414e808d04ce1d4c12591990b3e1dac31d8e830dda3a0423e8e7b0866109c73a8407008a0e9437b4f5781220774030829d011a37ac729c71f0ede092c1338de49bd711b4239847108ea3a0473d8e83036a01ac7294de9809e442a6f1c46d1eaa11cc23a8f571eb206d47294dc9a1e60e326e3d22d030f05f47084041877200fc1178041245e08cc11781872412392c18792148ecf0ecc2064187830e1c7677181831e89061e8de924a808308cc93c81a701ea010438e921482c70bf41b1403f87720774046803f01d2058c6f18dc71b923b241358767233218740c392609bc7058c01f83b91bc6031408180e903ba0a748d68de9215e3b8c1358037049646643b5870f094201e26f4d1ed034e03a40ee829d011a0e748ea92630e163e0413580370ece466403c861d030e12841ca8de91bd649f27c0c1a703ba01840468ef11d5a067490b834b071a0c6c8b591710e3e3bce23984751f023bca90bc08d049a469c38c8473242e3bca8f6c1dd053a49ac771826b23da46e4125526b834e077414e839d24c647b474c815524ce3ab28f6c70b01d209ac01b919900f2060c2508f54a35b03a40ee829d23da46b2929c075006e3b8a8f6cd9f034e03a414e839d24c61c2c03a925323d9498e0ee917f2372497610e824d063648fe1a5838ca3db03a48d58075006e3a628d6cee304d600dc9354f818dda3bd26f1c3b903ba00fc0d3876902c601fc771476981d20a74046826b0ed1058e01f80e90772378c0b191ad1e46402491f80f9203647547b7819d23da0774030829d011a092c8cc91a70cc63e0438c523f9bc600fc0b191ad24823c8a912d19d049547b613391eca41f0d4487451ad82aa3dbc939900882c7378c01f81632012367c8f641639bc600fc6cf8ff100a203a41dc81dd00c20a740468f2323561c2c8dc824b049a09940b180a50ffe03e488fd01b08ea3e06239901f0dda40726f1c03f01d20ee40ee808d034e03d46f18201244a3d140aa8f971dd7069c77583370625378e88f8de29dd73e040a84de3840240e46cfc0e9053a099c936420181ea01fe0d38041873a072a01fc3b903ba0a740468041007e371c6e48ec904d6038c100403f807e03c40718dfb1de201fc6cf8eea9b431ecc1fd4d9f83ba0a7490692331d9e092c022920e807f077414e808d1bc637ec6cf8da104d61d9c8cc924b007e39ac6f2c30f1c95378e07d91bd1bc6012e025910a9bc7077414e923f2466) (ReplayFast.packedGroup 6 0xa8c1cf83b89de71c9c0289041032e065415682a323c21c2c9318e81873e4022393c051033a065c0ca82ad05460e6c931870b23c201d401b803909323a04756449987360ab48e68f7909363fc2028c2a303ba018402884991dc61c9c08092368e4f0ab40468ef30e3e1dbc12582650e4e0ba2779c2ad0e4e0bc433d8671215e11d48594727873e48da24cc499018604143938ef302fe3bd2393c39b055a023438f87ad0ede1fc4393824d04960d2c1329113071a0bac18d8661230219043388fa89deb0414080911e9de73bcc778449987360ab404682e905e20994125876b234e1c3c38c8ef5006e01dc24c907502fe19ec80d4ef58cf619c477884751de93f7e23987fe8773498c385925280a3410c15180510e1607748dc824b04ca3f7c80483b901ee458a843c0670362036a7efc0510e160a8c0ee91b90496099407b82ad07360ba2028c0f7055a47847ef839b00a240e2821c2ad05460e7c0d390430e16498c1188fdea0870e7c15691e11fbd41068cf90389fbf03dc15181dd011a01848e682e905e2099433d8671049641048c490429fb73f8c2078415082e3f7c8438fdaa35b08c47bc830f1f2d46660c18f02a3270e840e5517980b2166c1f246ffa2a20e4a0c3cf39007e061c71880fd0dfe3da48bc8fd6a21b195c37746ffa32603f403282ad0546077404680610dfe0ba417882650496469c38c846d221a46747f281b51c4646628cec48108e63f9c3398fe2a3333c547db80db0122062475e510d81fa019415681a72219464e0cc8fb7237a3f5a886c0db00324432711c0fd23fd1bfe1cd8fd6830f061c07e80f70202493a0c3c6ff030e388c9398e6aa313469c847c4750e3137ae330863e830f39ac0c38dfb20ea05fc71f41878736423c71f8091033a0a8c0ee808d00c2061c0be82651c22092c02791a70e3237ac1368e7ea11f067415682a303ba02340309189211e1c627fccff905d146260d38091055a11b406d9097802e029a37fd0970dfd45e60a4801b2215425e8bc8099212d45e604c9099873e0ab490690488dff1bfc84c511383620ab41cd83310719429e313909b8c92182a84cd22d212f47fc3be478b832e06747b746ff8dfe1e2c771910d00360522848c2a303ba023403087ad0e3e1d543b7925c8dff069c15691bd1f2e0a8c0ee8061033a1bfc771508f85d2469c7fcc26504951bfe032808d01221bfc06d826508da46ea7e2c2af0ce20bb20c3c6ff014a38fc02781869e7300fc7e28f391ff23b4a843c05924e1420633d84be8cf319e43724ff982fe3fe483fc10120fb0e7c93d5079854a1eb279cc03f01ee3f1483c8ff902fa490479c5079807e415c07b9075874249ea2b1c563051a1b92834c4750ffd400e0da838c80a30144801504985d20bc43178296a0530ab40da9204a0070a240524de3836a378a7e8c13102360c427c8c57d0c193d661d383f88083019403e403f807e01048434f418f321d6a76fc1b100ce495a020c03f008241ba731c3b707c5392e248840c9bc70aec88944338922102a100c5770c19010601f8fd7040205fc0204201807e3f5c01f8ee30082080401f922d1cd610cc0ac81571e8a3e5c6dec1b11b3f045c0a544338772013c1198d9f032e03b481c8433018a030c07c90af1b7a01d403d803d082a427c72590a69b7b03b4046829f00c23d62219c2330772013c0cb8dbd0466467491743ed892210121dcc17d1e8900fe01f83b9209e3f4476f923d20d23f440458edf073a46f473180df006e060c7a091d51f220674088920b034e07741518061039e072c2b2855b018a031c84b909924c611cc38587ad220201e437b859f081e0fb41d2840721210ee601f820100c20a7c1dc80ed08663f2475e808d03ba09ac125876b234e1c3c0c48f1523aa3da40cc87191bc638c4119803702ae01d26f1cebd03123c54024910b2472020a219c433247605fc119817d1d32475475681571b3e4942219d23b1bc610ca740d1d51d31378e0bf8dfb1bc649cc7564de382fe054c74c8049225510ce219822f249a05fc8db8ece9b8f10e40414433a46a0c3c1489233140d0ee6100829f007e0ee47e48ebd1f6e077413580e3034e092c3b5870f237a38c4119803700f24664250876902063f8a1dcc201053e018401f80411db23ff4071839d237a396c11983b908663e24198925488670e740d3808b033a055479e91af1db200dc83e8dc70ffe1c2c03c840f082e105483a907907e3015c8f143b9a37a396c11980e3053e0ee47c491d503063cf21dcc03700ea1c2c1ce81a7011601840ce87ff1b8e41f4081917903a508067e283b9209100fe916803f209e3f448348e630402400c8148de3212e0fc411884329ca710a42024433a05e0c3c72943f5890a10121f8d02901ce065c04583f11d02022c08883f487e303e415181dd00c200d401e908f014a099412587530ed6469c2cf870f0e3210cc03d83f121210fd615181dd00c201d4385917f0ffe1bc41fa918ea05305640ab8f4123aa3e426f1c0e7032e378c740cf9123aa394e0be8f409bc7022c15181dd00c204446f18231205e01447298e81007248827abc42308093a0603b870b0ffe1bc4236847108ea0e94848909b0b6e1032729c417082a423c8488e4b8b3648c26f1c1110116378c01d8039244240ba6f1c2a303ba018403a870b22fe1ffc378918f08da))) (q (q (ReplayFast.packedGroup 6 0x149c7f343578e860d5c3ca86df01121d1404588a086af41044f387430dbe19fc045808d0c3a185c31289f513e223e42bb86490c12094c1ab48a1831e06fc45050418c421d0a39ed1b10e79406e12986089fcf27347ebcf4513491f1637086810d8d0d5e1ab894c8e873f9c4b48fd70e861f040478089134a1f14234846b13ea127c1e9898b0bae279a7f3cfe706e625327f3c3691fcd3fe6171867c9fcf1b5c045808d06ae1e5c37086a9134919fe04780890c2219fc4fa8f790c5a207c4f387c308d60f4c4d2467f8c223fe433f87c5811e02247f3467f8c22023c04687c10f8a279c318862911f227c436985f70cfe406c42147c58f8a1de43088089011a3ff44f8862b11f22334315901f91f2406e1b3836b201325341b989689ffb023c0468f569ff318440478089103e1f0c7f348cd84f607ec4664ff18d8e213440d4fe7894611a27ebc08b01120db40e0818e9f6f1f947d4c84d0d8d3e2624384b901b53de6047808d0c5a189c4f389f11eaf15b42fb4f458996142a79ec0610f62468c8b887ad0016087a79cc08f08f61ffa78ac09101ea036a778c3b31ead3b262d588130e4539fe02980a69cb70fec90080788937068c24d4e4b8352040c9014e3f80be13a442d9123028d38c62be86068e3b00f420983fb0ac7480403b44b18356047c0b9449b8a32435a24cc12505fa05ca136c04d21f9080608c8187834605ca0a4c20f05fe0c4a028c629040101060b98177024e147201fc03f00a201041dc8e5b030e3ff40ac815720de052479e424d881e3e020c3cf7920dd05268ea8f8880fb014c052404180a200fc0c380dd0082039c07580df00fa406c764900904da052203ec07d1fce09341368ee2849b3f9c84c8ee301220694156839f210e074c258856305dd01f677890af0742126c7d281551eaa4704146921e8083061c01f824d008238c47db806501c201f475e4041849a061c01f80410932405c735818701ba47fa24cc49901ba388a126c24d1c7e3f5c71f8f151cd64414023871c9c7f01047f3803e8083061c01f8e3f036e03bc7f880411cfd09360c3803f049a392a71fc187007e38fc78ac187007e0934735922d1e2909360d3824c9e2b42bc0728ee29c7f38fc0208ff0849b03748c9418780a2061c821824d1f6e05640ab8fd71e2a47547b4424da086061c79c8051007e3d141268dbd1f513f960d8814a9f530ab482081571fca3e5a7d3c43b23191e2e08291de849b0a8c0ee8061011a0ab412680c3032a06c40da8fa702ae3e5c83e878a9f4f0ab4046917520121e2e38f839b1ff109367a28fa91b3e0ab415181dd00c202343c5824d02ae3e947cb907d1f4e0e6c38f87ff21221dbc3e3807304961d64132866105d5093615682a303ba0184046917520121c7c1cd876f049a092c1a5826505d60e3433890689f533d1483a82ad05460774030808d0f1642cc38f876f0fe2092c132901f02ae3e5c1cd86ed05d643047d4501f83ba0a8c04680610e3e1dbc12582650fe20ab4804839b0dda0bac80f90c18cc21902859d11f02ae1bb485950bda17a11cc23e90baa17b430423890bc9edf18743334f459e8a05267b78149222604841b15175a03611cc80e4f459e8a05648044f6fa2ea3dbc0ac8f02a2eb05540ab8f22a2c7161c3514ff98ede3fe2859cfa508ea3ea284cd0991f2d42c608081caa13305547a2507d9f4a11cc7d35075822e4762834c6c10ddd410e83f803e877f0efc1de86a29fcf0e8490d4f7987423de26fdd175043d09b6027826c80a301446fd803f01d6039c7f3901b2083402480bc2ad1fcb0e6c2ab4fe3876e0f7a7edc485080d37ee028803f1bf638c406e80411d7a03947f18e23887e02126fdc05101ba00fc7ed8fe51c4637ec0708e3f20ea39aa7f2c0411cd60ab406e839b24f638fc07785571cfd3f6e7ed8fe524953fc67f880e101de3bc27f8cec901ca406a7f3c1a7073e03740e54fe581ba42643be4fdb81ba010483e84989f7f209c3f285049c97482473544999c2205f471f40519e7200fc02884991c9641ba77ac6510ddd392e72582312056479c725823120560e6c15691cd1db2060c7e44e4b9f923bd47258ed9073605fc7fe8f79820249ea725cf3d07360ab407b91cd009e40ac0ec803b23c21c343a58e4a9deb3f2477a81831db13bd67e480f7073605f493d8ffc9de707648f091750439392e052826503fd1c9e17d8310893300fc0288e5b077303f40b4c4410109014679c8061007e02340ee82a3030e0ab402881691d7a00dc1dc82311f7e3f5c1cd84991f6e155c7f18fdb00ee1c2c8dc824d04960d2c132911305d619c47b48fe7033241a22abc10523c9126675e8037020243ec174867b04ca3f6c12591f300ed0ee601b80750e163f5c0ee82a32372092c13282ad073645ec931416980a20ab40b482311f7e3f5c1cd91cc82d301447eb80f7055a0a8c1cd91cd1f7e47840b4870b032a498a0b4c2ad05460234030926d23c2099438582ef0ffe498c8ce81b51fc901461568051032a065c0cf816904620ee481c9009216204041cf82e905161b942ab81d0877301440cb819d02d208c41dc819524ce3ab48d6919887731264820416980a2067c0cb82a303ba02340308ef307723b2480e803700ea1c2c8bf91b9231e09342cf81690de21bb41d2901f0b4a392c80b43b99de61c9c0288195055a) (ReplayFast.packedGroup 6 0xc3c028910b114e277c0df8f5f1e1205547144eb584ca032c05f8091003200a404982ed0dca189c31688d1041e45044f446798196099405f8097012202540498eb51f92453c7dc82731f8e0bb433c845f1f95453e1878ec29d6f0244049826f04ce3ada78ec3470efa0d9c36b86e50c223eec78e8ec30486453c49792958d624a428a7c265019602fc04b8019012a00a40288627041e0bb48a74f1d868e1df437286111e1e246c35892929e1f025c049853d0a413b0e04a8f0f1d8605fc0c18f1c9d873c3c04880951d1e05f4761529386ce1b5c948c6a50d91453e04880950126059c0508e2d1d6e099c75a5141814207ec7584e2b82ce246a4e5cef71d0a05fc77c48ad8d6e453a3bed251019202fc04b809112b638ac0b389d31396149c4f289af1f7622b40e6812f037e1df4744845f09fe10ec79249cb92b64944715816713a624dc04b80930a42148c4e5852b098e26bc4568fc18d6e04ec09784ef228213727ddc027003204c27d8c4cb09b93d862b68243089217da716c091012a024c7588fb904d63eea715c09700320254014929104ca38ac187820f00a22804121839d1e1d38ae94880cb0052089446c80bf0122006404a8093115a442c7168eb11ec23ee4715826b07360e740ab8fb09c5b025c04a809303f627bc0288a01048638b41188fc0a5230da449b82f7120e024404a83550f2220141cd829505221844318862b03ee27bc93d8a00a51f16bc351528d90864a2e3818664a51318ac37252878c5e0a52942c61904860d642f98793903a1e4a419c83310854a0e4218faf900e162a787c091012a024c75a8faf03123c3a940c20b052d48de36b8367246d49f60b389cea137025c04a909aa4f715b42c652798dae48da939d2730c3618544fe527393d2184c4f552718f3e213436652678d62499a936c78f0f0949ae04880931f663ae40c48f10a4cf0c94363870710a9498e26e925d8faa214c86a5257812e025430c8623125e014449152538e0a1372928c027019205422aac5551081493e4d284daa49b192433e524b8d4a1b1c42592459006208c344858ca47b0ac40f68226a4770aac9145239964a0f3c58652378c32090c91ac84523620d4a919c1f303ea1a8a917c08d053a1c7a914c1e5044d488623d83ad0b4a0ffa90fc5a507f9486e08890e4a433023c23c87fe83ff08c40ec81fea41b03dc14080a4a41706b4904c36102e548162f4825ca4070404900c1a701b547de08091f38352036a8f6c4930815479e33d8485097d4796154827f23c7079c12d51d5805e04c28e6c61b2011472e2b690e2a383164c870d0e10d8d46f62b68590a377016473151ad88be117474a51a986d60b24878519d8cce46663818850a32b1f4440d45638ac60fe28c9c4530c1d0ca608180f51d350c861908687065146263cc87709d7b112475e5181855a0e328bdc7fd10b945d604a82b301b5448e3308642a23f0adc11251058216044474350fd824a05ea872c05f232943068f98248a16709ac84cc1dd0491424602c80328aff15fc83ec6c30d4541be14e81db04ce092a821c66305b141060d5811f02a1279e24589e6a03f06b41b082b307190bce1b0913885d70bcc06282ea986b0db461a50098ad616327fec4c909b93f9e40688008dbb1b7c36e86db0ad646a27bcc23122013b6608c817293f71d040c849f5868e0e8a4f8c6270dc9279e1dd840687cf201440d43dd87ba007c1f349db90861c0c33449cd876a0f7a4dfc69f0b3926963ea885c931718547fe49698f1a200c2c5868f09b523e61058316919b0bf418b48a186da208a43bc843103a17da410c2fb06291efe12983628e871f443c846538aee181a262c4c50d8d17d63ea88530d8d15563e884dc86b7212c36343578d061b1a0c7c7bf0ca6063c3f3877701120234308835713e218a431589e7119a23e21abc18f0fce20743a1861106ae276c2aa89cd0a4e14f4047808d0bea18d41ad86ef0f871a6428e47bf86ae276c2aa89cd0cff149c37245558aaa27d436a818f0fc218744d286a9108a194e1b68369201115560c787e7103a194c2aa45fb85ba47da2aac67f0bf60d5c4ed85410a86063c3f3881d0e861ddc43b8087011202342aa867d057a0b7c4b4836d055a036c17288f90c4a09e233fc18f0fce20743f286530dde1aac35c8fa913f5194e04686350c9243944f845fb831e1efc3f3450d8ca6036a0c7c35713b619fc28685fb0f86063c1ab89db0cfe1b9240fd1cb07291f0e2fd835713b619fc372862f203d11a642690d4831f022c04780890c221d0c410881f0e8e1f0c234818f092e06dc2b347bf903a1b943a1c6111ef11436045808f0a5614f44e689bf09a214322fdc9f506ae276c33f808f011202343a189cd0a7a18741ad85210a3a1a644df86ef0c6a17ec4f885f51036207c42687c308d212844c584f321b227ea2fdc1ad05760d5c4ed8877010e023c044808d0cae036c37285fb1db203e478a856686b727d44d2835713b614f41ad87bf11421bba3dfc61d011e022435586b913f61b1c42587bf08d60f4c4f3894d8c521b921adc9f513e20d6c24782bb0cbd0d6e369861d0d52022c047808d0dde1aac35c89fb1fce1e5c363884b1032208c2fb8ffd0d22279c372835b0c62253447c837306d625a27f3c8550d8d3f5e32f88a18bf21b923a1c08b011e3f5a33fc08b011e)) (q (ReplayFast.packedGroup 6 0x237c06580bf003200a445a82ed041e0b1c0fd8219204521f62ea894b041e22d40fd8219204913064a488df019a032c05f80190052174c2e785cb116a24ec4ab82ed0986252c10782c703f6129c818409b9216494404b8091004e00640498943127e04c444284c9025e04ec7e08ef71e06272c29585030ac214844a2403fa4a2237404d84c1007e23b404b8091004e0064049813111d221f4264812f02763f0477b8f03139614ac28185610a4223ba01fc67925420d9c4798097012a024c4578243007e229c2798097012a01449288091005600641f189030a4e157c4d98895120f04ec11f4903a4a20244013801902623c3c4d9899b112a0284097813b1d09229e04b8093139e270c29385210a46269c29584c71f82229a457c0270032240c2b088ae92070bdc1a987910fa23c3c4d9899b112a23660978ffc8983026c4f48679120e024404980a11e3a274c0b38eb8813727a404d8679019a02fc481891711b2130248bc67913d2026c483890313ca245c50288d98bae23644d789070056006401489ef07ca083c1e981fb2069245e4d780970056006404a84a3122e280402889ef07ca0f4c8504917848641c2481c9af13ca033405f802b00324a8c4c948ff80e6399a47ac1fb0b25027e09584dc8137026c33c80cd017e0244015801911da26dc4cb809f07be12f44bd80a1079a127c77648af82623b0a1f5c6171ec1090633586ee847f08fc757845d1d5508fe22f84631f41026e35c8679019a032411f85470126026c4cf83eb1335026e9288679047e22bc04f80cd0192151c26488f504821aa41b380cd0192151c36b852d13021bbc31a809b13a2187c253928c8137198404d48fb8cde130a47ac0911dce02fc04a907304d6422c7e286ee91e7032c0148224915f03340648547012623cc47783eb82ce14b47ec423f91ba1b5c33c8097012608fc29085230a561a841f588f311d222bc1b486a911fe239625191f087d7033405f8097012200ac00c8095013e12f41ef83eb133e25dc050849f1db63bb412183cf25250fae31283670dae246a120c9850d520d9c36b8625079a493a11fc67911ba1adc17b86d7012200ac00c80950dc6027c1ef8917130a23cc4cf83cd01421aa426489d71dae090c4ef409f8196032405f85db039a0bb41d1409b819a02fc04880870056006404a80290126101425e83df0136263c05085d5130e083c45e83d303f63b3204dc3cd093e3f747d0907721723bb40ce811100be08fc12083eb07de027c04d917c915f0334065802b003200a447489030baa173c2ed88f507ca089445788fb081a23941e9821907e6417a48bc6d7122e23a41b486a911fe21743ea8ffd025e21f248bc6e30cf21b5c04b8091012a0d9c31289170d3a1a84306891b134e02841218ed492371aa44d287ce922f024c04b85250a5618941b386d70122025448b80a112361a9c6d489a3048601444d3491ba54a06fc44649178c4a19e435484c910ba1f547fe84db0256189442e87fd10861ddc04b809306260c6435081f70a4a14ac952854d036e11941d182bd04f91f3e3e78ffc91bb27a436b8679012e024c49b88dd06ce495c75a891f2066246c48986a910ba1f5448b926b1ffa14ac09585250d420c4a935c6d724ae0d9c354885d0faa132495281b709ba04ac0be926aa54b45ec2a75033923e245c2968501019a03242a388dd019602fc00c802909ee17642ed88b305da083c491893303f60b1c81952a3897a0f7c24f83cd21413ad633c92a302ce3ad446e52a39e3a246a950c1671d6b02440498eb4a137189c84d49d7812e0254028860d13ae15a41e9929f90764a763ea84daa5371f5441d52998d8a13e294bc62d0dc94a4e4d3805113454a1e2b585a89d6b028475c49e9a50e0d9c35286d71d6a4a4c35886c71096208c308861f0c32188c4f5909b13d14a4e3529257229f208c7ddc84b0d993c462be86550c1d3ad604b809500a20d9c35286d71d6a495c497882310961b1c34392369d6b025c04a805106ce1a9436b90d51096208c30c8eb48efb3c7c788817f1d2519e61a3877d0cf23eec8a7928791ba0da435886d70d4a1b2447fc097012a188430b88f500a223fa8a7c39b229d4a0604880950c624a0293ec58b07a626a28a7c091012a0a5414886110c6207dc36b86a522821a0c35889230b1a0da40f551418dae3f261b492909f770d1c3be890b0d620d6c33c88df012202544018fbb03ee3f241cd82949f97024404a82e3250d3f26308862b0c62254c93d894a9f77024404a839b05213ee637182948cf30d1c3be867912163d7c45a86b10d4a025c04a836f21aa212c41186d312a601444a581fb24953d7e04b80950c32188c4a9805112953c762938f0e9e1311ec3218e2d8fe21c7a223cf1902fe3a2a222c445088e45f233cc679073a38b275bc6e10e8e064233cc679068e1df412186e3012e025475a860b0caa3c2435886ad124d3ad61b386d70d4a24bc35886250d9119e61ce86789c5708c41178e568cf349441a3877d1e3a19e47158e2d9f763b0a715ce2b04ca090c1a88e2d1d6938ae75b8f090d6238aa784c62525253ade04b80950126148c290869d0dda183a75ac097012649f429186a11f760c5a716c09700320254014820f00a2229c49792671c5304ec4e1467984ca02fc04b8019012a00a4049867904863ad475b8e2d041e) (q (ReplayFast.packedGroup 6 0x1bec90f4a058026001472d48d3868e234a47ac62311e9279617183a291a728144698945112e27942ed84a3115127960358025002e222420a841713ca17541f1909c940b234c50285d300d201947268379132528164698889128a01a40328025002e28147268e6707c60de44a74a05928a01ac0328a0491a7271c4694a05882239a2500c0651ccd27be03589ef082a105c7a549ef80d6019470784111c1926de0338065136d275e1218f8687af0f5c37a48d3928a27bc27b85db0ba6234c25189c291a7275c469428985da0a242328ea893fb04dc09a917c93ef105420b909c929f253c4ef88c893df1b44034806513de39324f9c61b254927be03486d100ce3dfc06780c100d2055c0e68ff493d7119476849e98c621b924f2c897094e22a24efc5d90baa22e425388d284374784385821b0ffd271e35e83431291253e2e585d5129e271c25389d7926208644f9471d874e1c724e9c06b00d201947289027046a41324a7c5cb0bb2253a4e8c90d059a24c24e7d19b05a9271e48e821913b1270e48e89d9043223224c9c879132621fa4e0c9bd122a086446149b78e5226dc705806700ca26ee0a98e1c936f019c39480651c711ca6394815702b23bfa394cf1f02aa3daa0a3c2230e52051a4d9c1551f3126be0ab900c935305540ab8f26934f019c0328e271c86054c70a49a39cde3e6c0aa8f48934324740e1890c933f260c44481c312b9266e0ab81591e09265e4da81c312c1251636889449327086444f498f8182034c25e498984fe0ba24a2c0d301a2033c060806900ce019427b85db086a10ec4a290a1216a3e6482c8e6d06f2151c4bd82330462422481d82ed05120a2c77286e50a22118c857498780d6019c0328f951cd2055c8034985913e22241f9888e92f721e4461813b1161256e724822f1cb9255e03480651c9a412c11a902492a708cc118902c929f243c10c8988928b0194736806920b2034406780c103a60bc44a29089046621e24a5c631041626fc188494980d2019c17d833e928b019c0328f991cda055c805494380d60194734893f8466421247dc0d3018223ea49bc7110f5e10541fc800700ed24ce14f91008de71bcc10f4927a2a20e52491c1ab0295247e0ec82cb854e087a023c0470595246e0268dc6922f124c20349138afa183a485c0d7018e074a483c3b508a5240e15080e30f5923ce0f8822491df140c0b748ed80be068438f48e987861a8a46fc51b21e91dc615182228ea7015c1f242cb81e60202162c0630b4a023c2f681dd058a440410f87530eb60b2c3cc863e858b0b141258771234e1e6438c82cf0c7d0b1616382c51c5a18fa46ec81f0d99235624785ff07861152465c57d0d0e1a147188609088608f4282914b06a5231e421881d0be11f9e40e87e6918305841aa48b5825e2682459c069044e00a406d48af9096200c2c548a78daa0bdc0b391469147193c440c6bf0ddd19e6310867880930124041487d87a21b762b6858a8cf30f3c2c543d987a225a2195c6370ae617c2088c3d907b600ca04dc097012a3e42043c09b007e0cac043811101220254308861b052e082c46541118cf2021c45988cf0d6a026c17b803f0222233c36b86a70ad6231c46084c921d220ec36e87d503ee3ff4138c12b0631021e01f809b06563f2c06680cb010e249c45189230c36220443e82710cbd22062b5861b0b160f4c489487d807e21f404388a31f9620243fe86b90dde14ac2f0888109e6456c48f48a3a50200fa442d0a51ce2104c8564087807e4a0404b92510cf202fc00c88852216228c0658029044a021c01f8fcb0122270409d8ea90bc2117c21d8f98910b00fc9408884912b3934829841320a9221633c803f013621f419580cb005208949288fcb019a032c442865f0432025c04a85e1086a10ec2798441112a229c04390471efe41742f68e28914f226444684a307a641822d6c5ad1015225604b8091113a26ec4838086910b086435a809701220254315860d052a0a5c3058569057a07dc31a85ab102a16b63b2823686571b5c7e58097012a24cc46a89f705ee086435a928113d61a9c195856b0c56182c31a8ec9138e13244d4432b9f9627ac4fb89fd0ae649cc195880124f90cae4fb89fd0ae627ac35386b511aa08643c1880d0dfa16b419584e5138d21f601f8fcb2502177a138c271012e024404a80510c56248c14a8297057a07dc33391cd10df20144184271812e025431a8637125e18ac3054111a502232a04dc03f2502252c92886791216221400c802b127e0f941e98f930276250a043cf9720ae39ac90a81571d0100fe01f809b12b6021c33c890b0d62494436386b10d4a237c7af80950126212c424878304e2208c36a868d0da637646d98db906460a8c0ee819d02221ce2138c95711be032c05f8091012a22d417682c71dba09c483248579bf601e2043c679007e237c4859251019602fc04880190052089445a887d042a08644a788570b92252c10781fb1c923b2c06f8f7701263ef404b9039129e19844378087033a193c784903c90fb237c04b80910032025401490471da2415c135826f2096409433d820f0b364164260c45d20a5026e01f88df121619e400c802911e6026c260894f10fa13044a788df019a032c05f8097012a255c45a82ed112a0b1c10c904f00a241144a9865f0bda414244ac94b12ae) (ReplayFast.packedGroup 6 0x3ba23b4c06b00420a7c151920b20cd14e620780d3018212f4067802100d601fc1628e2702ea149c20786e50ab226a2162c0c1212d078604681dd0de901fe03f8ecb0ed2385c035806503c239a473384111cd9078688a807f8ed2385c0f0806b00ca21cc7098e4f00fe39cc71e8e0f0aca39f489484651bf101fe6cc840f00ce019403f8e1f1c7606842b286e5058a39da03fc5390aca3664207807e8a73104423e8d990a920344032805b13a227bc72081a109d21b948948dfd1caa399429c8e509cab19dc87d4e5181120a7c07187209c9f384c3b48e1700d601947348e671c7210442b28e6c9c4b01940358e6900ce3874274847d0a7101fe295807f0acd384e0f0852b036e385c3b48d990dca103c4d44d998042005c2af813113a127be03380651c3e104471249d180ca27bc70949a98dc626a42b34985a3321992439c7691c2e103c035806900ca39447278411130a39523b4c06b00d221cc3b483af1e6d1da63b489d11b3239e62af86e49b33034c4e880c1081e12f24e8c7691cf2105c439806b21523d44187903f0462019c0358fa310f2055c80c899b8dca158470a47699cf2105c439840f00d6266c4e8876903b226a46cc49d180d626a47a8499b9cf2105c70b840f01a60304035899b1c851da673c841710e60784295840f01a601ac03380250da23abc4d48fa3212627440d080e904661da4761886d0bce167c499862908f2115485e49d18dc614ac2b384fe931f15944c7476981a2033c060806b002e008c33a86270c5e19ac4e887689d87034c06880cf018201ac0128017004617743148631097e115432f876984ba029485d90bf20f61da47774e7990e6385c2078e788ed317b43b44e7980d63e0484e4e7590a21b32439c40f1f0210542098e17081e034c060806b00ce390c7c98873097a055c2b2900490e710542098e1703c2103c06980c100d601a40338e431f26414c25f88730cf6420a72fc243219d396638286cc8a731fcc29c4e17881e139270ac0cf01820732439c47d00b6068427488731c2303a4119829f0ffe4394385800300e9380e0ee91009c030a8c8c74df784623bca6e3c23d219d36be11789329b5b034406082f0858b1b4423880651b5a39641518daf1b8e179c33589d10cee39e473a82c51cbd371e06980c100ca009400b8631014a11546fb845f1ce936b606880231b5a09746d7c6270c52179a6d6c6310c5e179a6cdc06500d609347344d99861e40fa4d4c0d30182266e33a84be83c30ebc0f049858abe01fe06980c100fd1396012801707bd0ebe010801702610c7e850855921450c7631786e483c30c740f0806b00ca383c76183ae863b078403580651c1e0c747a88f5300ce3c042ad8f2102ae01ac0328e0f13de01a479b840f004a005c1f0859b1b8e3cb218ec06b03c23d4c2ac831c80ff01fc25f431d9d860784032806b1c1e01a479b840f01a60304261867b07de3cfa0f0c1e11d86103c18e898f063d0fbe11988c8863f103c2098415063e3d321d7c89700e6232218fc025002e0c7c9158f30863f01a479d823111910c7620781e1082610547618067063a15647a386d10ab63c94073899b1b5a36bc0348f3b1e8e019c782805b111e21ac45583f309ca13ac1f786c71092077c18f82a70dda3d7218ec0671eb63c1c7a785651352034c0608025002e12fc1f085c9130907860328e151d86103c6d4806500d2381c0338dff1c16034c02d855b1c0606642ac8e1313de11c420880ef0da20c741f984e509d607841d7831f011e022c7088e010b1f146c48343af80ca01a470380d101820a9c14f8e1723a6382218fc199017a1c7c3a49171063d07860328e0b0da2366c0348e071b3207640f081df1c0a2004424859b0b1e1b1c4f6431f8332088c18d813b06920e3c0e241df83c2077c37e431d80ca366c0348e0700ce37fc6cc805b10e6272418e80650dda385a18ec5a5054e1eb48d183ff00220ec41d791b3063e0c74766c6c70dfa21223d7c7af234644843d6800902853b2e207898e9d87152437d854923693aee2b686150b193ad62f385e50aea1672757c0d1018219dc2f3863105d93a062b5858a9cd7033c06081d29cb73e4c0ab90049c8742a4716c413214138a601280172455255e4a989569c4f389c7da81831d8d389e0c4817d1d753836366856d0c2a22ba6fdc06b00ce3db40aa8f209bb321b43ff4dc7846221e26dcc39d03a536a637d84fe93bf009400b862d07c127460698025128927062d2864292b7067490d49458c4e1152469c2a7053e39c43388e5c8df7251446986d10df6270420780d1018201ac0348065004a005c4ad8e6920aa27dc1f185d513be0bc44a1495b881e0344060806900ca009400b84150822393473383e30baa277c2cd82f112b527063688065081e033c0608025002e074c44b8987082a10441ef8e66934327dc73446fb8df6271c469888910e31b4406880c100d2176c2e9888710f222a41788993059a412a37dc9c7019e234c06081d30da2034437d85db0ba60bc443889a1116227447ff487180d2019c4388961116e259c4cfc13b132f08647bf4871819e03040e9806900ce21c44cb81c30276270c7bf487180d2019c7fa8f6b0276270237dc0cf11a603040e986d1128a01ac034806700ca016c438899f121e401c7fa8e391ed6403423880eb026e04ec376900f054e))))) (q (q (q (ReplayFast.packedGroup 6 0x25a281ac1fb21c540ce26486fc9f2f3e5c4045031901a2122813c56b0d5a438a811c7a5239d4066354924ea02305840c6500f8fae1ccc0af500d8fae1ccc0ad4ffb837a473a7fbc6b90ddd231e31a88c691d30f044744ff18b9e176c6834fd981b2031c7ec427b814209ea7f7c6210c4a2ed27f0c6990a3d3f661748f909f8316742eb83de9f7b07049304fb5857a0a4a7d4c22f07253e5e3ea84e09f23120c247867c9edb135c0b8851e9ec3120c22a48778c2e21da7afc4cb099235227aec07f13053d6e369856d0c2a3d5e0f5858c9ea71b4c2b68615118d3d4635d85c69e9f07040de8aa6898b13142a74f4d80fe26424aec07f12b93d2e8a583589e7f0aa41314f3b903a3cde30a8f569e6317ec33e4f2d8da615cc3568ecc9e4b1afc2ba85c69e1f1f544044f098d7e171a782c1671e893c0e3568ff106553c060fb859c9def15ac30d928290ef15cc43b4ef3820a0bc2777d1110d453bb62658f452292136a365c12f0d953ba601180d104c516a61f985a89dcf209c40d85f69dcb0f4489a4edb8b8e174c202481f903e435243bc6d310ed3b5e3098d8e9d9706fc5344ec780fe25ca73ec6a71cf93b0e3578fa89d5f07b4158826283a3070466c41a38346074273ec6d30c2a15b443b4e779b2e186c6c64871863621c24a7c48f129d24de0758936920702244814e7386ce4a12732c0f1208538fe0d08e3e90cf03ac433486581d2219272ac36922ad2216315888483c301840f048ef833e23ba43ec61510f907fe01d81fe9ca304148f34e4f855a480a721c4c91f811d66077875890c311ec430485f854a217a42dc06310b5270602c89c09c8306bc1624e3d855e475a71dc1a5029538a630a91bc9247047c491432b8c260caa329c6290ca521ce2d988729c4b0ac48734e178b4a1bca709c4911de1383e251854c8e0b1c1486c4dfd83f6188c8044dfb855608aa6fcc1e50451376630d858a9b5f19a48cc86cc9b531c2c03b4d9ba2ee01da502c48f056a180c32f46f3940a1bca3b8c1dd0ee130d61b48c349b33187430b86211b15280607e82f093df0d8c13f913093bf0f4c6a0486f90de199a4e8c43d008d270613f89b38b3626a60f3820e931f0ecc1fa49578b6e245a4a7c60308a923ee07d816891a741a41c648af85d218bc178488584a60a4a439c6970d3a07c4155822690d718842c5472b8d5a15ac45786c685971884871424d8b4a0b2a03fc24d00fd139626584da87df07646d742efa2f61542162c51b02e90a06124876f245d09c618d901e80ff01fc09582c5136e0194140840f00ce09c470e8415131e26ca138c07f058a0554138806500fe04ac16289b70502103c5008411131e39b2138c07f04e2005c207802524550b1603282c5081e0bbc73682810822139473342ef80ca019c1628e1d1c2e0bbc395872d22421fc41f78e3910d6066443985490ab23894737487380ca019c70e8199050201a4726840f01a60304035805b098623ec469867b110a397423f80ed01790fbe140806500d2393420780d3018201ac2b284c311f61984469888508fe2702177c40f01a603041778065058a0a0403f80671c3a042c2078e390332050c2748da900ca019c1628e1d0502223c27485591cdd0b16162807110f10b161408415081e01ac03482c507de390c82c91e11c5240ea1f7c07f058a0a04209840f01a60344060806907de414c8f091ab206a420c8ef867b051639e426143ef80fe00e41628075081e009400b83ef2456255a1f7c0d301824202162ce1705890c7e0d084e902850b16385872505021054209807f00ce42847c9810b058a159418f900509d220fa162c281082601a4829841521421c4c3c0870b0f4e45fc20780d301a2030403580650046130c47d86610cf62214841847f0b4a0a8411982d5231e18fc132920520d90a0620780d3018201ac6cd8281049a0b144fb82ef21510b1603f806700d609347ca8d9b02aa01a482a8281081e263c85480eb058a1c2c43942c5849a366c033806b1f2a103c140898f215203ac1f7855b215606842398561129e42141cf82c50dc9253e035806920aa016c119829f1bb10fbe1268d9b00fe019c0358f9502aa042c2078281131e42a41f790ab034201a482a89a902820c6c012801707c6253c27a49a99b360934035840f00fe0a040338f9502aa263c85480eb00d24154890871110e74784714903687df0934035840f0502263c854852b0df6127c4f183ef00d642140db839f12c649c41cb43ef9b3601ac126840f0502263c854849f00d20fbc82a4539873a23341c643c785920dac1cc42ef8aca12f2162c0d10182009400b89df05de18c41f042819b3601fc0358281200e14e480082c5078d1da6060801701490f1e0358ec700ce3db4085812b1bf600e47138021019e05cc1a580d1018201ac1cd920b1ff64774034806b1fee077415180df0112103c02d8025002e09243b5870f0dee47847f783c72456404229cc07f00d60a040348ff70256366c6fd80cf004246ac14f870b23720b147638e27241605cc7fd834b21650a0629c8d9b00fe056407380cf018201ac0348021002e06240be887320c63bbc7f080a502e609941a58769233e0a0481f907b23c2076415190c08ed300840678173069601ac034906321261da48d5870b2372482c84c907a90e701fc6cd8417031201ac20782c509ca) (ReplayFast.packedGroup 6 0x150c60990bf09a213b427785070a0a208c23b83ad02720d3432288250f32468c39083fb01ba36ea1a6c7d909da24bc49591550b422fcc37e90db069a4caa998cc2d0c3a125c6178c0d0d5e1b1c42887030cd20af40e3933307464cc45f15333a66a24bc4959333096a4c8c1a453338d7e309c24b8c2f181a1abc52186c710a21edc5f983f326654cd624b8a430a82122425686ef1fee22045f98c0d0d5630bc61383f30d8e21443db9333883601cc5725331a42a2b92997c2cd21e14c9e08283a287bf015c1ef51bf86020c4a1c8c78d23d1071e497892b264e156c37781a70576071c08191be838f4cbc61793270ab61bbc0e38be3072230b42798c01181a2fcc99893330926196c61383f3094242a2999c6a9185a0aec497892b1c9e197c2e5836d15ca3084166861b1bba43c2998d32f0da230ba997c1c717c60db40db88dca65b0d94995c38517a90e462ad8c01264e15840db892f12563bd49948be3148604bc1b6831d181a2d9c7fe87d70f4a0e441618ae4a65307249915327838e2f8c2b086bf184e1ae46179327185a0c745b381b722b221543d291cf15c94c9e35c8c2f038e2f8c35f8c270d5615840db86c710aa1e941e38b670dca18443188c210e560f4c60053258dae40461b488228a1b194428645f58bea3ff20e3ca43039206dc497892b06e64c8c5ea8541038e1a646068369180204bc3a08ffd18261f5c293851f0e8e40420e3c37317aa24ac49781c92646150452181c7036e1bbc2478561008214846098c010e83132c09784dd0e823952991c37d06f6036a990c53d0acd4c7e0e0854ea63b185c30e8d9685b70a6414b82db04c54c6e0268082a62f182471285c6a05f4c5c1764e1b82b2054c70d4fc18e6a1c322bdc57b1f8126ee14b829905ba098a2bfc2fb0afd09de12182768e531ca471c89bb1c1540ae32386089d9f3b3c817826b20553f063168fc0a61b025c98653198552097a989c0d926254c5e15482af0c114c56154825aa627031c174531185fa0c4a987cd5108923592986c3b5006515e622c8579076a16727e0c01d00623f02985cb23043234ca984c5ed04954c1e1e084529fcb3f9419f530586d64452981c95316394bbe15b822692b713a44ad505fa59e417c6974e49902e17ca4a9d2ef1c92254c8125301867e4bfe09186a28c9b1834326825aa5e70bfc18080329e5b1a9479652efa5e64bba97ec4870979413682684e91ef922e603f88b8a5f70ae41134e1180c2384297cc68509b54bde0e1849f0aa14bd618c831705f60d22979c235045e3932978c365103d4bbe82589531cb94bb62648c628237046c08e86a2a5d71b4485052e9894218744ed52e78c3a4a42972c2af05e14b8e26a8454a5c3132c8eb52df97c629ac09d8cba91c701fc47152dd8766102296dc56d0be14b662648b2ea5af0d2418852d58996132465a45a98c6e16a28ebd1d710894a7694e827ca5a745cc8e652d18da23e4a5ccc4cb1731481e35b9206a59f132c2688d268fcf1f9c86e52cd827636ca965c2df074542ee36990baa59300c410750358ada185481a52c79cea16328c7c52b231d4b1609d8f6aa58718548e552c188861412819d03310014afe311861517854af61648700a5771f848ab4e75900e39d295cc6c7206e212a95bc4a30cd10a0614e8280a4f703c433182a122cd4726401878d24f6472426e52b58692446a959c7d509c94ac64058765218949d693a8800a55f01cc11d52ad817a1fbc29a486f8c2a0b34437927aa557202c3d28392a55320148e647b98f7220228e4c12b23910bbe25182eea54f07dc1884bb5976a184c30c8615176d4a960958ffca54715b42f952a18da607ac36e529d8ef2202a949c5730d6a18dc946c2190b554a162468546a4fb15ac5dd4fef8c2e3fba5fecbfd150a04ec68f4d8b89a214b46c591d09eb71a9c7ad527387a61394938cf0f0b2549ae1e99066a4af1a948a7525185864312927c635245714ac7fb521f894247c290dc6af181948561668daea40b1b4488d502386d6070c81186e0a4070b1c33351f1858e36ba8f3c2c91065477e1a1879aa3af1f8428348378ffa20da8e9c52b0be218d47fb51bd879a40628dac2c90ccd20b6406882ca357123422a5199879a44d28c7c6350ddd45168a290dc8ed7076c37b876b049142f60f390bca2f714ac37751778a56228a8abc4cb0a0d3bb62248eeca293132c86e5147803a00c41ef507d8aea41f289dc6d50da634aa898c2c704ed396672c84dea22b0b0c1c950fb80fe2222873c45721c312342478ff6a18315cc31b85f2860f14b46b34305860a0c1c01950bf8daa1b4c60947c590aa1f1285ec2a904b942ee42287e121b942e61da84549783185c5e050b38946127c67f50aba15618643098bc4a0731b5481c50af90461e741cc50ad8c6a199a855cd970c3e2f0a5e0c61d0c4a2f026c5c7e50fbb1f7489d4bb59b16187c30d8bb49b17362c3118bc0a133134428250978b021a8a845c84d22b14206039815ea0f70d8c159825ca0ef41641198e6ca0e70b0c87850719a622e746fe8b22973313445cc4ff98c5e3fe2380c7010d8d41b631a82bd0cf941a630a90e10db9419e83186dca0cb0f4443e9063a53a2022830c4cb20bf13246a8504587a63bb2821c2250b8d3f667ec8456a07f188481ec3d3203140ee402879ea073132c80c503787a6)) (q (ReplayFast.packedGroup 6 0x3f4e046829d04ce45a2711c0ff1c450ac60f682b104493f3e07d81d29f43122c1dd840c9f2348447c7c2fb068201541894f71801a004c8804f6f886a46327b2c3b523552676314899c9ebb017c03083269e4f149c29e851e9e470ae41154f17857a19a24e7c0e9139e01e2783c12f09c13c0630d86a724961a0c3408f569cdf403c2704e6b891a114a325cf910c96181a732c4510a3939861a0879a9c570d0439342378ada201c40e82370b1937a6352836d229d368602c930c93e7452c28349e38c42363238dc05d0e3527860f8822893bb4c4489c49d9812a0ac406d425f88ee0eb41fc41f584be096c0fa860693ab047c72049d3834237a24e1c55925f926d607c8483014e007c22949af9f9e3d942748fd2934f05640ab8efc933b15dc30449838c9218224b1c78d0f6925460748078929315f4089494780ce269c4a38f2702ae3c1a4a3c15502b23dc248ed171044523c617889529193042c26984ee912f3e6c4d78e6e90eb1b5c36989508e57059c8e842cb8ad60b2a00acda100291a4603580690c774154274905a842f0bd437e405b9192016c10b89e300fe176c4c145aba4a61b1a2b7c4e906990eae17b8322857f18544018819201208de11b8c12842f01fc4c1805b0bae2754310821713b21cac1e9899c846f07dc11e8292842f016c03f85d113050786361894880b7085c4ea81e100b618d44f085b500fe260c2e989e3046e24744a483411cca258a11bc9e103c201fc4c185d313c6085c4ea861b00b618d435886c71096214440187030cce225c15f8237059f0af40fb822f13a50afe4f0805b0c6a186c35886c710a21c0c3328667109620640f0887508e20afc32a89dd08ba309a15fc2bf059e1ac436388490f06212c401861b2382162c0fc81fd045e1a442b789f3064d08de75d865513b9085e0f085cd1eb907860f089e300fe260c10b85d913a9085e4ec81e113c6278402d80d301a2271c48e86b51386197c31a80c10ad616ac407881510061c1c8e68dfd064607dc47882f505ee0c444a3834705e222120f0c9e113b2016c31a86ad0d8e214438181e112c60b347b741e180b6276435686c710a2204c31a8379138616ac4248783123a1a441938897123a04ec4da405b9cc2085c02d89d90d5a1b1c424878306f224744e1832305ee0dcc4a341138c56406a02dc9e100fe260c034806b0b9a275430d86a5042e21d4032805b1e120de42b4869f0afa24744ee86b106e61b4c36390e320d2251c774884b10a221240fb81fd05ee1c0c3c18311064620f4933839d073608bc10a82311c560eac0898e371b5e199c0f0819901de423a10bc06900d6085c79289d513c201fc4c185d313c63c8c78b891c842f27844b180c101a20bc443a89d9046e18ec4f185e50d5a1b1c4288703042d08de11b8e6193c618ee91586fa846f27644f080c101a20bc40348963059a414431b89dd13c2258c4ec86ad0d8e2144381876300fe260c06080d105e20b3443a8fa113aa15dc3148217046e10d4780421780fe0b34035806700ca016c10b8fdd1cc23e3c84a843b1cd610d431d909320024234075819902ae00f48b24fdd8b4a3dba7d0c6c50b12177a791c9e10182034417885890d8a3c8c4ee85df00d601a42be8f089e471ac418d861b0d8a01a403291cb03ee0d244a94f178d9a21541c183790f4a251c4b182cd06ca0e4a732c61b0d9a0b348ce4e51854239926ddc6272055309e30a92da9827185495146dd8c2a1b724fec4291ca1086e030821a93e7017c4fe4445811e111249bc6a713e524be02f91908f5f017c3d7483f8b4a48848d082208ac7105c01e8076869b055c49b8415224220fc00880030ac5071e3539244832330045218191185e071c1a681931826486c36543918e0a13720c9c527264106461a68a43038e1ae42798bf318023034264819317c63c8c1c8856706e6149c8f48bd506fa304c3e687d7025e059c0bb83cd0fc246c43a38f4503220d5422f82f51e2e3f7402b8fe28723064c5f18dbb09e62fcc6008c0d09920e443ed875f1486071c497892b0a56150c2a0915501b6309c572807315ca0d1c1d185cb057a0b84610823b03f62d9a791c19317c60dcc1b48bd483270d342798bf31802303426483910f6a290c0e381930ace150c0a78f2306d61b945b3831d0c6230b41ee84a1079a3e8480a815708393c8e600834d038e064c2b3853d182613cc5f983cd0dca184481c4193981a300426484f317e60d3452181c70a4e154c8f48c1321ce1f5c09781bd06da0f343a3818d032640742818f232026408602b913302614076810845f203936ee4948c0d0a7a304c268852b01b20314497892b26462f8c99684f317e630041c8879d0fb6455461385cf185a449c5724985837a1d02494c6b921e50d3624b8c0d069a12cc5f989290c9e309c600892d879a46643e987b721850d361a68c2d0c3a303424b86351b7613cc617892d184e26148ac492d8cba24b26ddc635185a1874606849717e630048cc928b0fa524b630e9335125e24ac25a84f321b630bc3579323070e2f8c5ea86d706ca4a42494c34d181a4cd4497892b097213b4617855f26462f8c86c831d10aa2d9c3d2836b222a2b921a6c34d09db15647fb434d985a18746069335092e290c4968929185e1a9435786c71096214442487e30e061f64332866905424cc4377852b0a7a) (q (ReplayFast.packedGroup 6 0x31c2478e9904da46b219cd18900c63a440788235007601e4385917f06723a3414f81d90f7a087474f831b092a123c74e8e99243248460d0819f26623a1219cd1891d2203c411a803b00f21c543e587130f021c2c3d493470b3e4d2474f8495091e3a7474c825f09d23a1419c9210a6933a4411a80f10542198c91e82d504ce3a3a9a3c46d01e247bc74c848f1d3e198c134c26909554d161cd8e92a6870544742534183ca07bc18b533f81d601e28c4c415082237b48848e94904b099c11782d48f4f3d0474680f10f4e1f1c41291a308fe105425582690b3e4572140c3331d2509a620a847f105647bc1fe82691d3214c41408e9c84970a9412591890c7d4cf615482e90d424cee13f8316a6730ac485dc32f1d2510961d683a91d2e3a5421290ba9c070234701528f86361bae747901f1d0d146602c8195033606640cb8e9d1d0a3a1c243855900ce024c08f854720821bac28c833703d24a3a99bc22f04663a2c6f693359e82441c74d4f418f7a215e8db8dec8f7b03c4153823308d7105470b43b1853e0184880871f22ce075c0ee87f104ca3a3c31f82f3227217a41ae907a874b18fc2f4845485af00040058856850311c416b882523460fec1d28013074e0a0474a42d78542198c238864285030a843318471212646ac28d85e91d0e45e40ce8e8b1d0a0a0474685a5045e18fc7a0821e85030ce49994269801a0a8433180f108e2018c39087990c820eb41d383b100260034078847100c6368c6d2861708d61ef43e08817108617dc13482d706ca0a02999c195029d4cc68208e86a65b1bb474f528f876e00ca2dac5b5251d3ad62e686311d694cae21189569d73036c2868ef5090e19f2639c6d318e53a9e188879b1d470154098477d9d721df2137cea304de099c7534ea39d4609ac7ba4c738daa1b5c63953219cb6399a7aad3171eaa118c74d531788ca117474c49df93be362296dc5411de94a8e02c83e490bf0c6c42f528da47a48ec14b5279a1ca1ebc8fec01107f146a60d68362a19f04940b950bb809a0202835c51121253eae30b90ba9ea71a948784f1986ca0bdc93c4f1389461542785c4cb025e137204dc62b01353b063538f529c93090c31b906a9227025c04a89128ee709dc1218e490ee53afe30f91a89caf46c48674447888e3c2a723cebf1f56060c78c4e2786d21b5c0e090ae9be7060c7604df19c4e3c4a6f7cdf11c8e37bc1338df29c8f09ac1378e468193032c064803f0719058e04a809302c5391642d91fd11dd37c66f88e4504e6395a945c6d30c2e208a84bc6bf212d4a0e3688f6aa4eb025404b8050a4cf094c4429253852e03dc053524b8da6184c9484259a2364c4402a82589f973f2c01f510f8a36443a922c321102b1c1c40a522b88362aa28b9d1730b1548863858074a43f15ac941521b81d6158a6d0c1e71b41485630a92a0a4230544016822ca3d318ac2be860884b3094c12c820ea3a31ad494651cb8afa19543044fb586ca433c1c9823d1f69470636b836521e139661e98e58a3430f4c36e50358ba613da73ac2b722c208940f78310955f07ec75d48f3856e23ca54ed3011fc922661e0851708b509de1b382768837106c5538a8307a62a7444c84bb07ba2ab453b84a125d613fa54eca9d0ba62aba54ec41b154e2a0c1e98a9d15221abc4b4835a9c1b1a8c2e38a2983e20adc19a82249133106c553889907a62a0a44cc8990afa2aac20d8aa70dba201c42885cf0d9a2aba44cc8990b9e2aba44cce0d0c4e2aac44c8a2908362a9c54886af206a2852706c41b154e193c44c8a290ba228547068aab0c8e260c35f8e750562446688b85c69ceb191c2e888990c9e1afc1c19117262d38360fd8e751d752266451841b154e18bc2e785d1155e22648c88e0d1555226602d88990c5e174453b841b154e0f3c2e788a3036a193c54e85fb0cfa4bf406280f923422aac323898304a6094452986d72382299c1b2829903ee44628e0c5d10c9e1afc1bc9117208546865578e0d94ee0f3c7064a9d88361884553450f85fe0c4220dc5c9155a1afc2e685cb14ee285455791a10d9a212c42887e30e06106c26386e50c3a128433286350dde14ac2878a9d0a0a110c2248e31155536be30e87b7894219a220dc5750d7e1a8c17a85cb155e28542e48aad0b9a1b34424878310a21c0c3db8a770c3a12846d792150cca299c31a8379147a0dec35888f306463c9411983e90835468653b86110c62487c514519b8caa3fda8c8c495091a38c2710c05d00be018c710516580ba03a414e80bca29f406c11a902aa287149c0ba50f3899615b41e9886b089249d27d9d1350992450a6ddc57d1b753ae68798fb31d71452e3388a04a22b046408e851e8c8f191c71850f383123ae2759c18902fa3aca70bc47f1c2d439e35a90c384320eaa790c48508151c2638490ce9e371aa4411437586ea386a789cf131d2d3c367868e8c9e273c840bf8f129e1b3c340bf8f1a9d733b140be8eb89f67060c7d9498d8bda263280dc03b203542fe01d8076a17348cc12d458f891a163a84ac5010a6d424e2468906a11f07b4846c5b9044d41469199138a057466c169501d8b661a8a80dc23500e9107e20f898ea02b00dc03b50138186035c25f500f890642e27f1c01b1fc5400617b83549c3706cc0a749a7934e386c7044fe3805e0f827eec1531d25) (ReplayFast.packedGroup 6 0x3a7c05d80af005e00b4131913905c20e3418186ed2446195474e8123081a3a142b78e9681673a341538e9f091e3a642498e97075a125474e802123f63a6c1518e8f053e3a4405d80b7016a02cc14d8109005a195c12e826304fe0d2c1b08e8b1d0e076428188ef0e6e1cec37b87f3007614dc6f6854b211947ee1538e9f002212248fd52238dd21804351518d9fee0d228b3c5ff08a9452e1989332a20f00c487cc42b081141260cd90f8908f11d423f847b1d363a5c74c8097108d1436157850d06f20bc280bce8d0b7248f24c7c0110295254623f85a507f5226611989508ca311c40a1871d02ae3a4c74283311c3505160a1806111f63a242cf84410da2246c2f28e950cc205142088e9d117643e200cc2bb00ca004407e839b00320bc432880da90bf08bc8838e8a8f5f1ebc0cd8e89268a004485847af882a050c23f8063054a023405e87ff0e42448438587b30f5e217c2d28e8d247637ec745831b007601e49ab8e8509d247f44e9485f811a0a9423f87af00c6050c38f91710e421ecc20a80110df2425c74293571d1a217c0a747af80c6050c38f91710e421ecc20a80110b3e20ac84b80131d0a053c18d822326a91c5e2f686448cd70a9498443458b3e101c74682ab1bf60bc4176928d0c62177c1a28e92880f16949964145a6963a6424680970022051474880fd23ea19c474685a51d3d05162cf8145236e3a2c1178e8d010a020c062936e828b23ec7449351028a423c15e86610b3e4d2c74c84710286018c03281f70e2e101c747866b1d3e169491e8e8c8cd70314246866b0c06226437392330532097238bc48d012e11c4031801101b61c5c74685a51bc63a7a38bc01113b20ae47478e9f011a099c93d4407811a099c8b341958f5e0fe20a2d1b71d15004680b8011131e3a6c8248e9701ae105c9114011931e3a6c00884730289004680b801101164ce2008c98f20923a5c0088e8d01ae4d0474f85b70ece3a540ca82a3053e3a3c748914b1ea906568248e9726823a7c2db898f1d36050c20380111d1a065438b82331d223a4c338842b23194d064c78e9b0286412474b80111d1a01840ca80d726820a9c3d6870f0ac6488e7788e94828703ac0778142a11b23ec74444078b3e412474b898f1d36035c846840713ce0ecc882d1ad1d314236824842b1d2d41269bc904909d20512824c98f1d36069c744847101de0d3480bd0491bd9366e23e92231d2d263e4c78e231bd9263e0088e8d00c206540d381b1035a06d49a08e891d0a3a1c8828e9d01ce022c6cd908d1d2e488c7499017131e3a4474a829f046600f48c55223890211e474f92231d3142360d68e870116069c74480e7036a3a740d88e85220a4d040088e8d032a035423e84e9063e38444ad91211d220a8c3888e8f23c242347454d9b881e10c42148e951d2e00f46cd831ea4470eec4ab508d84fe1e2a384c3650e1116069198262870303b407481439d1223ec6f6413d81d2406a008c01105020e02008d04924463a146f6801101ce055c09e8e9f211a0794745803b00ea1c2c3928195035a4db48828142827b37b40ab80e7032a4ddc2c0937b0002000c01d892f1d160a841528e91027a3a3a9bdd3410022039c2c0925f267306b47434011a09237b49a08010a093030c0b4401181aa0044038d0bb045500469bc85b91d3e16fc74b847f1bda01c40088145836a3a72038cded0186035411282b103ca3a2c11a8e91209237b4749823507363a42008ce9709d23a7c2cf81950636051439687b3212e0ffc038800d002224bc1529338a11b03548465341a6f64d04744537b82ae4de60d88e84a68306949a08e84a6ef11fc23a847b1d2e3a6c74c9375884e445a9a0c1572447069c744509789d20ff22e1c43b2445160618d838181aa4d0411241ef8636089209ed15f07024792014c1ed1d1e02340f28e8b1d0a170c15b84e91d3a06d40eb859f26da3a7c23f802903de3a6409e8e9b065204147448e91046a218a0f7c0c703da07bc2c08031212e145c8c9889880533a2c74284e91d3a075c0148023003a036c243848d1d363a6409e9373a21637b209ec3ad00c600ec8f788670f5604f437a536d8b7200c4206936d1d2d170e0f68e8f03ca3a2c018802900460a9474f90bf1bc63a742748e970b861036249840ca17f0a9474f829d1d2216e485f5339a6723a3a9b8c2b11d1d4d5e155923b04564d5c745536f803a089a0a3c0090016051a9b6c4e926bb1bb474e52ff82424bfa85fc1051d364db407e8ded020a3a6c0808e8926ba3a3406290bf1d2e4dbc11350bf82023a2407e8ded02ae0664046805d020a3a6c06e8415069a13a485f8e9d0e161ffc152932ca6df00c4063840ca6db11bc2388e991f423a5a9aec08d054608c49ae8862a6d74cb474e526982ae4d0a8a7c29d04ce453c9348248a6d313a49a150f988e643e29b3ce93230e3a2a21fc5e904c5006600c8097017e3a64040843f26963a6a9b2c06501fa036a9b1c66105d54d8620a85591d3547ee14f82a31d2247ec747535f86524d76238846f08ea3a5c74c8e9f26b716dc7d0535988520fd29abc23126ab3a4c1998e8ca1230edc84853539d260ccc7425351832a06640cb8e851d0e4d3e08f814aa3b3047c8ec534d8cc64cb29a5c91b2359423e14d829d053e0a847478e8d211e3a7a9a3c4111d2a01342078082a663)))) (q (q (ReplayFast.packedGroup 6 0x4a42d28109005e00441cd838d0696190c322816f0cc217a42808a011bda0bc477980c71d36116c8f78e9889c70ccc74b847f00c23a140ce80b30116017c39087b30e3e45c421f8e8d0b4a042449790c704464cdc00981d91d220fec745840f00e643fc6f6412986663a5c23f843f1d1a169403081611d0a0674045805f016604246d18da506360c0c09484c708961c7c390892f2366431c8b887b309d64cdc111801303b2077c1fd875d255d112e1998e9700c23a140848021004e004406e814301b63a6c24384831d3a38fc74c443f805a0adc212d0bb0449103615682b31d223a3c1c082331c050ea6010802720510dd622e88df1d310cce01790f90666100c7c08e92866700bc2158404850301e4002821c8247074c74440bd84664dca030c0bd00c20aec74f4061817a01841568e9080c30184746802d0242048c7498333045216f480e4061817a031400d806104664cdc6f6884f1d2d097e1c085a507de4cd47454061805e018423a847f1d364d6474b406180c20e0412f80bd023e3a1c0458123024202cc017871f22e203641598e8f03ba093421f425f817a0364062811f1d0e048c090802f0042009c008819f032e3a747448de311f6393c15b8e9f1bda3a4474684251d2e1ef474d8375235d02f60918121005e097c21f840d1d3202f474f83a9004e0084008825f01b603741408e8d00c2047c743808b016600bc2d2847f09c63a240cb871f0fe211542f48644881b02f474f83a9004e0084008825f01b603741408e8d023e3a1c059847b08963a5c2d284e31d12065c20644e381ba23ec19491891c2e37b2225c25f024604840178424881b022c863831b24dd02f61d480270042004412f80db01ba0a047468061023e3a1c0458123024202cc084802f005a1ba437686a31d3a067c8b38e9908f2486428180bd0e3e1c843bd918522e21eec477834b081a098c7478e0322d6167c18d865f071a19841c782df05b23a42206c5e90afa10321d4c25f0246048401783a9087f3a5c212c42b10d10ea601380210022097c06d80dd05023a34030811f1d0e022c0598109005e0ea474f85a5266e11fc74893651c9e04146f68e891d36065c74980bd0e3e219c88991850fe23a641a5816f0a0219142f4845a8753009c12f80210022036c1d48e8f0242048c2da802f005a1ba491186a304ba197c2c382e50c5e165c14c43a9805e047c090812304be009c010801101b60a0474685b50dce03740308e87011602cc08486e90d461bb474e819f017a1c848c287ef0f760ea48b38e988753067c6d18da5075a140c477844b069e0d442f785eb09ce14ea12fc2811d1a018408f8e870116048405981090036009c6d18da5018e11b439d843f1d1e0ea42128e970e723a7c76f8495091e3a6c74e8e99033e140c05a83ad017a1eb4390918523461eec477873704be112c1a783510b46169c2714739a66e3a447498363222510961d482811d1a1cec21f8e8f03ba11b40638061023e3a1c04580b30212124424584931d3a3a6474f819f0a0617b439087390f760d2c43084251bda08cc74991131d210ea61408e8d0e7610fc747811f1d0e048c4f78e970922122c2498e9d0a4a3a6474f819f0a0617b41d48b3e93df27bc74d82811d1a1cec21f8e8f03ba11b4030811f1d0e022c05981091b4636948468e9f092a123c74e8e99033e140c05a83ad017a1eb43909101230a468c3dd85a30b4e23bc12f844b069e0d44271c4e30bd643a2846c1dd08da047c74380b3003609342d2875b1c061ecc0cf87371d3a0eb47e0c48d1d3127be39d843f1d1e11b406382811d1a047c74380b3004e121476f84871d2e3a7c74e85a5033e380a39dc01102863a6c39d8ded01d2039c7488e89073e46ba39dc1431c463a6a21fc43f22963a4a21fc46d018e0a047468061023e3a1c04581210166006c05e871f0f5a1c848c291710fe2468c3dd843f1d3e1cec24584831d2e3a6c2d287370026093499b8e9113de17a431f8661268a0bc24f7c02d2676097239bc46d018e0fec41587368e77047c743808b016611b41408e8d00c202f48c287210f7610fc74f87ad2346031c084801b005a3a641d48263069623bc74e8491090e3a5c74d85a5075a47bc1fd87379bda103c04043a99d323a7c236808b0166018439087bb0f5a468c38f87f10bd2194c1d485031d3a12442438e971d3616941d6863f09420fea1d4c46d005e006c22583ad07523a5c9138e94887f11b4084802d092612542478e971d3a3a6428188ef075a10fa206c44b075a1032373c6e71d3a11f4206c40d1d2d1b9e2068e970dce11dc74c46e78dce19248d546e78cbe17162ff85c18dce1a8a182c021004e004406e814301b6122474d428185020c122b7c5c10b8a1a8a21fc44b069610fa182c02d044902ce059829b005a089485d80b2816b10549a38dec816702bc14d8109005e006c0108027005a004474682a7053e0a8c74f8e911d1e02cc72793651d1237b405a834b060a0d84743856f04ba27bc2fd8e8b0dda197c74e85b50246135c742845b02ae3a648f08fc111dd15be74682a71d3e4d7474682a31d1e0a9c74f86031d3217a405a83611d0e0d2c059802123f63a6c05d81090a0623bc39d87bb08960eb48d682e19de23a5a05ace8d053e3a440088027053602cc9b28ded0042393c74480db23f63a6c1518e8f054e) (ReplayFast.packedGroup 6 0x2d61dc8e91084a3a5c7118e9b06723a3499b80b4884b10b421291171d3110967118e9b263646b21d2c47108221d3219cc44126963a6423883b9010a020c1408e91018a031c00e801f0f620a8433182270fe2167c1d240b59d2e198c1508471028602d47468f410b4a3a2c48f875b0eaa1e643bf863f05aa20942f482651d1e45b41ae8316816b110405a877f23460a0623880851236020c0628e95003a10441d382270b3e0fea05ace51071e3a4c197925480973a5c0638e8d00963a2c19c8e9f0f7a05a46f6404b853e018c0a1846d018e004c0088f411d3e123c24a8e991d3a023c1d680b5080e1c7c3ff87ad22e21c2c8d183f926d20c6c140804b1bd9101e0d081a31d090ce614f82bd091e3a6424a8e9d016a023c0a1846d01b200449988ded00760ce438d819b1d110fbe74f848f1d32125474e80b5075a023c031814308da004c00881ed1d1e0a741d487ad23460fe49b484e926a50ea6908830583424d4a126c42b086508b60ab935282df08cc14f838100ba167c16b87ff08ea16dc74f40798aee1672038c03b05420e0470b80791d1a1c2c03491b900220a848378e171d1e2764746402782de03fc6f6822d1d2219bc749824d00e23a34119829f1d120e040098011060a167c2db8e9708761b442f380270de6104c74a859b1d16076410f917f0e16406c0ab8332804f009c9ae43058cde3e9c7494071818a16e4038416f891200440b78304865b482c743416f845a3a4414f832d1d26093474483810cde1224009801108761b4426185e50ab2167c2db8e9d1d2e009c0cd816f09d20cce0a58e84865b1224008825f1d1a08cc42f8dec860b3a3412fc2b90b7222ca126c1030cde12242e1424987664caa116c66f09120414111c43b097d068e009898e82530aac21241278b7e02f68838226816718ac14c406183364862013c47d1d2e10a46cd4019865a3a4a009c02f06663a5c0948e87024a049c009846d08fe11f423b8e9f1d3a3a6428d85c508b5004e00c8e9d0026050c1c08e9b07523a42009c3331d2e0184742843f1d1a006474e81291d0e0084013801303323a2447d855b0dda37b474f80b31c963a6c3de8e9123ee0e7c48540b38ab603141bd81a2802710fc74683331d2e004c15682b305763a447478e9f011a07742d293371265004e009825f045a3a7a009c0611d0a10fc74680131d260c6c1998e9700323a740948e8700be02cc00887210e321e648d384070446084c05e8e910dda0e6c74f901f071a3a3c1a582490c8609949b140bd87de08cc05e4223887e3a340948e8700c23a1402f80b3005a380c8808e8f03b20d84179901f1d164794132838f22d23a42009c0191d3a004c99640bd90ae3a2a009c0bd087e3a3400c8e9d02523a1c1998e9700c23a1402f80b30042169411687ad218e468c3aa933704463a4400981d924260fec7458e9b082a44b46f6422d86663a5c21f8e8d0b4a18d400c8e9d02523a1c017808d011e063c7478e99091a146c22d86051e1102f621f8e8d00323a740948e8706663a5c01780d9017a02340478e8f1d320ad428d845b1d3e18142d28f09031d02f61168e91018a10fc74680611d0a017c059801b0f5a1d541268e9f056a3a3c05e916a849b0ccc74b80b30b4a4cdc110422d887e3a341998e9700c23a1402f80b3055e0aa474f8e8f0b4a02348b7877083df12348874019805a006474682b703de006474682b700c23a140d083331d2e13a40948e87024e04940598109005a274c39687b3049a46cc046808f001a3a3c74c83ff06c2167c757822d0c0a0cec351424d805a112c0a3c59f044d0066182824d1d220ccc74b80191d3e169415680611d0a068427480b30212112c0a391b2860b093474880190a560c6c749839b231900661268e9100220abc12f80191d120e7c858425f82523a1c017802d011a023c747825f1d3100661268e91055e0c140308e8503420ccc74b84e90166042487281571fba00646f6424d803609348958dec881b169499b816e849b0e040308e8503420ccc74b84e902523a1c059802f005a08cc0b785a51d3e0934046808f1d1e3a6415a825f891e180c131817108b509360308e850166068474983331d2e13a408490e52366055c18d8e89073a49520b7cf3d1ee20ffa094c16f02523a7c0308e8501160ccc74b80b30042009c00882af060a093406d9365020204146f68e891d36055c238895b26b909360948e9f00c23a140ce808b06663a5c02f80b308da123c24a84890e423a6474e8e9b0f66097a0b7c1291d3e0184742819d01160ccc74b805f01663a441c0816f0e421ecc126848f092a122474c8e9d1d36097e1d684e9016a0fe2126ce9107020184742819d0166022c02f816f0e421fcc0948e9f0dda3a741998e9700c23a14274819d005e14ec280850308a63a620b7c1291d3e0ccc74b847d26b904a621f8e8d00c23a140ce808b06663a5c05985a508fe04a40b78e9104be10346f6416f855a04a61998e97087e3a342d280611d0a04240108027002204a40b780dd02860e0406d8e9b1d22121c2418e931d3a3a641cd923f1c8905be1998e9708fe10fc74685a500c23a140ce808b00be02cc38f872122e21ecc271816f1d224cdc12f824d1bda004c00283ff0276462a0b7c0611d0a10fc7468e9306663a5c23f819d0166022c02f87210f661c7c3f887190e6a)) (q (ReplayFast.packedGroup 6 0x5160158e8d00963a6c093805f1bda0064119829f04421d6c3cc81430702009c74f86f308263a542078013002237dc74585191d12052c74281a11d3a448c881414380260044038c14b00e1049e2d2812280e3012c74d80710247009c74f407180e2167c02f8ded003200ac7468e8500963a6c14f82330702004470b847f081a01fc70184e91d1e3a74243917480e33a1400c802b1d1a0a7c02f8ded04660e0402e80711d3e169423f840d031e440486387ff000a04ec91040718096009c74d404b87d200640158e8d053e017c6f68233070200443de804b082a11c474f80711d1e025415a80db00ce3a14091886d00ba1ffc3d6871b1e5e1c2c3aa800500f604ec10e407180563a3402f8ded003208cc3de8e9f07d2012c15d807102463a1484380931d0e067c9ae412383424d72038c02b1d1a0774046847100be37b420a8019053e08cc1c0805d002600443ff87ad1e5e1c2c3aa807b043a04ec199402b856e00aa01ac4291d2d00ae034801900be37b400880351d36465c74c802b1d2e01c411a9366805700d474d80690022121406d802b0b7e10a47ed4071806a3a6c034801900be37b4008844302463a7424389d901b63a3c0138e9f0bda049c0a1840f00e23a2c914891311a1050e243805f1bda130c9b088bc824f009c33a860b11a1048e01a8e9b0032004c0088127081e009c74f812305420eb423b808f0702017c6f6805d002600443d691a30286216c0ca83fe82870a841c0805f1bda017479c877b0e16004c008859f24523a2c80d81431d1208b49344143854215948d7838f05b2198425d412788ee023c01a8e9b00320e0402f8ded004e3a7c15083a90df21c6c2cf803b24523a2a091c30503424d0a01ac01900be37b40938e9708e2048c2cf85b91d3e0a843318143006a08d474587a70c8500d61c0805f1bda0a0401a8007007a00ec4158e951d161ec42cd81e50f02083c13282d48287198c238805f1bda10541c0870b0e2a1ea43e582688247049c74b8019057a017c6f6801124523a2c01d823505021c4c3c09349044e0fbc45940bd853a051200cce91003202f474682ab024d02f60918e9b1d2200640358011055202f423a846f1d3e3a64157809701b502f67498e91017a3a7c1cd8266817b3a44154801900d6004405e8e99012e0ab406d40bd9d2202f41118e8f0546048c74d814300be37b402e824b011a1c843cc871684970aa41118e8f03ba3a4c748801900d602f400880b9055a0e6c06d826705e20ba404b8e9f0cc2099474c85ed04950aa61118e8f03ba0a8c02f8ded1d26048c74d81431d22006405e805d01b211b4248848b09263a7474c8e9f0552452c0d08e84855317b404687210e3e1e643b7863f0cd6198413282ec8447017c6f682231d2608c47458e9107360aa2111c1231d36050c748801900d602f40088e93067247e4111846d0922122c2498e8b1d3a3a6474f81d9011e247c1539171068a440219cce9302463a6c0a18e91003201ac05e805f1bda01740088e8f011a0a8c7009171055a0ce406d846d09221c7c74e8345a29623b474243399d1e025c4678e990b6216dc3078e9f0bda2342111c1231d363a4400c806b002247e44e0848b2209048e74889fd00330064091867b0445097e21884be8247006474b805f1bda004474d81231d32097c747809523ea3a349a283390ce23a7c8d682a7087e27041188e8a84bf4d1411e81231d323a5c02f8ded1d36105400c8011068a3a3443982ab1166097c8fa860f05e217444c68e9e868b02f402f8ded23de1eac8d381dd04ce3a7c33582ad23b9048e0919345055a0bc219cc0111b5a47e2091c0190022025c8fa8e8d1d2e3a4c1cd86711d3e3a6c33b86e500be37b4153843f04623a2c1548e8f0f5e3a7405e801120d63a542a9865102450aa6154898880333a5c05e805f1bda03641a286e3084a4d14133855705e23a7c74d866106723a34439928d085a16f42e885c908963a642468e9d0f5e3a3c99e80190d45112e22e83dd1d290ce6132846d00be37b4153843f04623a2c13f8e8f0f5e077419c443f80be37b40a1846a885b0ac48af8296884b4d14989434581b21b949a288ae8673092c74e85ed1f810a0620a933e817b02f4746934504ce3a7c2d28e97050227f474d4281a68a099c74f80bd1d1a169474b859f0856279c98b92dd1d29099e33892e4819b1d3c38940bd8b3e0aac91d923d017a3a6c33d82ed052e18c421d85e0817b167c91e8e8f0022033474f82ab116602f474b805f1bda1ebc74e83450cee099c946931284cf48ec7158dfa819b0aac45980cd1bf601a428640bd855602f20f8c1f1044d06569a99368828b099c16a40b585421eb202fc0b51d3e017c74b842d12ae007c041405f816a3a7c1dc8e91211e388c74d814311f63a240d18e850332017c2388441032a3f7498d91b71d2a3a2c20883390f5a468c14083a51d1a08bc0a24339811a22ec747822f202d06567118e9b26963a640d18e85002606542748e9d0672022c7208e86867323ec74481a31d0a388c74d814307723a44847844108e2066402f87ad23460ce45068281236e3a341178e8a8673388c9a38e9a832b23ec74481a31d0a388c74d814307723a44847844108e206640ca833924f106561dc8e91211e068c7428e231d3611c447d8e890332050c220800d032a0ce6208931b1d29) (q (ReplayFast.packedGroup 6 0x3a4c744832f230e14e2001c1a31d0a000c0b7800301621c4c3c0870b0f52068c74281a11d3a067474380051d1a001c0048e9100320ca400583350676003c74b80271d1600d474781ed06c20bcc0598eae806b006406e934d0179009e00c8329018a030405f801303ca009c74a81470749003e0d18e8503423a740ce8e87049a126c2b7400b8032000c058870b2372068c742819d1d0e0014746800700123a4406e80c500be37b4009801124163a3c9b381db229d000e0028e8d000e068c742801901ba017c6f6805d2316000c01d892f1d160c6c025400780260044046808f01163a3c74c8e8703da0d841798eaf02f618ac28a86e4800b068c742801901ba031402f8ded0026004400380051d16076401a870b237245fc10e831b1d26002c0388e91229e3a3c007839d1d12218c045832c801f017c6f68011000a3a2c0ec801901ba031400380350e1645fc10e831b001646e40388e91229e3a3c10f81a31d0a003c80f821b033a3a1a005c1a31d0a001474581d9000e00d4385917f043a3a4c00c80dd00be37b402e8157032a3a243ff839d001500d60028e8b00be37b401d800703463a1400c80dd018e01d40ab8e89065200d414082e11d29001600381a31d0a0064060805f1bda004c04981571d120ca40a0870b006a3a54002875b0eaa45c43d98139011a023c7478da11d3104e602f8ded0032068c74281571d120ca401a8e9501ba01743d688ed02723a747098e97082a3a0c1404005800e00640d18e8500be37b404981571d120ca40a0870b006a3a5402c80051d260e7410e831b24a9001602f8ded006a3a5400c80c1017e004c0eb800500660a041d98e968283017c6f681a31d0a024c74981571d120e74003801901ba0174009917f00161ffc0ca819d22d63a1c9058e8e80170234045800b1d1e3a1c138821c8127001c0d18e850032037402f8ded00ba368c6d280711d2205041c780930e161c4c0a187811d120b4c16c81990c3e1ffc1b7808b1d6d024e003801901ba017c6f68075016200040494143873a3a4a0a0c0711d22001c0d18e850032017c6f6800f012606840cc8e9d1d120ca4058870b22fe050474b87bd2659050600c81a31d0a0664744832903423a740ce8e87000e031c06080bf002605041ba8e94828301641d9803303ae087c2cf8766816300640d18e8503323a2419481a11d3a037402f8ded0ac601ec74a91891c263a5a049c0711d22001c0d18e8500320374063805f1bda01743ff87ad231638443858755000a01ec10f840f07e6167c2058e96801f068c742801901ba017c6f6808d011602c47478e8704e2003a038c00703463a1400c80dd00be37b40808e890332003c749831b07360024046808b0dd500260d18e85003204047448199020a3a6c06e80c700be37b402e87ff23161c2c01e807b1d2a1054170400783463a1400c80dd018e017c6f6805d046608c47488e8b1d260414080839b1d363a240ab819900121ffc3d6870b2346158c0388e95000e000c497821910560b82004c1a31d0a00640808e890332017c6f68157011a022c947800880e3006406e805f1bda158c03b8e95082a166c02c92311d2d012e0f28019018a0892015c55b03dd009e0f29090801300640828e9b03463a1406e805f1bda02340048e8f028227048908e950e22158a00cc04b1d2e01c400c8491080e3a7200cc071004e3a6c0258e9700d600ac746801900be37b400881a31d0a06740d081991d0e3a7474491750126378c7478e9f0cc6050c0ca88650ab649fa0a1c04b1d2e017c6f6801900563a34119807103463a14008806b22ea3a3c0a1870b22fe45ac09f8a108287009c74d804b1d2e017c6f6801900563a341198381006a01ec74a840f07661012038c0271d3601c40258e9700d600640158e8d053e017c6f68233070200440a28e8f02863a5401e84170e36023c74c848b22e9050e038804b1d2e00640158e8d053e017c6f68233070201741d981430f5a023c74c82210b3e0b5c20791168443012c74b808f1d32122c3b3414380963a5c0a184050286009c74d807100963a5c02f8ded003200ac74682330702124c2458e9f1d32198c04784090b3e0ec20a2c0271d3601c40258e97003200ac746829f00be37b4119838100ba0234701922f0f5a167c3f8870f006a3a541d9814313ce245c74c8e9f0bda198c320414380be37b400c802b1d1a08cc0138e9b0e1e00d474a804b08423a5a01ac03d082e4cfa013c027006a012c74b8145028505be0cc8e888287050c74c8e9f00963a5c242801100d600d48ba8e8f0bda00ac746807100320a7c02f8ded046638043ad87990c7e198425f41458b3e3c8201ac04b0069050e21d804b222e3a5a093d3751d2d01c60258e9700d600449bb8e9f00e23a7423984791d363a6415d919680e34ddc74f804b1d2e384c74a80711d36109c05cc5b723d901c602f8ded007a02e40258e97003200ac746823308de105c99f8e990e1605bc7d0404b8026004402580b900e1012e0098011028a0c6c9a1814300be37b400c802b1d1a08cc14f804b1d36049c1c086f3002206840cc8e9d1d123a4c9b08db8832b0c6c0098011026e4d0a0a2c14300963a6c02f8ded00320e040158e8d053e08cc09380271d3e1bcc2098e9504421d6c3cc8145027220fc74c8483201e097c2f48dea8273004c00881390665) (ReplayFast.packedGroup 6 0x257a45dc6a71ded22ce30882b51fdd036615a8453091e036412d8608856b181c30682b52171127e24f84a3189d22be368902c90e7445c329482d905a199a1f3c6dd07ce309a436c1b51101111e2238e47031205f4758486b8a4e136213bc77904ed21a61668b0c8a2f145c246930690cb1124822486385860b345e248618d4e1aa469e485f874e216e031847f2349215e2688ca88aab0da42aa484f8d4615fe26b84d5006509a61e0857e847f08fc1348ead08ca3e92423cb5d15aa0b24585483f88ea198c25545158c3a4ada00cc01904a618ac3df91a90dca145435c90d70d45209606b8452902b12e433e45858c56161412886088edb094c3b647f3811649923f8c42b0bc11f160d684988f7b1ab483447bb8d321a5c28f86e30c111ee60c28f1a8f5f0dbc5b847a789ae04c203ac03901ce056403a4793811a0a743d641a386d6188c16181fb03451dfe1e98f9702851dce310862517711dc695f8bb90c323632199c4d102ce0cca20cd13512c610623aec61d108919e62b586788eb714ac876475584be171a196c32d07291d3e353861b26491d3637f90e68e97400439ed26d21cd1cee35392148aab132c36b85548e7314ac98f47378caa38c239ac6171a851c7e2b991d08e37069c6e4471787a63222386c167099627cc80046f98dae495a148c2f105211bce867913d02e51b9e3738ab50c2a2afa375c1ad1b911b9e30d8613156514e629c8cc7037a2aaa0e8c1d11b0919d646a851c8b031a6c35085808cd704840a646518caa464a138c2710a45193630f91b4872315f41c8464b8c4240da214c1030851191e23e909684ef186413b4643811a4592320c6270c9515be213856e8c7f037c80a46058c4e260a2fac6270c8d17ce07c8e7e8bdf1ab497345ed8d524a7a181c303260117ae313864c8b8b18bc4dd45c38d4a1f122dec61520cd16c635d8eda8b4f188493945a38c3e47c22b7c48504dd158e07a8e7e8127146c049454580a60ed41f0453b934242a215bc2b704550ffe2b583fe8a7306fc0e08a6a8a331ee4864450d8ad6140e0138f0f0285139e35382cd215d02f609d80bc89c7471c86c44c38a8a3bd21ffc3ff226909f63bb827c893737f481d91ce82f718740bd449385ee22b2245c6a90aa911be0b391d688d7467436340b58d5202d222dc12f0b55112e36f8f17074510fe2b591d0885b0dbc30f884088531224007442586da4cba206c36d1081101e45687830f990ffe787858a87df04bc16c43e98a7a3fda1d8c61f22610ea699183a58a8a44321cdc36f0142437c13e43918caa38c4307862b1c490e0635386a919c10dd627c84b309f50d8610592f484df15948f5426784ce09bc75241f1867e0adc0f8434d8c2a49aa1a2cff51efe055c726433b86861c9a19cc49703250cd60b38369037a395439e9000866711243f385f0865f059c800418b8fd21f8c42e87f70316153a196d151064501e6314807886531b5c17b883c860b20448e842f387a60f3c67342e1887612ea16cc4c907210b5e2b586b30d290abe2dc8f2285571afc2a0865b0ddd0aa61b7836916fd09c60b98179035e1472134c23f1f3d099e04c826f1ee609cc7c2425f877e1012126c01d005a04c2125c2b72005089e91c8227079a2c52116c0571cc5089e1e99238844b03d40544223a5f21b1a110cc47038630ca10fc48308a5012e121804a843b430c40a91d0843717cc3c9835283ff04640ba41ef937e0c5a0f6ce5d2112105c84141e583ca07b471b82311fe507b611a822f1c6907967f58e3304663fa20edc02d0036083a0d1d29d0b1906563158253052d05ee251866482df450c3724147837a207a0a2c6b70be9050e1e9886a828315f400f801d0b8e089415880d9232504e67c78e2a825306f493041278d5e1ac46038379196a0e0c6318365151e048e0de88dc817b1b340ad873110a502ee30e91bc816b04bc2aa40b3812e12348f940b19f323d1c0aa8e6c812706bc9424071a5f6182202fc57d0aee1772025c613218100d6318859c805318ac303402789920f4c26d40198c56094c30640138daa1aa497040118c3e18dc2b98772801f0aec900400b81da02d2004cf6702fe3aa2003c0ef1fbd0016029930c8007001c18d80091d1a068c7428003003200148af8e8b217e4dc2002c05f000a000c0058018800f017c00280030032001c005ce91020e0a84091400780123a3400181a31d0a00640038e8f217e3a2c0f28128800f0024746800703463a1402f8ded000a3a240ab801901ba004c0f6920b1d0e497c01d8e8b230e09fc4ee40099d26002c0d18e8500be37b40028e8902ae006406e80091d164784386874b00060a7c748839b05d609940ff400b80060a9c74f829f0ce23a42004c003053e3a441cd82a31d1e0a9c74f8019018a09fc0f382eb0c920972003c00300be37b40038e8d053e0a9c15182311d223a7c7478e8b1d260e6c338827f05d5001e00180bb000d001600180190202423c74840038032000c9af800300be002400c810700163a640028126801711ec23c936a8013000c0028e97003203140088105108e3a6c74f846f26b63a62002c47f08fa4daa001c0051d1a000c003d0bb03463a1400c80dd018a017c6f682250456458474582351d22041408085bf1d363a2474b80290699000e0028e8d03463a1400c80c500be37b4008800302ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c42938289873a159a05ed0d510961e3402d813b087610d414485670dca06dc1d080bd01a603040338025002e008c053823f08aa17f4314862b0a6a083c13388e68513034c0608067004a005c2938453014e08fa0e9c06b139204ec4d6806900ce008400b828903a604c4145c12f1df50a264d6806700ca008400b8131025e37fa0e9c9ad00ce08cc118828903a60c3c0978efc8513016c06880c100ce0e841768289092e39e41458932851326b406780c100ce008400b85670262450c09780a7139501ae06880c100d2019c0328691099a01ac14489c8899b008400b855b11c101ae86a840f01a20304034806700ca01ac144c13b1efe38741198231087610d47c58f771f320a247c9406b90a61cc4425878d0a92019c4ca806b025e22e426688a8917304dc7cd819b02b513362a48021002e13340988f489153016c4c3839f128501ae035806900ce01947bf90551c9a416c09b8155099b11f42664691863601a403388ab111e435442588a91172264c34848b98f1a223c44584c90b9a14d426e48a9915622a486a884b11721a9402d88d106e6229443a88830c26404245cc88f11564354295855910961f8c18d80691326416421a90530a7a117484c8892916b15ac26485ec90530de402d4535804e0b3e45a889a83cb01ac0338df109d208fa0f0c5290dc9016e0f088b9059e1b440f2805b1e9a174450182cd0b9a27b430d86a706920e0c8e0895883cb0b3c368834900fe078436688550f4a20a446e839706ca07941c1893883cb078445c82cd059e1b4402d83490ba20e0c4aa405b80b607840de82cf0da2079429a89ed0d4e0d240f0838312b21b5c1b2862124c114d60f088dd06da07820f2c535059e22e4368805b00fe07842eb89910d9a21543d281e51ff6238a0f2c1e1059e1b4403f85d713221b3442a87a50c5a22e403480650416266c41481e5057a0db41cc482980b606f40f04535859e1b441a480d101820bc47b785df0a6a20a448088f69053078429a82cf0da227e436688550f4a4c1445c453591720b3c36885e50bbe3dbc06880c105e2016c0f0806700ca14d41668957123e07dc18785990b2e269c1cb879d0f3e1e843ba884d0e06456448288290c9a08f431a860911f9247e06880c105e20b3c7b786d10bbe179429a895701a601e432f88fd81a2008c12e81e111720b3416786d106920e0c47e890513fe39244ac48fd83c222e416686cd123e215447e87a52609255e16786d106922406105863100f2255a29ac0d101820bc416786d1069214d41878079120218c44abc29307063ba2480c1e1059e1b4450186cd10aa1e9445c9305120114d60f082cf0da2280c36688550f4a034445c80c105e2016c03380650a6a0d844d391cf120114d645c81e105860b342ec85d706c224020e9c06900ce3dd41188f7c80b714d444d81e1019e03040128017111e255c02d81d311160f9426483d306da07043108dc32031255e87d84f3059e0d2429a889b115607841c188830dae0d9444786af10691bee31092568a6b0b3c45c81e101a2033c060806b00d2019c44785350df622ac2e58343071a264c4ab887b05d20b0c826495785fa008400b813111f11bee44781e1059e43ec45c86c521b20d2442a83830f4a220c1b28393059a175c45445358a6a1bec27c4535a1f613cc44788ab11161abc363884b0f1a4a9487d84f31156078444786af0d8e21543d288b906c24c1443d44cd9f6214d43f691a31eb20fe426684de926710ec7bd48b98042005c09880cf0182072c45c893300b613cc43c88c311ae0fbc45f4933859e07840338549038213e41a1897b10f222fc0978ef8925f184c874491f8d5a184c31b846a922f1b54420491383ee2332486c62125711c16382913490e3188490f42cf90e20b3c44548f186ca400241ac62125210b3e43882cf106a22aa477c7d30ad63eba41ac87103c2033c034806700ca008400b888f21b223bc42588550f1e1e343d2813126220db4441817307263ff40be8e2f20023f0c41a8f6691df436442a87a505b20e5409583652622220a348c6911efd238609889b6919f230c7fe88be859f271c16748b7859a04ec7c542cf859e43ec438c0cf01820ebc0e589b6859f033c01080170d72221c2958dc9059704c498841e192ba07844b3887112de1ab416585df12da22dc06880c105e20b3c035806900ca254c10588e10c3e0b1c842904b0b4a11aa438c0c1116e07844b382cf019e01a40338065138e243410c84f310e2074c1a241e1919e0b2c4b682cf0ba617344b789650c36078448686b121c615b4468896a919f0b2c16780d1018201a403281f711e222da165c2cb12ce17444ae42cb85960b3c06880cf22361c9c1c642cb92ba175c4b288cf03ee1ab416548cf91de2572167c95d059e25b446788ef8bb625ba467c96121b2212c3c682cf12da25742eb896512c2009c4af48bd8c2a4722167c2cf12de258435788bc859f0b3c4ae888789e61bea167c95d059e25bc45b88870bb22592443c8cf12ce15ac29582cf12de25847fb863506862434443813b23a2086492248cf92ba0b3c2e9896e859f14ac467896711a225ac16786351101234603580690afa195478442cf919e259c4ae85cd12ca22dc2b689610c3601a403380650d5e438c2358235045e0b3c2748e18919f258435688bd8d8e212c3c6888711b2) (ReplayFast.packedGroup 6 0x33ac53a838317d649bc96640d9802e18d40db86d50da633f40348e3d01b22e4c3b681a71e29036606c83c683a71b541678d010daa074c53a41e597d62c4436c8689059a20b48e841d38daa034464c81bd03c904fe00b86d5060a33fc1678d0113023fdc2a180db01ba1b54034838317d633ac0688c9903a61b540688c9912fe25f4369868d0d021b6436d83930f3e1e843c38703064a0c8c3338669027e0a9c23a872116221e6410c8644860b005c36a82cf1a02034464c86d319fa2604034868d0d021b6c32486270b9e2c441c1838719f62fac06d8219102a0c8c15e86fe859f005c36a80d119321b4c67e898100d21a0436d82cf19fe1924313838701b6205416fc2bd0e010b3e36a80d119321b4c67e80690d021b6c36388550f4a088431a86ef0726099e1648b930c56094c089860b046b160c73542218d021b540688c990db211ac0e9c2cd162103461b98069802e08d436b86d3189a074c61986d5188a01a4623853d00fe08840db819301a20df41bd85270dde1a6428e919709721792068c6810dae1b546228069188e08840db823518a21b1c42887030326125c3698c4d0db2034211ac0170dae074c61986d5188a01a46238221036e064c3698c4d12761ae436893270751034631a864901a101a636b893b0daa31143698c4d03a630cc11a826718a201a435f8c4b06f22f2434686810d8e21243c1914d15d501a600b86270c921a041d286ef06fa14ac16f80690cf9099e36b81d3186608d41bc8bc90b9e2bac625837b043208ac3688dd6846b1b5c0e98c3306f22f2411a852b1886313c34582671c1d08d62a484f50dae074c61983791792313c3698c4d0d123fdc8cd8635189605ec418830515d5088636b81d3186608d41108c470976127c167839d1bcd0d0641b817a859f1b5c25d849f1b99088600b86d703a630cc1bc8bc912761b5462286d3189a088462886b9074a4c8c0e48a4b188649bc09d8db084cf1fe43ee8a4a846b005c36a86d7188a074c61986d3189a088462886b9074a24ec1bc86490c4e173c5e48aeb1fee312c1bd9323043208ac1738dbf1c9619f2110c0170dae074c61986d3189a1b54622893b046a0de4324862704421a5c35f86050c0e312c866844f222e4c8c173867d102a47ac6e28dcf0b4a36fa11ac267046a43dc110c6810dae1b1c428881303a630cc3698c4d04420de45e486890dde18d432a8c4b23a22baa133c6c50dae1b54622852709fd08d636b86d3129a3132110c6d50dae3114340852b0a7a131462341d38dae074c0de8a4a83a71b6c36b81d318a21b6492d85c283a71b5c52581d3071e08840e781e58da237020e9c6d70da6313436a8c450a4e074c9448b6e83a71b5c36a8c4507d21b4c6268649189e18d436d82c9072603663d087030c99034e3fb931e81a31994627407f8caa2202033c53d14ed016e36a90ea80474bfc0a540218afa18ac3078e251ea1005e02d8023068e01fc010801712f1008601189c7002e016c01185d3137a245435a88870a563fdc1b986350bb2230c4a089b90ad6087200bc0670042005c0688e1511c2008c2e9888b113e1764286889a81a313cc01140678046008400b89c709ee01fc4448973121e132409d88e112e622240338021002e158409886e5262204bc30889391b56033e1b480b4818315cc2d44023875e008c45f802311ae21e402d812f1cc222c492e88ce817b1a0434585aa80d71324245402380463d34011806b00fe20a44878ec721aa212c3c688d912f101ae01190fa80d3125c89b40658a5a0da42374023804613e2012c2f7042a0c8a011c06b004a0c74259805b1ff20b8c06080170046029c92c8fb8804b01ac2eb80250042019403584b310d6154c2b080170262034c29384530ed2033c8a186e30046083c1f28317119a1a6c34f88b301b221d4223806910f623ac0f2894680d30dbc0fd925713d9019603586e5252e19dc00b8023041e03444f8825d0182029401280d3128a0084034812b062e233416786a104e2019443d812f11cd019603380651bde099c0fd81551d9e2294224889280d3005c011820f004204c40348065074202f4703822f1c1102f611882351e6501ae03580bd03a624d443f850706822482283c1d300d602f443f89350a0e1b94315892b0ada2444097877e8a0f149c48c8911099604bc72c43418c621b942e68527124a246448886ad0d95074e0e9805b06f20d040fb80bd00d6008400b8931126a082c4908131262224241b48f008683008400b8131063102f605e80d101820bb4035805b0dca149c28383411262236c43f89191222187c1b786d5099602d2283c05b0ac20e8a1d0c06900ca3ca470282331e5502f6308806b0179074e1a0805a817b016c1bc8373126a236c484836f0df101ae05e806b11564354425878d111e222c26480d3019e03040128021002e074c29583a1099a149c8a1855f09b6114c09880a7078a0792266c43b0acd0e861ce805a83a71f8c447888b0992016c0e983a11126149c21d82888743016c283837302ce220a0e9c7e30f1a154c29e86e51126184436a8fb10f72141a05ec0bd0a56074c35890d5109621243c687d90a7a0e844ca8f0b13610e8609d84ef09a213244cc41d38a56272472189ac817b01ac0e990d510961e3405e89c5132a0e8424b8e790b4623ac325863113710e864ca805b1e16)) (q (ReplayFast.packedGroup 6 0xe86010864907420e9635f857d0bea43d41748e0c87430d6c1e986210742327c1ff8c9687430c941cec36507a6188481c435b864a00841c0805f19c2343464e84cb06ca0d6c684861708923eac876852b1146341c3568573241e21da1adcd0d06ca132c324862706b6341c45185f50a56110c28288cb1f6d0d6e356835b0c92132c8ac884b0f1e1e343f184e508c2141429586ef0d2e1b043028dc717dd0d6e1b2805f0d910c960108c4918a2311462084cb07a60c94626834d18810c966228c4109ca1f54429915921aa312c5e486bf0afa17d40b5c2fb05d21a8a010c02106b605ac66e83d306490d5e26485bc82db1324675416b86b605ac1c0839d06ae0d3c673834f0892017c3ae8ec10fc218d40b68ff686af05ac010836906ad0e761ad80211b3205ac1ab805f19ca0f4c265836920310d6e010816b06ae0e046708d0906d233e4265839c86af31346248c41188a0d3e1e9844921e6493c1f342d186520d6a123c2f71e5905ae0108d990702017c1ab8cdd188233946708ce908920e8467186bf02d6211476087e10c6a1bbc0b6c52b2132336a0b5c05f0702366466e897519ca339c4b88ce119d205ac64a837917ce0bdc358816d048b134466d416d8ada1124391883b103a1fa479b834f21b905ae22483650eba4a8473e8ec123620f241ea8247048a18e4168816b1f561a4c1aa416b82d605b48be42d1894a0b444ed43a19e06339a1c8c44907a60e92192ccfd064a1b721abc38100420e441d08d9900be0da41ab43a5a1e6463c1f3435790862104403884d07a61b740a183571a2d0e866cc805f1a1234341d08c9d06d22104426837921aa2fba1d0ccf909960d941cec1671f550e466268c49188a132c1a6432590121f54191c02719d503461b290188043034434c869d0d42179c17485e12336195439b839100420efc24885b0860b192c7dd42e98d324c1c28b910c81a3034437183050bc215f439b90f505d10b7e16f8c44860b034437185dd0d7e15f432a873705e743d470640d181a243d42f390e108a60f0c2f082e98d721a8c32a8a291ea10b7e6258e8104cf4acc40440d181a2099a167c36706ca2e02133cf110bc108861b288ba827f0da42f740d185661b9431590b90d7213ea034d1b10eb9019e30e86211a15017e36d86d301a20884650805f1a0604fc0e083950f461ff403387391fed019e03486d30442017c681838317e6019c0688ca10d1a1a0436d864f1a1e070419682191631017e369822100d20e0c5f9838700ce339402f853d0a4e3db40a58cf314fa4a5c09d8d0907ba0f4c6da422180d204fc02f80670c923fdc2ea82fd13e2144c1b186d104b104fe369813f00be019c1108d0f0d7e193c13342218da604fc68b8ce501a23284034868b07062fcc86a884b10a21e343b184dd0256088468482fd119a23e40fb8b9524a22c62110c12b00d21b644899026842333a41e98d0c827f04fc27a4171802e15fc732803282df149c29e869d0d2e14742ff80d8827f017c29389f100cf0344033813f194a1b4403380d100d20e0c5ec82fd070e0c4c3ab8a5f1b6604ec64b413f8d8a0344033806907062f6409f868d0d022bfc36388490f060c8c108821902de327a033c13f00be019c362817104421954133c0d909e9088603386c50bc905c603386c50d7e1792033c13f00d20e141c180d100ce1a5c35f86b90dd208ac6898bf71a322c740898219059a0bac6e94067827e01a41c1868d0d021b6c0338bf71a322c7416683930f3e1e1c19182110432344c0b7c6550afa3c2443985e680cf04fc03480d100ce2c6c0b786550b96252468582eb172e0bcc16183dd1bbd05be58d806907062fd409f82fd070e1a3434086db1a220864191832d0f0a1e1c53f873f0f3e070c982816f172d019e02f813f00d20e0c34686810db605c451b8a0d059a0e4c3cf87a10f0e1c0c19185150432019c03f8a7a82e3017c03483830db21b6c11082cd07261e7c3d087870e0605c41338bed215a0fa2133c05f0d1a1a0419188ad043233b4678853d233505c636d82cd07261e84381851482df017c03486db0c561efc0b0817102de337c0de812f0319088600b805f00d2058c17e8221057a0b2456488850f7e082410281712492213a110c06907062b6434686db07261e7c3c388ad161d079632a8948827f01a41c180d10da61a3436d8ca117e634546798b19059a0e4c3cf8787115a29f206cc53d0ddd017e02f879f0daa036467b80d119321b6c0e0839480bf1b5402f8cff00d21a34340884d0f0e1b1c68085cf07062c4467d914d17d5017e36a80d1193204fc02f8ff703ca1b543698cfd04ce01a20f2c6d50cc2036467b80d119321b6436d83930f421c0c859866880bf198409f86d501b233dc0688c990da633f403486811a021b1c428870300be044c5c990b321a104fe36a80d119321b4c67e80690c6a19543248cfb19fe0e0c0f240d98daa1b4c67e80d90d72340409f86350c92088467f413f80d20e1409f41d3814209e209fc01703a61b543698cfd00d2036434b81131726034464c86b91a02260434086db070e04fc06d8cff0972189c16f867c83a71b543698cfd00d2036434b81131726034464c86b91a02031c09f8cff05d2190209fc6810db64af206cc6d50da633f4034838501b2150488640d98daa034464c8069060a33fc0e9813f01b2) (q (ReplayFast.packedGroup 6 0xdb41b78b80802b00841d08021002a13ec27b83e90c920e721d0c52709ed0e7635c84c30a7a228c19c81ad02e6135c37943398a7a3c9c971852084ef18847de421b8f8603620f1c3d307fd05be32480d902de1a643608605203e3c9a0b2c56b0d664b4a02dc2430435005627b805b07ba13ec13b80210702017c1bc926f067225d44b88ce119b629c45f3834706d21adc17b813b0a7a3e6c7c988ad07920f543c287890e0e1e3c3ef839d20020d4c278832905ae05940f1847d00290ce61bc83a10a7a019c19c8a73025e1dfc2b6856b19e6466c678433987a614f41be8527004e1f4c3e08339074b01042904339802e3c7422190e108ce4ca419c43a194f233bc5f782cf89920bdc097840709b9016e13b838100be016c1678ce71946019c1b288410fa2009c67a42cf80b6186c27d827700420e0402f82cf0a7a0e84411882f074a09dc27d805b00420b3c29e852b0702017c30d83a110821f4441187f7004e383c67643a186ca32541928c9a859f016c30d84fb04ee00841c0805f059e0da4411882f07420e9664a8cdf10d214521d0c381004209dc27d805b059e017c30d8ff70c6a0da4411882f074205ec64d43a184ee016c1c083690c36017c42291b110821f441e9901909c21a4c1aa817d24c10b3e7fb86350c36017c29382cf0742325466d8a710eba1e0c411882f09262f9c1d2864d171d0e961a186e50c561c9c5868ce503ee21ba1d0c61b00be21148d8903d073b131c34988c11e4d0b3e1b282cf0dca325464b862b07a613242de8ca080b713ec13b838119c2327402f836500ce342c42087d10eba1e0c6778a790992016c2498bee86b70f4c48686830d0a418c6ec42e9802e0aac991427785d209dc1ad8c4118920f741e98aeb068e0de42e78bc91896086473a905286b731241748277070200846208c3306b6311c1e9839d1fee1924626836d24290e7632587f70e710d6e1f48649189a310c1a7c4c906990ba613b8c490042313c62082e9188e0c961e9861b12d21fdc4178e0f249e05ea174c3d30c3614f462184c9226a1f4c4038e811896466c1a68c4c85a30bec12f4277989231441828c4084cf0864196424583ce18120fac69f05fe44e4302418b8ae64a6a0c2c2b304c50606785812f13f505b60b38f0b0e864002068c52d01a23ec48a987cd03024aea068c1850316455a04fc2771d75016e04f91de8043016c01080d103ea0e040b68cdd18823384672837917ce0914224862100be0b44192416d80b6008406881f507020ba41bc8267069e0f4c310805f17d6173c67d816d06b50d3e1e98621069e0e741bc8bf2873b132c02f835b0b9e343a174c05f19f2312468484cb0c2e11247f882d106f22fba168c57305a107d635c86490c4e426c7fb837d06f608d40b5928903ea14a216fcdfd03f60b0c13bc277101507d600b92db1f123cc20b5c2b303ea0ba482840d180b600841c080d119ba31046708c950c4205ac672824505bd0c962e78ce285bf0d943ad844906ca0ebc7fb42d185ee1ad44138fbf1036474a0b5cc41192a0d9402f8649064a3fdc67181b5046a08f4159923d071a05ac349923482d719247fb852b0d7205ac17a868706860cfc0998cdb09de1f6c40192a7201105ae1b2805f2469034602d802107020b440b5826701a232641b28cfd07a64852068c3d30c42017c265834f01a23282133cc45069e31320b5c3d30c421ae43248627064a3fdc0da8235047a0acc1c682df02d62004404826723621f5464c836506a61a4c26d416b828615a40b5860685a333e46248c9d09960d9416888a3064a14ac8768d0885a3312464e836519f2132c68382d11a1215cc1ce875b1fed0e76224861706ca017c46342d19a0e33e43248ff7046a08f491e82d10d6633ba168c6491fee14ac35c81b50c4e312464e83650996017c1ce83a105a20d4c2b487950c0e1fa496043a18a56132c17a8343067e04cc67784ef0fb61e3426e812b0f3508d685382350c090e766248c9d06ca017c5f7838d05ee0acc16885690c090c9632783a485a3209c7df879108860d4c11e90a680b700841c0832500b60b442f186bf0c9e228c1bc837b06460e7467e8cdd1a020f4c5f5856d05ee1ac4310805f02da45ca1cec8a30a560de402f839d19ca33a45f384490ada0bdc35882451f7d0e761ce83790d7e0e445f986b112190c8e313857d0bea464487a832308a50e7668b856d09960f4c02f86dd0722200435586c10dfa0bdc5fb435b8ad60bdc35a917285a30e0467c8ce11a1a132c1ad8d0908920b4468388a306f214ac5f7850508d21f92168c4cb1a1a15cc356837905a22fba1adc64906f2178c35f857d114617d473590f506f60c8e018904280b70c941c0805f00b633e466e8c990c420d9442087d10645016e19280210702017c1ad862100b60e746728ce9192a11241b2885d0fd20ea467188a30a5614143429290873b0e84451852b073a43cc65043a187a60e041d08ca519421ef464f43518ada112426583d310ca009c2f687d306a23cea1d7c6351d810e861b284cb07a6188402f83af089215b487986dd074214ac40088070c6a1bbc3f088170d5645242fb83510e450ebe02f921f1a1d0e8622483e680b70d6c310832500420e0402f83a119d232541b286e10f2e0ea467188a30bea36ec2958443047a016c34983528753017c1b2908b1081) (ReplayFast.packedGroup 6 0x1ac436286c710a61cc442583490d4a073c41f88770f2a4a2a43bcb0522364c440959081193a17446658df904323fd22e2c5c50d621b1c42588031d761b141a481f722361ac4363884b0b861a9494545c58d621b141a486c71096200c75d81f70b034bd4188911b05fe171402780a70c5e03141728581052521d65b18fb116c921ce0978abe90df2434642486b8c32184c5c548698c6e05ea430cd8707e6342241fcf4f1d96330a1f2c36507c903261b980c88e970d943a540f181e220fa335c6a510c10cde19b866a88df1b5c237421d8d6a0872432c05d2315051e1b2814690af0bec753484f8b923ad241bc1e713b90b5e35382d6800f066c003482d8c56499a060c6b3018120a602b8fd08f5f0da43d74827a48e46fc0a6481b86de0da45bd47f986da1fe240bc36f144520561b78b5e842f15b410b480186d22f1a3fcc36914911f9e6578ffd1975085e264821711791f761b78b828fb7243461a40198d32006205ed257017a44ea340c68124ad1f0e35087c51e4d1f0663992568cb7196c23347bd90aa1e9416483928f73348c09d8a888f47215c65346818dae1a0434586d318ba116c52c47a186d20dbc563479986d20dbc5bb479586d20db461d478995163ff454c476d89920ca4425476999723ff4656475d9f6235223adc36906de2df23abc20707011d560178454895b12b425a84668e8f1abc3588c0e8e8b0a7c4e74743a0163b1423290048e7f15cc73947398142059c75e47359e1a3acc6f98fac8e4715cc22485048e431b5c3698af88e0319d494843ffa5b60df422783fe8ceb1ab433a466986da19a237fc36f06d22de237cc36d06de2e22379c7c5035a3b6418946dd86ce30e236cc3d30bd91b26004815a8d27059c776469186220c4c0ed8ea287030bfc1c0468585ee016a282c2f70a091a0e36b86d3191519d635786b118151936050864c8c73149c31c4295852a0a4a31cc6970c7119a61b78b868c9b04bc00146458dae1b4c647464185ee13fa31cc69d0a7a19d406c460b852e0a4c2ffc0f7248117ee4ce80510bef195c22945f5823604c22f8c61d0e69159e55f8619146114fe293853f0acd01c691e8070852b379414a45dd899240fa2e1c36d06d20dbc5b645bd8062150600f820e8a471b5c2a0427184e20464291414b9f22052c19f44b786da4a2a257c4af096e036a2d4c36b16e9168e26a84d708aa061c2904331803e47520a5c2fb0662476c0a5457f823205e21cdc625073502d626480b48abf187448b45418da6321229ac117067d145608c8130846f185411b43d787960f5a289d1191c6113fe12184fe82d71924313816a8a0f4ac46fe450584863b9a11ac16709a208d227fc44909a2059c7a5850a846b1f9c1f5416b82d608d2278c1671b15138e0de92c4898b159c8098dc88987197c252c0c701ae072a214c42908be11747704429a13e119477140c986f2032423343e58386249c24940198d3a1a843aa4015802a0dcc00c4381849a0c5a0b0c17503fe076c466401982c2325400c8ce10702337c02f8621078f0db47de4019885205846708019078e0052054c0f70151068e2b581a2878f1ae496d8385192a25dc1c38b0d01b618842528ce50ada068c5c7831d0a4e33741c18449078e2f9a0d1c0a103450f1e35c92db12ee18bc1f285cf102a338c31a83c6894b19244f8849f8aa63fda214c01502c233846748381192a10a4425805f0c422282214d0d507062f9a0b0c16109ed005e00b84288167005c0594475802e465a002c0170009003e00b800e88d3005c75c4467802e4c8a227c0172651111e00b930c880f005c97943ff802e4b2a088c01702210fbe00b91f687cf005c8ba43e5802e17ea1d7c0171e29088e00b8de28423005c87740db802e036a0c6c01721b500ce00b803282c3058452f8019193a08440978c97099213743e988070c420f4c74085cf193d05861118015003208441ee86210b9e0ebc6788a730ad604bc0de836d07a6162c40487450faa063426f8161098e132c7938cea875f0e142e783af0a560e0c11583d307ca28dc5068a7b04321b4482943e59c8644d44778bf0875f0bf47fb86350c920eba1eac80f23a10ebe1b683d3075e04bc0de91350fa61f5c403881d0e8e06340b08363047a304c7408d0e875f13241d74223802a29e409781bd044633ba1e3d1d10be20efe40c880e84473ff43eb873302b604ec1c18bee8423006400a8211193a297c1e98621192e0ffc64f88a30a560e0c7218bd884230efc1c0805f04222a041b6862110823b0c5394211877e0db4310838100be217442087450faa21341118211025e06f426f818d098e132c0b08f271a01088e1e98222877f343453c83ef19dd00863fe8f12803300646708c95070229c4673861b06da017c411879d07aa2c3200cc02109f6327400a8a5f00322e041e98f070fa6201c47a8afe8033297c64e83d31e0e1f4c40380190dba3282033c1c1078d008600a802114fe33d409781bd1ffa1f5c399815b070604ec5fa402180ce186c1c0805f07a60f94010885d10821f5440283be87cb13ec03383d3002a186c1c0805f06da103440287d10032485489a8cf280330bf400c85690285019e53c806706da017c78d879d162a0f56166839986da06f41cc43bfa26a2e4447a8b0e875f0d3453e43a986da04a21d0c34926210e7629684e28043)))) (q (q (ReplayFast.packedGroup 6 0xaac1ee8467089e12841e783b987460414850405b8ae618dc02d416d87a23e5c43e415b868e045c413815b002a29fc5fa8cf50b961d5c09d8b1b1a224bbc4cb415f809246dc18c415b868e0dcc08b87a302b62a646078c6b06d20df4379816d0e9e353a0adc11706e61cc41a3811706e6236409787d30f9a1f5c3b187830e66056c0db83a301061bcc15e83b902be01cc11d8e2f03ee05fc7e8804f1be9057e57d849315cd056e0ad815f027601cc573473189921b4c52d8a4505ee1adc8328ab50b961cc455d47a3868e045c41383731516300c6928c5f02760df43798f6702ce34b43a7c5270a7a0e9487083388e6315cc1e685ec8d07090c5d245238cd634f46308c051a5e15b435b92cf114d112e4fb84111ccd062e7fe84c90d521adc17b818a843b15cc31b821c81071cc41d1401d803a08ac04141d586220c4c02a81d4873f0da40b6422b845635945608d4506f2236461787cd0f06124c1b98c9084570d1c08b882709e6174c1b985d9087611041bd822b0f460e7c55f8c2d1ac636444cf8b58873f1aa41cf812b025e0c4c18c8ab9152e296455982f503ee132436b8164873f0dec4138d99045620041cf8ab31ab2148c3ed8c84873f1a0c3a787e714b231a4892839f0276197c2254801981a2f54264876a8fcf1d3c52c85ff15f11d3e3b5874f09921e148738b368d071a0c55c8d5d19161f6e1b480b48f4730043b487b91efd1dae36b836909151da66008b29043234fa398d31106321bcc8cf877c8d1f0f449388ee4810700740048ac11a2e2d6c0398d971a2e2b046a284a1010516fe1b48af88013002427b45939296082c2c5c829063105763548843100e0f442c5868f2031002608b8009185a2afc6a18d631a2a21cc264813b09ba1f5c399815d00e62d62225cf9d1f32198c7c54009868e045c41380091512300467287b9165212840398f991c463872004c44b068e045c41385930b7e1d5c11483730322021c1be86f3001206dc22785610ab623ec1cf86e521c216641d28953167e286c3a08af880130e8c1dc8009166e2a5c6ae85ff84320d12004c7310e5204ec7b585ff00111cc653e8ab90e5f128449645bf9ab2342443084a108330f3420c45938b121782225c347022e209c2258a89180233943dc8b2900e638741dc88fb0745112e2e58d9908962acc6848b4d0a731284039808288970d1c2e583dd022e209c1e992d108960f4c2e583dd0aca156c47d92eb2146399c23980eb0a72128467945398342167c89a84e90fa6427440391170b7e16dc2c58593213e414c8528571011e0a9c7bc444b87a625a44178de107460ee47338e5b152e29f426484a10896406208bc3471cc20bec35e8857049a047408b833f0d4616cc977401d99ae1cbc0e78539003a29ac657812f198e32ec3f387d70f1a1ccc3fb815b22b64b7c27483430856401a397c4f300390f6609781338ad61dfa041c3cd025e10744b184e0803b0f645358caf025e3284583807319763ff43eb873302ba04cc96f834305f61af419f85cb25de007412680831c150f665358ca119aa333430d8caf07b20f44097872f09c21f4c403859303ee2c1c039815d06764b7a37dc38b0d82149c1c1853d01b20e94247845506721b9e01781728dbb0db440045a986da20522c0c6d324ad13965e5830517a10eae0238e4c83df3ec4272812b078a07ba0a3c14706ca16a21d4cfa9075500d6105803522690a964c58c271e6e0a943b540359ffa0f1409583a90069159e96a87a2885b14f444043a98d3e23e21c9c363235207fa0a3c6dd170905160a3814515ca2f8c52186cd10aa1e941c98b67239e070c0c88c1a8727051c0a28a4315ca2f8c36688550f4a1b141a4839317aa1b5c1b28399059a30b42c086fb18410e4e0a381450d9a212c36283492236082c600864b184105160a386b10d8e21543d283a914d6286c0a29305145d05160a383a914d6286c35886c710aa1e94425878f06da051452c88f125e20e4c0b38539059a2a8441f8abe828b051c1d486c506922a24988812b028a2a5a1d4c8770751103602a89a88753051c35886c710961e3465788d91975051e2068147075220543698b5f0c32495a1d4c3a9081b0db436985c48753051c36283490d4a1b3442588030752446c400928a875307dc1058ebb17bd051e36983a9028e1b9c206842d0c2637a2216c5671bd1103635886c7109a1b4c3528a6d085a288a0a3c147081a1ac436283490dce1cc49254147881a0ea435886c710aa1e9436283490dce1da433481bd028e21ec8e78b7c8ed30ea437390d30d621b4c43592908dcf103436283618692082c1b08829129512de2e684fa881b0ea435886c7109a1b4c35287db096e1b9c2068a68896f12dc35886c710961e34656812f0ed112de35886c710961a9425b47db8d621b141a486c71096200c75d81f70c2a1b4c948911b0fb521ee0a38afa90f324345074299852e3cfc14c43a98d8a0ea427d47318b8619a63ab82fd22364c44334907a8753175c1d44669841a14522c0c20b0b01171630b9256875317141d486690da621e21d4c6b10d8a1714363884b0f1a1b4c1a4873125320ea43ca88798c2e4a521d4c6a526220c74095852707523ec454f887786da048a1d4c6d3150a185c1d4474584661d12398c6b10d8e212c3c68a690e6232b47858cbf107f149c18e473194d2) (ReplayFast.packedGroup 6 0x1ab608e8527104d049e35786ad024e34842d38d56910b40c436345eb8b0e3bba10fc6270c92087c0b5867d0d2e4c54302421f82d6087c2f5475d9ffa1d72441ce6b08a6035c469480d901a21123dec6cd0b861a94338884d10821b5436b872f186e1ef45b9487f849601fa033c6d70daa1cbc5b98c3700ce31ba43ed291252a1ab45e942019db20804809819282d719240b586ee90f7317c41484dc86df4a441b786d514c91a2e65f8ccb199e1b542f741718a7a149c3eb817086df1b1c948884b0d161e3426e8bdb1706329c09d80a11b4d09761b7836d171907fe83d81ff01ab035412e91a890f30d9441186e10f3a1e5c7da487386d6479a40dc81b0fb5215e42b8c3c90d7363c75f8cd08e130b243844861956e34f46b88c89130a334242bcc3506b61e52414cc5f025e296a3c5c78b1585206e1b68cd68b6316c45e2861b1771205e40d8816904f44548d5827090370d9c1b58c3e80d7351c0358d66902f2dfc1b28b8c8d0735143418c60902b18743108d8e900334e42518d468fcf494c14947dd91e2059c69745eb8d2e17aa3edcd450bba3592223c0790c52111c15a47d78a4e3db23d1c36d0fb91e4635386a915091e2e618813b1acd1db630e862115691d8e3538f568e7f0db440b45eb8c4e17ac30347359d7647346c9423595822a6c5528a5d156e08d4519460f98c22e9469780830142059c750448ba0c2122a226c81b157e17bc55c40298b0600c4233860f0cae1134014460f86e6119c89c8657089a183a1d1c72f07451cce36a86d718ed1cc636a86d718e11cbe36a86d718e91c366cb8f5b1b1d1bce6978c610666349a364cd47158635e43a08c928d77351c6188d790e1a324a307c5830c1d1a161e98d468cef35d47d88d408807100c2be91928ce318743108625176d16c630f86231b1d13c66b38ac31862324c6c284f11af1164e31b873e8b172eec0998ba0882b06fc52643a38eb64a420a4c3dd02910e0650b8879143d0d4e15882af13390b9e1638167135d083e20a8e4c8297467c8e1414982da0052007ca33175e2dac5bf8bb309e22eaa004c5b1041e002400781490702164c31389e507460c4488d8671262a052a0a4c149041f003c004862706a50526004800f0b26189c4f283a30ce20524988831323ca052e34f860882930b9c1268055041e05241b991e4801f13ec0078009068e162c03c85e106323f4400f84f706221a7c35086cf1c5619540a54415a0aa105482c444b8d520e6a1e0d1170b6e194a007c373001d0bb6080902e801f003c27d4139878216d2007c139001e16641a9400f868e00242f084f70ac20724944800e8293082c7e2899c8273002409c89f50bce17943ab820b22721a1209cc00923ca1aec15683470de6112c8cf800909ee1b3c33b82ed0f1604e40639161029208342cd85970b9617d4205872902da283453d8a3704321cd20a4c5e10caa052233bc6cf068e47940fb862b041608243728e790bc20f74293857d23d217d42db872902da19da35dc5e70bca1a1632a899c893f015c2fa424184822b442b98ace84832b545668ac7158a2b2c35286750eda1b1a004c49f001213ec27b86cf0ab609041a9467794f229c42d38a74893f164c00484f7074619dc3728671093e13ea1f1c59b07c5196e8429083082639722d8c15f0b270d1c27d405b90361f02004c05b001213ea09cc3471cc204e417d833f049a083c2e592ee8a832a2455985a715410f8e96483e28a770e3c00e45398b76097a250c6370ccd112e41382fb03a90dde13f90bc829723cc15585b0801f1aec0a586910d421a7c17e830d001d05261768691018e1a7c17f85410b61003e8b086bb029200fc00f8377001e16c21bbc65b110212447064353a43a13da001c039006e000a167c05700b20c62130c2ab080905b629d844b1c5a39b20a5ce2b05f60ddc0a5415b886647b47fb405b89ee016c27d40c182763092041cd270276301202dc15b068e045c413837300b600542c985cb0de6020c060816d161e310c5f4821d19e105b60b68bf116c22f2446c9195009505b609d88d9025e1f5c77f8733244a1b22060ca7b146e283410e8a4a81072f9c5868ce3043a310202dc34706e6056c08b882704c20304041805b0b961cc429c8b3280b717842c9805b0a722b7202dc53915de1e8417b8613166a016c5664083868e0dcc08b8891059e172c1558a93089e05b40958082859f17842c9868481830d1c0af8373022e13241a980c10b961d8c09d90650a722b82060c2cf11b21f4c40980c10a722b8a167c13b1c3a01cc1678af711b203041dcc80d0f990d4e264834706e6045c83283530b960aac44e83dd08ce12841e681c907710d4e2f085930f220d4c3978a408f231cbc52b435386d20bdc3ed824306a61e8c3c847db940e087451647a38fa24662398c12f02d91a163098a95144e28ec52785730c6e0dbc3424261868e0dcc0ad81170e6209845fc8c530de62c7c0af8e7500e63934717821902ce348468d82ab0e9f149c19c426182b61cc41a38373022e209c0af87a304c204ec5fe85930b961d3a130ce1d00e62c9457687570b2609844eb8aca8f470d1c0af8117104e16241ee876302760f3c47f8ada8ec70f747c98e1d00e6089a3a7cbff17962d8c06083bf00951cc61b98117147229345078731150a172c10e8a868e630d1c44685890bc2)) (q (ReplayFast.packedGroup 6 0x3ef45d9461996a22cec57e8b2d09921b5c81f45f9828a1c845ad8b0b15aa18642fc46bb828a2f946698cd92526335a349c145113a42ac45c842503a10e6e6598b8d187e336435482c70dae0e6a16fcd8105be35f2320cb4316b62cec574864115f918ce3198c908af718b42bd8579045217f416185a701521a4c17b86331cbe1cf4465469397ee305461783cd0d2518ce6bb846b1b2502a66468bd718ee324410c84490142413c0548ed28bfb159c56a45f996b62cb45748afd04861aa446045558cea0e76363929110961b5434486d70e62200c0a18c5484fb09f4183cd790d760c1c6c2427d84fa2e3430f806484fb0e7416685670c3e1ccc2e185a70d5215544219261031209f22b3cb6b177e2dfc2358bae873b2d2c5968ad515fa211c354861f1c4d00465ad8b5715aa2bf4423801080cb1ccc6608cb3197a30fc66485670d520192033c5c30d8e21543d2806725221874312839d176207045c545a79a5e30146a08b2d18c211ae0b3874a803b00741894245858e11aa00ec01d0692002412284f9051314f429384b30511144628886ee89c319fc27c4245803a0d2418b824503b613e433f863309c214f42fe85f901b21eec2c9c37d02e51386293853d06fa0e92122c01d062e13e42cc867e803b0c4c18b801d09c2164c122428b85162a92122c1db02f205342de8df903ee490c12282350c1e0a2c15485a7119d1c8e4638d4489c30d24004859303b616f40a684f903ee12cc921824508b24a8c7f78c730cea1a94363884b10061e34270868709963c2c2a08ebb156228fc515872314a914162b985048d0f193475d823f97fa08fa326c1910f7208fa270c6c71096200c32684e10a82468454f44e18d8e212c3c688030c9a04bc7aa84e08c9b34ac75d8d288b270d240bbc5d7001100762ef831306920e3c18b8df924862404937805b05520074450837d02ee142e32684f1957a29745238aa50b2628ca226c2a90d0e232c35986b518210a2e1458d2e80b719d45e08c730d8e212c3c687e300b6142c278844d08922a8a278c8ff1e1611246a1405b8cea1b1c42887031026212c3c68c7300b623ec94887af0dfe4a4c31b84f114423c2c5b24901862e081c1a0865923c617ec02888e98dd223a2326c60f051619345b58bbf16fe2eac56a82190276059c7b1428b968630546ba8d51043204ec145487b8c4a18745e2450b8a162a2c5518f0514b5142e47f850b1e163492285c4d110f6059c28548ff9a9e236469644f18cce0b1c47d4341a2722672176c2ed0c4a187451842ed8d8e212c3c686250c3a2e8c46c8ba885cf0b1c008400f89e2003c0db82ed05ce0d0478942e79696355464082e71ad123f630e862517522eb48658bb087470e8c36388510e0611ac33288fb058e128c8a08b7491f71e8438086d50dae2bc21cec62517522eb41ce8bb0848b05ac10f8697048923de0a2870921561aa440b48e187a634e2455c15d0029205e44e881710ba1f54455889d11c21b2219acc9103222b0419a8d7691e70db41b48c3e8fbb1f74630489f8caa47a403f824f113d1bae15586bf0dd521ae4358bb88bdb351c34282f70d6e13242b685ec8dd714f429386eb067121ce30f887291df059c0c048eb8daa1b5c52848b19cee185476b470998c230146598ba51a8e1a0c384489b99262f1491b8d968e6b1ccc245470d8e6a1c322f5c331049a17aa3f4c7710cd622746308c0519661a0c46047dd8fba30122aac55506da226c61f45558e6621042aa885c8e571b7c30d832e8aab1f443f488b10e5615547fe8d508e57349c697872b1a7122c66308ffd18d90cbe3998d951ace324c6a38d8f18620cbc26488b0865f324c618832f1af1164e17b81670b25137e83084de8d93336456181bd0d91237695488409157237445548e799ae32446bb8d45130a2b02471d16d05662222470c5c311152376537812f1965236e494865e84e309c422a91ab01ae3b6428f48cb9196323246bcc8d1ac235d46158641177d22263248888917f35840138d40840314f429382010a3e1a6445f48d3991a35d41978c2a91a333446c68c89184a3c645dc48cf9b1a32246128d71177219046ad48cb9ac235d427f8bbe918f35042b986f291871b5436b8c368c1b1834303865923c522fe293853d117d23061b68e57108922fe38d84c4917b2af45468a5d04430f4c11048bb94ba323463083d9191122e640b9260914b229453748b39c363722454c6a911522a32453ca4714ba0bdc45348b185ee1e5c16b48ab997a3ff465948a98d5234bc6a28083089236da2c8c5911c5215ac6c948a7948e2af454d8a8d0d6a1b662b584c90db11d5636b8fbc86eb05bc2d183750325168e29e8527094a168c19c851d0eaa061a12ec25d171a2f9465e8c3f1982190466b471b8ab61c6a452cb8d0c9a32ca060c0c11ab522866cb8c311ace2f146bc864119250cce31b8332913f150c1c6489d8dae1b4c648489b99821554659488b9d7e222c93048939afa35c46ad8ab71b163092448cb8d16fe28cc5b58335175d223e5378cd307b232ca446c1ad02ed209689c82b3071a00c4412488b837a28ca416c11b00650656416804f032917de31587e70c1a182400f85f69113400c377428180760a02443d1390bf50ad6350869b056a0ed43e184532126035c6e448278d8e212c3c68803258640246ae80271a7d) (q (ReplayFast.packedGroup 6 0x2a40e9818a834702a40d1800e83a71b5c33a88571069062e08880a9001e068c00ec7950cea1b1c425878f0dae1a2c00e816711e1044633a80a9001e074c08881f503161cc43ca8c830bde321a0fac69f0d362224127860483a72f444868bca822302a400781110316068e2f186490c5612cc33e82dd11121a5c302860704fe220c19883168317215c3108554829b243462a411198b21cc43ca8c711876319c43e8ec305b21c1423087e51e8a05f440f40a9801e082c2bb80790bee093c12880a9086a0022054c20b00f24a04054869b0602222408885e48153082c96b409f9ae22d446c48c2508d6334202dc64900530dec1be84af1ff100766b5813f1add00460088c110d6630aa008c6b50d6e3582007c4f9005200fc00e869b00220ffc00785de802300743e1805b00220ce400787770d421a6c4f083010616053411a828b013e2e941c88bc2813f1ddc3b982a90b1607ec404880b0faa1de4785827a80cf2d5c1ec8b2c80b700743e1800f00b619d433582f500ce31cc363884b1092200c3c6809f01521ce45cc86fd0ada49f2054c1fb1bfa3aec2a08d731e1634fa04fcc730f3202a404f8b9e81531d7405484cb0dfa3c2c5598573156102a60978a9e813f34a468f8c5909fe34ea033c67507021b1c120884b0f1a2064033890d07d62ca2033cb251e162cf202dc675003a1f0c00782f503ea19c4335805b00ce0e7436386db0f5e1bfc425856b204e20f40fd84cb09922e9a033c6710f321cc4948405b8ce21e841ce4029801e00a400881450bf219ac16f83348053003c00e87c3002205143bb825d067217f405082c303f6027c0d14011803a003c0fa85de801f13e401482a9001e00743e180110012175c45086a100ce490c34d87c5066e0c344f0850b0a7500a6008801d00121f0c00785d700b5003e0339243003a0c241868011007e20dc3e283370602084400485d70d3e18a43068029133a110c7d084510c6a1bb4054818b001e1df20c5c67507463edc47e40a9a48607243be406789f20074180801100120bfc01f81110d3e1674308823d0bae1a8434d89e105ea1f0c1be8c7302a2019c185805b04560aa4450828b089a141427892cf0c6e15cc46386a910761f547854067803a0c0411e80110012175c1be81510f8605e4350869b13c20c640959225066211640e94011803a02a40c581f70612019c15a814505ce0042033c18b03ee02a42e1801d06021a7c0fa92750c521834108845104fa19d4033418b8152007411e818b056b175c27a418b8bf2051415a812b047e062a15ac349063108f618082ff0d3e1a6c35081f500f2111c1ed85e4815300743e180a911ee052e2eb84fa81530ad4921801d061207dc18087c302f207d411e814b11f619d417585c30151052e33a82eb0b8602a40a542b5803a1f0c2e182b5028a0e6c19c825d0bae15ea1cdc01d056a1f0c47b42b58d3e18a415a8078868315b47ab427b974a1a0c13d42df85be234219ac66b19a22c2c61f8cb30dae126a0c5c145113a2f946698cbd187e32cc0c58cd6848b051444e8ba50d521cf211fc7090d521a4a0a5c61d0c4a2b4a050c145185e18cc66b401d89f2007411f8690803b08fc00e831100aa145409880a1023a3c9a050c01d0afe0284004823f0622081c0a591610256491c198824508b2175c0e9cbc100b60aa419c88a9114214ec278844d03a6183a122c5770c520d04306894f0bf508f63998201047a159c5c6423d8e660804175887b07360b0c76e8fcd1bb605fc45c4201965a211c2258ad4815302a436388490f06080430e92910e96230a100cb7d177a439c5b440a98b8602a44ce86350c4a4a44122872e81531b1c4258775047a0ec439786252521028611f801d0256489426f82010c5a19fc0a2825d067222447ec8335058616446fd93190142090c05440a181423b52100d2250256190429e85270b461334100464185d605142e1825d11420ce444882cd0b23028476e44df8c5219fc3148577047e0074188860d066220942fd4351912635c40b38c88847f08fc27c428996fe1b5c39e41a3991a068c61f42719afa0704668423f84e20074923812b0692002433b8289096648942bf8331049a1d4c10f8fef18e617ac22c86ab047e08d419c87770c1e137c3e988070b162dfc5d58bc306a22eba26fc3d309bd162e0fd86410b2108fe33586c71096200c3c688190c9a08fc343858b10ea15b439c8b991f620ca45b84739921a2e6a343c1fb11ea0f4c343423f8eba08fa326c2410e723ff4592864d07d72bb41f58b208eef0aa44674739965e2cdc39c8aee8cef09c42ef46419bfa277a138c27109f1141615488d684e300741a480090f76175c126822906620024912924702562f041be8ed904e2116402d88a9055208ac450844d09e2183c19c81d383a62efc5bf8bab175e15cc19941d3a0c213c41548c73058e02a412181d30fa6236433b8c11261e14120e9c77703a50ce6154864084e314f429382710672148434c848f01b11eee12683310c5219fc44342df828a22743b882df0e79126e24d8b8c85cf0b9c6498c311a8e0bdc354889a85cf1eec5c68cd3187e0b9c66b47bb85d60b346ed86928e970b346ee46418c822b52008c01116b9126e5f28cd3197a30fc17b86b50ad640cc6fe42df85860b7c0e08e270936323216fcc8105be360a39ec5c3171a) (ReplayFast.packedGroup 6 0x2a65da87c08133003c00885cd001100c6008800f006213e2043c7471516243455a40838856171a018c65500fe15f400482ab0a7a021c0188401223e3c22008c00f0d7e170c00888e31b7617240a287e90ba219ac0a288d10ee222744554011801e004404180990bf202a411f8cd8815317e4855889d0b860914384823f058e1aa45f28c3f197a335c37082f7048613243bc879706b209e40c1876a813f14b423740998022003c04185c30d7e15f432a887f0b8e019c2e684230cd616c430c8099192633643aa8d84813316c433582eb05120b1c04c86d71bbe1c5c63040998cd616c414482c70b86210c43589db100e20041e988f4810f15f435f86512272095485c802d09b1020e35f81450afa195443f85c70856019e1e085e68023003c008814521561c2435486eb102d004635f857d0caa21fc00885c70b9a0f02012c1fb0ec500761758ad516b62bf44238b430486059c7e3401180fe150c35f865501b215f443f838d0bce171c15984010805003e007801d013e021c012862f05c605dc014863500ce227405480830346004404c8c0518220d3c61740998cd60bdc04c8237022a1f4c45f40999a8a35946c984c9013102a6008889d16a22ba457e82f701a1026610c856b1d91020e1148c8880cf027c007802502ee007404180670cea026409f809d98420c1460040998dae0bdc04c83690b89026633a86c710921e0c425878d030224346ac88d91565019e33a808705c600a431a81770c5e019c2724083803a027c01281770e42020c04c80a90cea243404e40a9964a0da430a870081332bd41828aec81071c8433a86a516522d3457c8b53166e2b942b584c905ee3b32033c6c710a2204c01a82370e3e320a01ac86f18b9009627c80350022007444e80a9013e003c1be931d029e14ec06780990cd6068c012853d0a4e0e94221806705ee088404181e31ac2277c1ab42219a82351c0f1c32b077e4a4a04cc0cf263a2274318820b0eae19fc2bc82db20be22a404c818b002208842b981e304563042110cabd1aea0da447741e385ee08642b98ec9065218dc3c2878b064d062e98e8d411a8e18dc39140cf991a2f5c6368c611926297494983b911b100d627c801d0152003c06780351b321b5c0c54035801e007405480cf0cea18c4105867f03c6088411a86c710961e3401a81ef180d08d610586310d8e212c428878d102600d40f78d4b2526353a110c6750be245020f1c20b0c6219d40c886c705ee212c424878d0f0606040f780351a9906063b487b9064d033e33a80cf1b32078c0c08221179a28d4264845a84431b1c4258851102608843258c82844315cc94988290efe321a0c0c8850301078e62e8c851916078c63440cf8cea18c4105867f0d8e212c428878d1026033c0c0803503de318a0c0cc5f17964a4c62d40cf98ba00d463440a9803a02a457e8369047902a600e80a90cea1b1c4288703019e19d40c0813f8c2e4502067cafb15e62be44348af68153007439080a915ae2b9c09f8ae28153003c00e81810c2e19d439080a9019e062e33a8fc8819f062c57a40a98302185c39086310cfe016c17b80a9043a091c0678a18843b132c96c41818e4216fc5a985ef16b102a65948b21164e2c7c2688f2c80b72bb4504805b08b5027e00e800f013e05146028c11099222744798361207e309204fc00f003a060404f814511e60d8405480a198da3244644834f18c1027e0a28011107e08d482f86a9043a02841b0834d013d08760a2889d16b62d5c5748afd16162d0c2b982f702ce1a543cb88f0830300740a28011113a23cc007823d06c219ac45881811046203c41786bb043a30ac6178c31059a128210ec145113a23cc1108c9118c2324c3548613043908f6008889d16b62d5c5748afd16762cb45ae857305ee1324354892e845730c41998c14845332345eb81151921027e04f8c8884431a9c458882310821e143ce880f100a1aec1d4870c843b22746468c91192620349494181830232220fac2291bf2143a0c0cd8d1b1e362410e8c24822b15b415f83d48153004433582f701521b5c08a83d30c4240fc90f84c91ac1045669c8277196503465ab8b3b0db22cb2054cb511b1209c41338cd0805300a4004409d8d8e212c3c68b3311b2285a041cd951ace1a1445a401d801e18ac270801c80d3317c62b84151e25004e399866b18ee31b46448c8118c2324c296861b01a21cd449b817d0025016e26592ec803b0074007862b03c1007600780a9003a19ac0348009010e016c40a88bb034600960128067980a30ac1ec8a46804b0bdc008905f0e66229c041806705ee0f4c325917309b61e142b585710f9a3d740128d611aea1f841b48167025e390c0c0813b0e823d1408a8533013a03842224083802235046938b2d01060b5c10c8707064d068e0088d3d16a236246ad8c25156e086417b88d901821f343c1832680d30074054822b00d2003c0fa81a280d308d404f88f30022417c399866b0e560cbc0348c2b04422f92034c8f30e660bdc1e991730ad601a446942358b4e32ca115c01d11e61ccc054866b191a322463081d387a621c200ec0a9001e0074004808700b6177a0c5caed15ee14345774111921a317a00ec6750152003c08886d7031607d411581d30039062e08886d70cea02a40d1818b04571b7441a8c1f0bde308a0c5c1a30222))))) (q (q (q (ReplayFast.packedGroup 6 0x239c00e81eb155e0d345d240118cd619c43de86c90e66218444788bd006a208c008879d0731004e1db80128147160c3248883214d028636f88f3258e1e5204cc00f05f61b043518e610b2e4bd2043c00f0706003c17d831703ce061400782fb010e23e418b8095049e0a1413f84f90716034404e85de810f003c1c1806703ce44e2033c00f1cc24bd2007c00f06e613e4007808701320824033853d0fae0d24165409f8cd643c40344087801e0bf404383490d210276324867d095e178a043c0870132082c00783490cd1021e0078099041a081c033816302e213e2008c8630021020e2be8655223a3c22033c00f05fa021c1c9806701320a1402a80830d7e17d42d784f90dca154c44040878742003a033c083001e0bf4043839300ce103404cd2b5001d019e00785c900ce4ad2043c0830d7e003c46680990b92228c3278385010e0c8c8974099801e019c04381e71352026404e85e681330bf404c907a813b1afc32a842b0281019e00786bf05fa15d410386a3013a1734033409da0f6035486b409981aa0582043c2fd06c646a40b04083801e0bf41a493110726020c04382532236082c2f5911b0416178c17e931107260a1413f831d0a5212cc374867c810f003c17e834922364c441c98055029626a2041c00f0692446c041820b0bbd020e007834922360bf4988839303ce01544d481ff0aee17d4007834922360bf4988839303ce07fc02a89a90c52078400782fd06924c441c9911b00aa26a42cd86ab03ce07fc2f2825705d602ac923812b03ee07d40b18331070e1ba40c6865308a6031c252910b0106021c04c809d158630c42ff8d94813b0b1c8418edd08ca422204cca33171a06f43a1408796861b54100408385d6020c36682ed10961e3404c80870f1223fc43b8f0b196102662d4873f0bfe1be2043d2910e960dba041c083043a16aa041c7a3141e048c580406583d2458a02dc6590cae036a01ac66b006a2d42022c61713c500fe2e884fa806b2d5c57e8b2d06ca074a018c6210c3a2d3a014cd6d0d962aca010c6272499004e3a992a3062d00461638b8c801f003c00880131146193c0da8021071a3f2c01440218c5e031416e82b30529004e008800f0042004c01888f3001200fc2e68369014100c601080310026004400780350012173440a803f113a027c050805b008a363c61885ed1acd011602d88150cd601942b688430ec61cec40e804503f2262c1e9809911c2301417b80870792020a04cc3d31a4d020e411882f0992134c4d588010dee2394177817b13b614c4297800a80cb2054054405b8fb6363201fc6bf0c56195405a8736806b00840188011001e01943358083113a22c404f803f0dc21e9401a8cd903a20e5201ac89d0cd600d402d8cb319a22f9404c8cbc80b719ac1668e2700b5020e35f857d0c56195430482b1010613d2034ccb319a2177465e4065806201a4007405b9696332469c86a9084900fe57e8c811926322461f81c109cd004e01880210022003c0098369001e00440108031002600fc00485cd06a2019445880650d7e1ccc04e87db0892016a04ed05f1aee0d3469740658c561cdc03f848d06fa151a01fc00f00220084018801320be1ccc18380690cd60d4430d8065084a00fa034c5cd09e9004e6368c8118c2004c63b852d0c62082c2e681ef00121e340698c3e80b71ccc0b386a7108a3b043f0863522f6142201accd7084a2d6a018c011001e03440188f1d0dd60ba400484b5019d00c6010905f001e0044068805b006223cc29d836918c20d346444031801e0044068802120be016c335889d263a00d403480310a760d3460282f7010f21043ed88050ada43a435b81431a4d00c644e931d0062206c42086e10ada20143cb81430fb901a6007888d00220344155845700b600846c68d7102ce11249378ab701823da202dc631041617344279147030a0a5c3f380a31cfd00d682f889d263a32446308c770d520d346448631041626940f7403197ca0bdc3538cbd19ae330435b856d02ce13448a24021801e021c0188d9900421d1c322929106d204446434021801e021c0188d9900b600d4010836909c90086358802106d21b1c42987fd06b601a201ac0350b02027201ac6b125221b5c3698034816b14443724031801e1afc0188010810f1734004814500cf195403383531e49016e008800f016a002402d8f1d095a033a02dc011001e034405a80090b9a045402d8747010e1b1c425878d11fe3c2c1b48c5e80b704fc1b48c730d4a016c0c086af0d8e212c424814d0322085c5e5414d8d5e31cc3528035029a4b0c83481fd02ed06061ad8c5282ef20642b6826509a2085c41e893d05f211241e482a4827f0da462c8bd114aa3d7c0979262822b31cc6cc925681a31afc2be862b0caa01fc39b867f0a2e0bca05ac89f028900861b48c7917a2295486a81bf0042214a018c57d0c56195430482b10106144a008c00f002200242e88030815334f46ad80b5156d027e335889d16b62ba457e8b3b165a2d4404cc56d05ee481a01fcb4b1676027c5a1403189f2003c0088031007e002425680cf0152026429d803f019e417c855811501a2220208ad05f0c6a1ddc2b6834d0de5034629580d1069a148c69340d19a7a30946ad8e43156d033e0c981c905d1016e02d86af15dd02a6018809901521e643d7835b0eb5) (ReplayFast.packedGroup 6 0x174c004418d8d7a02d61a180b4806b00d432f418b87a64ac4740418786861af400485d3016906162cd83dc830316e415c922882f728f42518a4482ef146c7354171811a41e20b5c61f2405041e00780150b9600246518b1b020e313c17e86b9002a34440b3911b262207dc105859702562e5c35183830586131c5fa90c519ce13743c6875e820f0d2c0048b1b194605ac5fa81711a0a29fc0de8107172e0b0c1cb879f0f0e124c0b241078012328c58d801513d2149c2e5810682e300540b28009194605c45cb820b06762fd41f28a7e82e300246518ce70d522c6c02f8625204629fa0b5c01501570d0c2e580aa82cb003c0b28167868603ba0b2c015001e002464b8b0f02ca33c42ea8cf5059a059c5f482b70432412c175820b223604720b3c01502ca02ae055800e82cb003c0b1c5cb002902661a1857d0d861e6c2c28099067601544164003800601da03dc0e700f505862ea800e82bb018c04784770f5903b60768273037a0b4a071c6b901c505361b590728297003c368831881770d0c410409f8c362372037c4c9017500fe06280c3071900ee1c7831b0d9e1c6c279836d071e0c6c367803b141a28445048a0f0dae0bdc0378a07007e28742e785d51432027450b403f813e00fc50b85cb143100ee18d86d100762bbc0de813b24de3daa01dc4f306361b44937803b09c62c7a01dc38f09c606f4097839f1e3e2cbc024853d032600ec494855680df282450691990f9a46c41aa81671426149c29e883f098900ee2a4831b037a1ca471c8fff1ed600ec126805d00de04ec09b8aef118a2c7c3a08b2f223e0fa429e83450172225c14f900708fa4ab2071c1b1116503360718792807700545068b0d007604bc78f403b8baa172c0a580491c723fb458b8b1b0b12002488d8aff06da00ec06782eb15920b247ff403b95fe2bac01d8ad90d6a0bdc196811d03b23ffc10180cd1131052e2cb86cf141a2c340978f1f028b01542fa41418baa005209fc35f21f9049e39287a909d211f48fe831e8247048c51182cd058628c2091c2c7058629b208ed181055a030c17840118ab6061c00840c196822c240608b2a822b0abc1258ff68223030c24c40d581aa0e32083cd1117ea313c2358cfe81df002492a40d581ae150c03840d3886647b437740a38d32028a068d05508fa416a067c20b0e4d02ae35e82fb0f3602ac103872681971af405a407191b63fda01fc61f0d5221cc42e86350fbe00fa016c6bd005a01c418140b585f602d43cd80ab040a1c9a060c98515f502d617d80b5062a076c05ed15d1fc902d612680aba5de14d47f2409d87a20272054c6bd01471a743508a9c81430f3c28c8678813f186c0ae409d87e61acc89a8fb30fa614ac409809d0ddd00fe7fb84c9007d027631a9286813318ac1348e30804b188c01240878dae21e2014c0290531020e353816480d703bc82440698dce3d82022cfe10ddd00a60278028807f14ac8aa40298fce49040628262803b1b1400740118a4e147a007c00f0706004400786c105f6007402a830f026217d40ea811d067e16cc0f8401d89f2007401f800f1c56007400886c105f60e2c1ba92db071200a42f5909b0c4e02740b582e501b500a60a5801d8022003c3608045003a01542fa85690afa15d41bc81f709f21bec051401d801e0bec8c1800f1c560114008812b0d82007404180871b3200a43408619113a01a403582cd013d021e3188575093e1672041c00f010e0072014c85711e500760078e2b008a004412682fb227200a427c824d2272170c19886fb222241f400e40298052020a022c011001e1b0417d804500aa0c3c09881d5023a07c2022c00f008a004417d809909f2093436086fb030a17ac318860a8133003c043ce2b010e004419882fb0c561b0427c838b0dca19fc2a991110dde488c02d829301ee0a5a022c011001e38ac04c80a11782170c198812b09f21ab402240a1801e1b040088099023615dc2ef40998bbe0044198813100ae019c5e0800f1c56170c09584f90df6011663980bd09160112043c095012202fc065829080cf49d410880788023003c1c18010808b062c6a24011802213e2014c07f0a2e3c42008c02900ce07dc0078e6105f6004447c80d10df613ec2e88d990cd631cc05088f310c20d04473401180ce01140ed85bd0052004400784d90df614f403f4045896e00a627c80a900ce07dc008869d098e021c0078e610d8202642ef883f0c0a0c742a986ef0c6a011409380290dbe209c3ca4045808a02ac430402998e6049c92b8621005102a600782fb11f2026603380110d3a021c00780990b7a076c2ef84d90c0a1bea04cc06709f610ec8db800f1cc2170c360838b0b32175c175867f0dca490c2a98561020e1bbc31a803518e62f0492b86c90e462294354888a806b49d402d401d8df60072008c4f90132003c17d86c10d4615a40438e610c72019c0fb80110afa00d4051831d0aa6228a051cc731b3219ac05088f31eae2182050c85724ad00d627d85c30ba20072008c00f0d82019c0f481f709f20bec3518639013215a40438e61002200d41c4831d0146154c05086ef0c6a02a4022886120be02ae473834d0e4502a609386c71096200c05486210b1902a663992570053185c0148d3a806b02642ef40118b8616f42c3821f002100767f78c73111a19ac3de886120be)) (q (ReplayFast.packedGroup 6 0x3fd407b904b08e2018c07680dd08ba12ac82b854901263f0c0458197009b002c00cc6ed20b900367fa81eb1c99001e00080c7085614e42194001818e00040039055085602e420580192239001e06180c5018e018482c905b0a963fd41d78ed101f6393401b8101209603b4003905709461194026905320ba0ed4150800d139e45e44a9400da0b21194829904b04ca09cc1359025208e01644d9400780c241642a58ff50186031406383af037d0006030905920b603fc82a80011da200347fa8103000e0136080904b0112018c030905908e6037406380c308ca07248299047076a0a7422a85e9009a469c3b7871911da067c7bf934f1f8501361da906f22f24092006c0070112018c030905908e60374063819b02721eb438c800d234e393422f846501fa415c829904b009a10e40684139800e018482c81391c9a03f4825829d208e040c0309059039311944a783b520a504e60cd806120b211cc063800d0fda117c23290570392414a006c06d036e03b406181d0800f018482c810320ba003482580fd1c9a04047fa806301da018482c80c3000e04e43ac87c903a31c3c0ed4139801a412c0808ff5033603f4726806120b211cc063863d08ca414c09c87ed039314dc2808906827303b406191a30e1e191c31f81d11efd001e7fa808900c2416407680c3000e1c2c0f0400d8112018c030905908e603b406e82a101e21f1c3ff87f303423f0c4918f7e800303fc82a806320b603b4030905901ee03d48258ff50002415c047800d20ba0a84331806a801b415c030905920b611748299057011e03d47fa819b01ee412c0798e4d00c6018482c80ed018e03140069047053a219c035859f0cc2197c028843500290036029905701ee03cc726806120b20034082828313650416726895305024092006c3ad00c2416423980ed01ba031c06180c50e161c543d487cb23de0fe4255859f09d2198432f8f7f0dd21804011400181ea3fd40cd80f72096018c030905908e603b406e8001095603c4330905d0272411c14e8793001a468c0824139929e04e4502400d81ee412c03180dd018e00341d3871920a6469c029843501a10416076806120b203dc82580f120ba11cc06e88d50956198407a8ff5033603cc72680c701860fe441584e90b3e3dfc50290470c861fbc29b8501260e114c351802f0d820542000c0f51fea03cc726806300c2416423980ed01ba1f1c00080f72096031c150829d20ba411c30188e908a903fe07f810520ae0eec0e48ed101ee074a0e4d05b01fe041482b83bb0392393407e81d383a6412a0e4c10520ae076482581011fea07240f141d98776074e150829d20ba253c82341c9820a415c05b806120b211cc0e4870b0fd6425487a41c980da03b4061863f1b3e0d120dfc45f1da10416030905908be1174768905301ee412c150810481ff018482c905b01da03fc76880f301ee03d482581bf01e2072482e9057049213020dfce4d00ba3fd4030905908e603b406e87c7000300043f981bf0689000602e87c90f8e1c3c003800100ed0726076806120b203c49ad905c837f248c7e1410584924172081c45f20ad03fe0309059018e1194778905281db03b4207806120b2031c07f82490b6e06fc4f380f3085103fe07680c701fe040c82987670b761bba081c06120b2105c72680f313d503fe030905901da103c709911720a603e622e905681db103c0309059041e4154208931b20a503461da894f08aa0f8482385e90b3641bc81240cd809a117c4e6905680c3037408280f901fe412c7688e4d006e0724030813d00ee409420780cd030a2252066c0ed20ba03fc72680f91da20724030803701ba01dc207824901a10186076905d01fe040c7fa80f91da20414825870f00c2103c0ec81891e6a074c06683f101a3414c2db89e703cd03362078e4d00ba225406880cd208e05fc899920b1f85074e2ac866f05c104660bf8fc302320b12030c1031fea03e476881891e6a074c0f4905700c2416c709846320a507a607c8ed102063fd40c48f3526ea074a030c1031fea0374082904b01f23b4407f8e4d03123cd4385805d0186018414e904702fe3f0c08c920883b3066c376905a83a741540e480ed20ba030c38586ed20b6049c6cf8f7e839303fc72681031fea030c0ec40ed81fe393407c8ed1006e040c7fa80dd039203b482d81e9112a074c03b81eb868a056483a8f3483a707a482a847f01da416c082904b054203fc726805d01f23b4404481031fea037438581d30ffe065c7e141e98392414c07c8ed1084e445c0f3c46320ad03b607c8ed102063fd407681e383123cd2076c1031fea066c07c8ed101fe393424080dd020a412c15081c900ba240c387843b0186078444a80ed26b23c841de830d223907867268ff503b718fc0ecc34503a305640e841d38e160724829810520960a8407f8e4d00ba03e4768808902063fd406e81d30ffe06647bf846313aa415a0e9c47f08f6415446f90568393107c82a847f020a412c15080ff01f23b440818ff501ba10bc0e4818501d907466cf8f3481db0224726805d0ffe1dec01b904b12a6409407688648393040c7fa819b032e066482d8fc323b23dfa0dfce4d20b2083c20b876720a506d6353861b108906c68018ff68133003c315919b239619540f29191013221b401f83e683470b1c0fd85068323) (q (ReplayFast.packedGroup 6 0x38ec07881a5029e006c7e1808b0126067c82d83890165024e238809700021eb414d80db091e41740b882a1208e4834825406188e20184002800320a6013c726921b0e161c9438780eb00ba000418f905b0ab6024c0598fc30536022c0ce87ac80c301ac79a810902160182027c04f016f000c076402b863e13a439687b31eb1000e0358f35000a03cc76880b720aa03a482c80e50312060c7fa8fc32212393410780030e1603c47bf81270056416a078c11f1c7503a605b8483085e03c2062c06b1e6a06940d580c480fb393407a9025000a0004330867b0cde412c4a9905d01d20a8409e87130f021d4416a8ed104ca01f207ac59b08620f72079c0011cfd03c603a826f1fe903b6829846520b20376241843b04dd034600083f725fa18ea03ac483000201d4726843d097a0344027407581ba41540358f35000a000403680750e16062476889b50be6146c44a905b024e3dfc0d584b120820dfc23a407581ce01ac79a803900da120c002800100ea01dc2078895097e0ed48bc867b12a5037603580191e69034606685651fe9033603581e2817f02fc1d9842304c24b72063c06b1e6a06a40d780c580323fd205fd05320b2117482b80898856445a03dc13100aa446a035c06b017e01ec1f8905280f701ec768808903cd02e605c855911023c82044c06b017e445a03dc001248101ae05f808920b201ac82980011cfe0f7c03d8ed0811302fc044902120a5022604485651fea156482d800123fe39340739055000a104c01e80770e16049c6de8f7e817f0224279800e816f108c88b40ada0ba0a848254089811210ec27b40a3824e36a2005c0010016088c82e4089a0b203c4829806b800211949208ed080473fdc27e40058046416421d80051fea008c82c85650111008e01180051fea000405185610399008e03580051fea089400080051fea028c0e580bf015a02dc1c7806b245a008c82a82650dca0a3c146904b12a640ac08240a380d648b400280a31fe902fe03580051fea0894035922d1c9a03ac1c7802320aa11c4031828f0dca4094143828d017d028e0d28f7f00d639340aa80a2817f412c4a98fd3208d008e035922d00d600147fa8023014744a479a40898012073a011ce4d0112414c0028ff502aa3dfc0d280231c7600bc215814f0146105c204907d0029022603580051fea44a479a81551efe06940118421029e028c88e92dc810b0004136407b876a040a035c00113d6414c1368e4d086a01ac7bf815520423cd2035c435000a3fd400081a50012072a030ce3b1efd001600280579c9a00a648d9053005210f482c8465009f48b4768402980020212006c45d20b10016002806d036e07541a2400580da06dc0ac8f35068a0bec92340018186000402b804f1da203cc006804f1da203cc726805d01ee412c002905b00ae3fd40cd806120b2152c0148473000203b406e80c300d6411c044828312a601ec38587110e2a1d243e5813f038a1d647e182c10fe501ae02e819b0a9611cc046829d0c861e4c03587490e1e0714166807a8113000406281f306ba096a027c06120b21194829802900c24164063845f009d015e06180c5018e0ebc768802900c24164232845f20a6013e48390568053018482c80891f8600a476881831e6a013c02b846520a5013e00080891f8600a476881831e6a1a7c34d85f48053001400086a10112147c37185251f8602fc07a8ff502fa3cd40279225061a0bf420382ff08a200a2044c1110001008e0908e3a801b03f41a240078fd614da002c00d1da2001c7fa80d11f8605f479a804f0002001482980cd004602240309059017e117482b83bb080d0346002905300c2000482c81251c8203e2006c00520a601840038ff520b2030c00680f8819b0344002c0051c9a03cc768843700c2033482c404d83320cdc7bf4021803a287a006c189001900660be8fc2800b001c7fa80ff1efe0664036802300ba0004030905901ba384c82a8471003203dc82580210e1e1e4c82381f3009a023c04590571f860494002404d80da001c7fa8e1320aa006407b904b00ba03fc7bf819900c24164238802300421c3c026402180da0004076806120b2037403b81050072008207fc001018603f609082fb02a1008e00380010d3e1a6c06180230689001e00390530ab603c621a84f6800f031c06280c3075e001a068d05301e6001e0038ed080430c3479a400d82323cd2000c00d1da20004829800780c2119482c4001923602fc0638001018a001c82a800d00323fd41f78ed100c2416422f846520ae414c1da80210e1e45e4082402180020034768806120b2117c82b846520a63d9405f80c7018a00647fa83ef209603b43e480d10946008421a810681a30034768806120b2000422f90570a2e03b4078905d11aa170200cced100c24164232905302fe117c7e1858f20ad003600390550002018482c80f301ee03d4006808920a6006408284350309006603090590002001c82a80f301ea0034044905308e203b406e870b0e261c543c087cb003212ac07a8ff501ee412c079806120b203b406e8435020e1bb482e80d120ae15142cd801d0baa4c0a068c2a100c63ce40dd8e51002a166c4a94019800203dc825806100324162044c0f7209603cc726806120b2415407680dd007a01dc38a870f0f96022400cc66300310226030905901ea) (ReplayFast.packedGroup 6 0xc4a008c0030a7a13cc0d3853f1146404a001cf1d0a7a000c0c9802f006a003c35c8929008219b433984b908d206b40084041801e000c279853d0326149c0178071129a1782017c53d0a4e120c244821a802300bc0b7874e8007000c008800f0a4e14f488a802f0d7213cc0d38dc9007303bc03d40118a4e14f40019115070600443d380550676003a001c00f23be149c001800f227e0fa2001c003001e13cc2f040358a7a00e2001c161005e14f429380350a42147434c800301b2407c02884c2806b14f401a80399fee003a01ac1610a4e123c7eb853d1252003a017cf1d006a113c0178039032500be01a802f019100e625a8008806b035c29e83730a4e01041d2402f8a7a0dcc2938035007214740178041a1c2003a017c5271e3a4a24293853d06e600d401c851d08aa00bc0b980c308cd00e626b8592806b14f42938f270a42011426a848f25121152019c43f1fce3a02012c0690081007e10c8000801b25442d2891d0f61001e003800f173a00341a180cf030e32ac00f85cf0195007e69b8007173a00340078343019e34c417d831103ee2c8c1b6861b038e1e74893400d97f6007c985800d001e0d1c0fa8000803f003c0c8800d803e34dc00785cf1a6600cc6988007173a00940064033803e058469b401f97f6003c00f8d310b964c2c15b802b8da2000200fc007173a32ac59182cd0c361a9c8e08c57003e00940f2802a803f32ac59182cd0c361a9c8e0801f18ad00ae69a86d3084900a63098832804b2fec6fc930b00320002003c02519560de4003400583ea0012003c0251956001c1b38032800f00a469b861f004a32ac003802b10821b5c019c37318ad00ae0128cab00121a943538d390bb234c2003c02519562fec42690d51a7206441a3930b03ea001a014c00f004a32ac2ed8008804b003c0148d3716460b0c0128bfb04ca17542e78d311a664c2c0fd85ad20e100a60148b230d1a00945fd836b1a3a449c3cf8787115a2a0a014c2c90c3e1984012836b071e099417590f117f61a9c69885cb26160adc6e8402580520dac36b80251a6e187c164802b1ea634e2015c0251a6e0b2436b838f04ca0d0c1758ddb1d7d009636b800f16460dac2ea85cf1a6234cc2b5802480530e0c62b400d995616242cf8b23003e315c36b8365001a34dc0da878321ce2fec0c6800e801b0034007402385660a4a00fd11b00331b44007400d995600341b2920518ad0036655833b17f61a9c54186210c5e00340438c56801b002c69a86d30251002e0ca88cc800f0d1c000400385760362000c04f0002416400580070ade3fd2000c00320ae1304000800b04920ecc20284910045000600080bf00150006014800b0002121403e84be8017001c7fa800b00d63baa005c06b1e6a3dfc085800320ae415423b80071fea0014000800d20b2002c82984631da2007c44a802b20b610ec00c401f800e39ec7fa400b9efe003482c905501e6002c76840198aba4bf2005c0071fea002c06f806b1e6a042c001905708ee001c7fa808f000a0004217856509764bf4068905b034200cc872400d8006415c0038ff508be1174768856320a5002e8848e4c800f00040668ed1000e39fc82940078006415c00680070336000c82b806b1e6a001400c9053008600d4005840f087a109c726905501ce01dc387815c80170064829800320ae002c00c801f20aa00e44e88894803f000400f4039806a01ac79a801920a6010c003819b0006415c002805b02ba1c3c03b8056803f0fd400f80a6806b015c21d806d0032000401a8895090a00cc8e240358032414c0038001006a415424280b9097900d6002806b1e6a010c05780770e160a6c001905708f2000438e81270b3e3dfc01c904b018a011c2448673006a0052023d05d0c7a00cc083403980020a74150904720ba025476f40338cf619bc056401b8baa0f7200cc06b1e6a06242f98ed08017118c7684007a0b6001c027800b00320334023820e8033416c02780011385002e002806b1e6a416c02e8e4d0072039c03b870b0e1e006c0039055019a3b4402980331efe066400581af003100ce82d801b019a3b440298091009e059400390550006415c23b83ad000a01ac79a805d1c9a00e407380770e161ea41fd86b30e1e018c04780011baa375c0d9800b032e01347e1811f2082088c19e905d076e168401981d70de2043408792771191002e048800320ae11dc031808f00021ffc14d800b01b6412c24a905d02e24834823405d810a006a02dc0e101ce0eac768401b8002006c243804f00b612f2023c0471da1013e21a804e80b7414c00190570ab20032027c43b0037414c001800d20ad001e2158001000e02fc2488405003e10cc000800720b2384c82984fd0b96020472684170029001e2488559084e12f2001c06b1e6a013c7fa800303123b42001c04f1fea000c829806b1e6a0014000805d20b2016c06b846d091a416c0cd854b02fa48b40538fc31c9a006c90d800702e9016e030804f1fea025c0358f350002031c0be8fc30a3605dc22b802f003e0f0c02d817902260292030c04f1fea017482c800320a60014000905b08e6066c2a5922d014e393400f921b08a6001e3858501000d01760278ff5090601d41dd8e52809f037482c804f01124152027c0050006414c0278e4d24361c3c075805d016e3b4400080611efe)))) (q (q (ReplayFast.packedGroup 6 0x8c00785d900122c0c5ee80251989008e00d800f071e012c027802305d600bc08e4023809e003c0558022807f1c9c019c00f0686172c17d86b9040e165c9778a9c8047014c0078051056e0e3c02580e3009e011400d8023007e05a2011c6d112a6082c011804d00663e2c0ab8ffe80a70e3c0e74051801e172c027c00f0da2003c81a800f0096005c1b286d7008a0e3c00d85e1031a49bc2208115000e1aa4029804f12a607dc0284053801e006c0c6804b071e0472028c0010432307404f8c16809f2aa46bf8c19116e354a025c00f0096006417e93112236009c35c804f0d3a015490b83310a2a1efc032404f801e4c4488d86b90289009e013800e809b0b341618bb0808b01145a3804ba06a003a022c00f166213dc2ec80070a1a2d1201dca87043228e200dc00f0da2006a01cc00f01c6491c988403787ba00741139320806b0bec11691bb0175006e007801b0cde3fdc2ac85db09ed006e007801b0b9e176c022803502be05b201ac15b001d006e00785db003500c62078f81115e07b4207865b26b23c842e585bc805b00d40168030806b00d400487f8806300dc52d8a4d0062005c00786b909e6002c0b08a550b9e295c04e8a4e806f187401a800b0062005c00888eb149a21043e89199149d00d6007803109e6005a018c00f006a175452a85db001600c452b80a1149d00d652780350016296c253803114ae0fcc20c8a4c806b00c452b8a4d001e14342ec8a548063003c2e58a550b9e296c1928a4c805b1aa45264023947a17642e58aa9003a086415b816700010086531868f14c1002e007800b0282041a005c00f00120084512800b146e00bc00a400b804629f40168a4b002a082c005402d94be0074166802314fa0d943a6804d14f5008652f801d059a0dac0188a4b005a28dc3a68020805b19840118a7d0686058c2f085770c5200b417d83430d7a02f419d403180620e0c51b40318cc209941758a5f02c60c6c30f801d059a017c53d8219056e37440a64023806e28dc01a801d0046041c0188a25001e05ac4188811252600860108014806f00dc01ac035002900de0078015004200c4512801d0046041c0b588390f4a20bc40c804b14960dc49828a5e8063002401840358046041c0078637004100c600a8023020e007452f82cd0c26003c2e58a7b0c6e199c4188811252628dc017c20b067500862e58a7a803b007401085cf001d00860078a19005e000c50786b90042285c04e8a10805f176c00ec021142e004c007801d142a0c94507401d8026008450b861b003a287c507802f09e6000a017c021142e1a9c017801114261b5442e87d51dca2842017c36906da28241b98a0a804300bc010800906da282a017c00f09e600ba010c021005e004450986d51422058400984f3000601bc507402f8042009e2ec84f6802728740098107006a2d24595802f16124bdc1e687f70f1a44d459c4013806a00745ae802f16122d2450e81c300722b9c9378b3902764a0c00e8b5d0bb200bc584803915ce287401a8b4916720f9457d83871f9e21644858385075e2cac26482fd027600745ae86b924de103c5a7803100260f4c0138db520323aac70f8f8d0f9a09d401b87830e8a0c82017c01d16ba00bc5954039803a2d7408b8b09167200d45a481c106da00745ae8343072a1e743c6879b02563ff45954035801e13cc50e803915ce00d45848b39027649bc077810700762cac88d83cd030a3e4a026c09b0131011e0088178808b176c0a0404380b20f8a01cc011006a0e0c0608a1c806b00d42798008806b00745ae402f967206445aa80090bb214345a74029868613cc07740038012000c57f81cf0046041c58981c100be12ec251861d1b960f1a001c015001e000c0b08b11020e28345868f0b0d521f440048aff06da157a011c1610029005e0078023002e176463c4017802e30e40c88c7b068e2bcc2c48187179e00960fa801e802f2bcc1c78025179e00a463c801d1902005c63286b7005e31ec5298007004e04ec26487cd0fb245dc277402f98ca15ac0174029804600742ec8c80804b003c01180250ba60632012c5d90047008c01485d5004900a601a8c7f15e600a462382cd14a601cc11d8765107236ba014c1f7003a32040048c3906da2bcc0038c4700520f14529812f00e606f47374029804a172c63d807918fa1b4c00386a9004a17545798c7f059a18dc0144035801230e2019c6d11cb900966238c7915e600245298073001e010c5e7800707a2005c310864b006a1d7c3da8c7d083a0094313849718f60864019906d0471005e01c801680870d0c6238af318f2001c1e88a5300e6010c73391b7009202ea021c3430d7a0bec1678e6280830864002c347000900e62e58c79004a31f401ac56d18ca00be2818006804b19542e780250c5615f4304824f036100960a385cb18f230e463f82cd000e4aac0a1861b0d4e1a24878401798fe30e45e78c7b03462dd400b8023803a320200bcc7f0c3a0b340038bcf071e31ec00b8c470bb231e41e9818b006607dc31a863718fa06c4315811d0045005e63f861d18f62f3c10c87b710621d8411c807314a500460078003800614f403f86fb000610b42798f1d0556197400880db004a1afc00b80fb0f86097c07785cb0291009600182ab002213cc293853d00fe064c3a786d10f861bec0128f6d0072) (ReplayFast.packedGroup 5 0x6c9378e1d04663e2c1188f77004a3e1c15181dd0fe23e541d38e210bc2103c011800d1f3a152c3768f9a804b479412c8376804703ac238803d074e085410c8213031e20ac38e87ab23461bd43d6812d099e06e480684dc803f001400b80270036178400c801324de1fc42208e21086a103c15b800100460094015813b003e085409a81370426063c6ab8d5f0952127438c87ad23460ff41eb909c8057006c01584a3181d00ae00d85e10882004c0128435081e1fc401580390a1a30a201cc4c90d520adc000926f007e136c7fe83cb0256054c0aa80391b3a39a43fa84e909d6268c0ef803b0dda39c201fc61b09921aa400782b700021f4c3e6878d100e1c0c3fb8039036e070c0ab93211b3a39a41e584eb03be00ec33382bd045e27d48048be080770a9c00640398a9e13a4734900720fe24fa015c01b0946308a012c2b7003600942518c02804b04ec00f8d208047005c15b8001000a0064009803b004e003c00d8017056e000400280190026008c10c8ab1064a2aea011c01b002e05ea009c01b0946004a00cc00f0036009c2f08441087610d4207801724de1fc415b8005003214ac7fb86350056004c00e80b1025600940118550804b1fdc3fd878d0e0600943328ffd0c362cca015d077211241fc8058023a5d639b47cc90a901ce00f40ab80a28033006c01385e1088210ec00b926f0fe20adc002801920ee004c00e80b10a9a04ac3fb87fb0f1a1c0c011802595b62c9c5928b1f0276186c3328f830b4a3e8a011cffd166a04cc59940198036009c2f08441087610d4207801724de1fc48448019001e41fc15b900b00024bac7368f9921520a9c0738199074e16940c7885a8033006c01385e1087642d437690b6802f003c1a1803f001e1ae481a80b4800f46dc0248820800b003c35c8023004a00140c38cc314ce2c0c05a85d3002a01cc1a18007006a1c9c1e891b71ccd0016012801b001e00ac1a38373002e001c36b86a9000a2a9c9158a3d155a00e45484005801e00ac00386a906e6005c36b83470032009400d800500262b7c5a38b45166200e601c82f70ad61ad426481f710760c643ea92a4800b00ac00c8025001e001460b80411af500160158009001e10d4003926f003200140038c090032143460c403989924734041880905ea1f543e74005868e001410c8d5302760f4c7c9402b801e006415b80230055006600786d10046006400781911606006c2e980390296446c024811d12a500e6011800f03222c0c20d80250ba600540398bdd007246dc70e813b196d00660078191003200be08a9161223500ae5818bdd198a08640154025801e172c055800f0da2)) (q (ReplayFast.packedGroup 3 0x240058049003616542bb801182da03542ac892880170c64007800109e6002435c93110e3649bc00d81f7236e1ca400e800b00220bac091804300610046007800109e61ae4937800926221c6c8db872900160044475802d003a07dc00d820b062606143b687910602011c0098365002e2ad416692e8802f0f3c8028f4302fa3f52009c02114d100362db83ed1fed000600786d1001e40d40004005805e003a000c01f000a005c013800f0036178400c801324de1fc42208435081e0adc0008f931f2a3874075823304623e2c7bb80251f0e0234151907f2506152c7cd800d0dda3e742d2885f03722a1a006c2b70002) (q (ReplayFast.packedGroup 2 0xc02a8001001e13cc02486b900360cc42fa81310b2e3f8c2f08015001a16bc276816c8007000400784f30012006c88d811d0002003c27980090d72446c38d800b009200149378953000600dc005800f0d72004c08d800109e6172c06980090092006c198849f00ce0042009c00f000213cc35c85cb01a6) (ReplayFast.packedGroup 1 0xf000200a400187270002003c2798003000e0bec35c8033016a005401a82ab05a205b42ac8ff7030202a42da40038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34393 : (runProg 6 (evenMask 217) (s34393,get4 s34393 0) p34393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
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
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h95 h106 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,Z7437,(R u1 Z4 1)⟩,⟨Z887,Z4716,Z887,Z887⟩,⟨Z1794,(R Z5469 u106 106),Z1794,Z1794⟩,⟨Z2758,Z6732,Z2758,Z2758⟩⟩,⟨⟨(R Z190 u84 84),(R Z3992 u76 76),Z7677,(R Z190 u84 84)⟩,⟨Z1105,(R Z4847 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5570,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),Z6871,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4242,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5117 u84 84) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨Z3333,Z7046,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z655 14),Z4484,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u95 Z1591 95),Z5235,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u121 Z2548 121),Z5845,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z7221,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,Z7480,(R u65 Z25 65)⟩,⟨Z942,(R Z4769 u76 76),Z942,Z942⟩,⟨(R u108 Z1846 108),Z5495,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6757,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4031 u76 76),(R Z7743 u28 28),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u7 Z1139 7),(R Z4879 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u38 Z2042 38),Z5594,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u121 Z2963 121),Z6901,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4346,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5149 u84 84) u106 106),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2345 u125 125),(R (R Z5756 u106 106) u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z7075,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R Z4566 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R Z5273 u106 106),Z1649,Z1649⟩,⟨Z2625,Z6007,Z2625,Z2625⟩,⟨Z3617,Z7267,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,Z7552,(R u1 Z43 1)⟩,⟨Z1028,(R Z4808 u76 76),Z1028,Z1028⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5522 u106 106),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2849 u63 63),Z6788,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4152 u84 84) u106 106),Z7834,(R u71 Z319 71)⟩,⟨Z1191,(R Z4899 u76 76),Z1191,Z1191⟩,⟨(R Z2080 u102 102),Z5630,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6933,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z514,(R Z4386 u107 107),Z514,Z514⟩,⟨(R u90 Z1421 90),(R Z5169 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 Z2435 127),(R Z5781 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3454,Z7122,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z774 14),(R Z4604 u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1703 65),Z5307,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6311 u28 28),Z2655,Z2655⟩,⟨Z3675,Z7320,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7607,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,(R (R Z4828 u76 76) u106 106),Z1074,Z1074⟩,⟨(R u38 Z1930 38),(R Z5549 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2878,Z6832,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),Z4202,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5096 u84 84),Z1222,Z1222⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5666 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),(R Z6993 u28 28),(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z599,(R Z4434 u107 107),Z599,Z599⟩,⟨(R u95 Z1487 95),Z5210,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u108 Z2493 108),(R Z5809 u107 107),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3510,Z7174,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z827 1),Z4662,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u102 102),Z5438,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6539 u28 28),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3733,Z7378,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R Z7447 u28 28),(R u1 Z12 1)⟩,⟨(R u90 Z907 90),(R (R Z4754 u76 76) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1815 u107 107),(R Z5474 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2767 u125 125),Z6737,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4002 u76 76),(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z4864 u76 76) u106 106),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5575,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),Z6886,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,Z4314,Z387,Z387⟩,⟨(R u90 Z1316 90),(R Z5124 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2319 u46 46),Z5694,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,Z7053,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z663 14),Z4494,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5242,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2560,Z5855,Z2560,Z2560⟩,⟨Z3578,Z7232,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z7495,(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z4777 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1850 116),Z5500,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2803 126),Z6764,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4038 u76 76),(R Z7749 u28 28),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1158 71),(R Z4884 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2050,(R Z5609 u106 106),Z2050,Z2050⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,Z4353,Z436,Z436⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5153 u84 84) u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z5762 u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),(R Z4580 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5282 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z6053,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,Z7282,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7572,(R u65 Z63 65)⟩,⟨Z1044,(R Z4813 u76 76),Z1044,Z1044⟩,⟨(R u38 Z1879 38),Z5526,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2853 127),(R Z6796 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4162 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R Z5061 u84 84),Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z5636,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6940,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4396,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5175 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2454,(R Z5790 u107 107),Z2454,Z2454⟩,⟨Z3472,(R Z7134 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z804,(R Z4614 u107 107),Z804,Z804⟩,⟨(R u38 Z1718 38),Z5419,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u116 Z2693 116),Z6327,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3691,Z7337,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z7637,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1078,(R Z4832 u76 76),Z1078,Z1078⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5555 u107 107),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6841 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4216 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5100 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,(R Z5670 u106 106),Z2207,Z2207⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7009,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z611,Z4451,Z611,Z611⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5219,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3519,Z7182,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),Z4680,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5445 u107 107),Z1765,Z1765⟩,⟨Z2719,Z6653,Z2719,Z2719⟩,⟨Z3739,Z7398,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7461,(R u1 Z16 1)⟩,⟨Z917,(R (R (R Z4759 u76 76) u84 84) u107 107),Z917,Z917⟩,⟨Z1819,(R Z5479 u107 107),Z1819,Z1819⟩,⟨Z2772,Z6742,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4016 u76 76) u107 107),Z7712,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4869 u76 76) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z5582,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z6890,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4330 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5130 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2323,Z5699,Z2323,Z2323⟩,⟨Z3355,(R Z7058 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4506,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z5249 u107 107),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨Z2585,Z5863,Z2585,Z2585⟩,⟨Z3593,Z7242,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,Z7517,(R u65 Z33 65)⟩,⟨Z973,(R Z4781 u76 76),Z973,Z973⟩,⟨(R u116 Z1856 116),Z5506,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2816 126),Z6773,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4130 u84 84),(R Z7756 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R Z4889 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2064,(R Z5614 u106 106),Z2064,Z2064⟩,⟨(R u57 Z3022 57),Z6918,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z4358,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R u95 Z1373 95),(R (R Z5158 u84 84) u107 107),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2408,(R Z5768 u106 106),Z2408,Z2408⟩,⟨Z3437,Z7090,Z3437,Z3437⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4590 u107 107),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u1 Z1675 1),Z5295,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2642 116),Z6175,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,Z7296,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7587,(R u65 Z67 65)⟩,⟨Z1056,(R Z4818 u76 76),Z1056,Z1056⟩,⟨Z1914,Z5530,Z1914,Z1914⟩,⟨(R u127 Z2859 127),Z6811,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4176 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1202,(R Z5069 u84 84),Z1202,Z1202⟩,⟨(R u57 Z2095 57),Z5641,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6961 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z545 u107 107),Z4406,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1464,(R Z5181 u84 84),Z1464,Z1464⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5794 u107 107),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3498,Z7153,Z3498,Z3498⟩⟩,⟨⟨(R Z808 u78 78),Z4640,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1726,Z5425,Z1726,Z1726⟩,⟨(R u116 Z2698 116),Z6405,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3710,Z7347,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z160,Z3927,(R Z7647 u28 28),Z160⟩,⟨Z1084,(R (R Z4839 u76 76) u106 106),Z1084,Z1084⟩,⟨(R u7 Z1984 7),Z5560,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2911 116),(R Z6847 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4226,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1233 u84 84),(R Z5107 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2213 u44 44),(R Z5675 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩,⟨⟨Z644,(R Z4473 u106 106),Z644,Z644⟩,⟨(R u95 Z1580 95),(R Z5225 u106 106),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u57 Z2516 57),Z5826,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3525,Z7199,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),Z4695,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z5449,Z1771,Z1771⟩,⟨Z2740,Z6719,Z2740,Z2740⟩,⟨Z3756,Z7405,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7469,(R u65 Z20 65)⟩,⟨Z926,(R (R Z4763 u76 76) u84 84),Z926,Z926⟩,⟨(R (R Z1839 u44 44) u52 52),Z5489,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u62 Z2781 62),Z6751,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z247,(R Z4024 u76 76),Z7720,Z247⟩,⟨(R Z1128 u94 94),(R (R Z4873 u76 76) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z2031 38),Z5590,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4338,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5134 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2334,Z5705,Z2334,Z2334⟩,⟨Z3384,Z7068,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4558 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5268 u106 106) u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u116 Z2599 116),Z5957,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3613,(R Z7252 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7525 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4803 u76 76) u106 106),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 Z1860 116),Z5514,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2828,(R Z6783 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),(R Z4142 u84 84),Z7798,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z4894 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,(R Z5619 u107 107),Z2076,Z2076⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6922 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z500,Z4374,Z500,Z500⟩,⟨(R u95 Z1384 95),(R (R Z5162 u84 84) u107 107),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2426 u63 63),(R Z5772 u106 106),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3446,Z7101,Z3446,Z3446⟩⟩,⟨⟨Z765,(R Z4598 u107 107),Z765,Z765⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),(R Z6255 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3658,Z7308,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7592 u28 28),(R u65 Z71 65)⟩,⟨Z1067,(R Z4822 u76 76),Z1067,Z1067⟩,⟨(R Z1922 u102 102),(R Z5545 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2866 127),Z6821,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4184 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,(R Z5090 u84 84),Z1207,Z1207⟩,⟨(R (R Z2131 u106 106) u107 107),Z5650,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 Z3181 62),Z6976,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z557,Z4414,Z557,Z557⟩,⟨Z1472,(R Z5187 u84 84),Z1472,Z1472⟩,⟨(R u108 Z2485 108),(R Z5803 u107 107),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z4654,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5431,Z1741,Z1741⟩,⟨(R u116 Z2706 116),(R Z6455 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3716,(R Z7359 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3978 u76 76) u84 84),Z7667,Z164⟩,⟨Z1100,(R Z4843 u76 76),Z1100,Z1100⟩,⟨(R u7 Z1992 7),Z5566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,Z6862,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),Z4235,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1251 57),(R Z5111 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),Z5681,(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,⟨Z3322,Z7038,Z3322,Z3322⟩⟩,⟨⟨(R Z650 u78 78),(R Z4478 u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5230,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u121 Z2541 121),Z5835,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7209,Z3534,Z3534⟩⟩,⟨⟨Z868,Z4702,Z868,Z868⟩,⟨Z1787,(R (R Z5464 u106 106) u107 107),Z1787,Z1787⟩,⟨Z2748,Z6724,Z2748,Z2748⟩,⟨Z3760,Z7417,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z7438,(R u1 Z5 1)⟩,⟨(R Z888 u26 26),Z4722,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1797,(R Z5470 u106 106),Z1797,Z1797⟩,⟨Z2761,Z6733,Z2761,Z2761⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3994 u76 76),(R Z7689 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1108,(R (R Z4861 u76 76) u106 106),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5572,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z6873,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4244,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z5120 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z5689,Z2310,Z2310⟩,⟨Z3335,Z7047,Z3335,Z3335⟩⟩,⟨⟨(R u14 Z657 14),Z4486,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5237 u106 106),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u121 Z2550 121),Z5848,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z7222,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,Z7490,(R u65 Z26 65)⟩,⟨Z943,(R Z4771 u76 76),Z943,Z943⟩,⟨(R u116 Z1847 116),Z5496,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2790 62),Z6758,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z285,(R Z4032 u76 76),(R Z7745 u28 28),Z285⟩,⟨(R u7 Z1141 7),(R Z4880 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u38 Z2044 38),Z5595,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6903,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4348,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5150 u84 84) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2346 u125 125),(R (R Z5757 u106 106) u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3401,Z7076,Z3401,Z3401⟩⟩,⟨⟨(R u71 Z733 71),(R Z4568 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5274 u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2629,Z6029,Z2629,Z2629⟩,⟨Z3618,Z7273,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,Z7556,(R u1 Z44 1)⟩,⟨Z1032,(R Z4809 u76 76),Z1032,Z1032⟩,⟨Z1871,(R Z5523 u107 107),Z1871,Z1871⟩,⟨(R Z2850 u63 63),Z6790,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4154 u84 84) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R Z4901 u76 76),Z1193,Z1193⟩,⟨Z2081,Z5632,Z2081,Z2081⟩,⟨(R u121 Z3059 121),Z6934,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R Z4388 u107 107),Z515,Z515⟩,⟨(R u90 Z1424 90),(R Z5170 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 Z2437 127),(R Z5783 u106 106),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3455,(R Z7129 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z777,(R Z4608 u107 107),Z777,Z777⟩,⟨(R u65 Z1704 65),Z5308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6319,Z2658,Z2658⟩,⟨Z3677,(R Z7322 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,Z7613,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,(R (R Z4829 u76 76) u107 107),Z1075,Z1075⟩,⟨(R u38 Z1931 38),(R Z5551 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2888,Z6833,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),Z4206,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5097 u84 84),Z1223,Z1223⟩,⟨Z2200,(R Z5667 u106 106),Z2200,Z2200⟩,⟨(R u126 Z3207 126),(R Z6995 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u14 Z602 14),Z4442,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5212 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2495,(R Z5811 u107 107),Z2495,Z2495⟩,⟨Z3512,Z7175,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z830 1),Z4666,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1762 u106 106),Z5439,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6545 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3735,Z7383,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R Z7448 u28 28),(R u1 Z13 1)⟩,⟨(R u90 Z908 90),(R (R Z4755 u76 76) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1816 u107 107),(R Z5476 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2769 u125 125),(R Z6738 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4010 u76 76) u106 106),(R Z7694 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R (R Z4865 u76 76) u106 106),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z5577,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),(R Z5125 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2320 u46 46),Z5695,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,Z7054,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z664 14),Z4495,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5244,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2581 u52 52),Z5857,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3579,(R Z7238 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,Z7506,(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z4778 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5501,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u126 Z2807 126),Z6765,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4042 u76 76),(R Z7751 u28 28),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1161 71),(R Z4885 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z5610 u106 106),Z2055,Z2055⟩,⟨Z3018,Z6909,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4354,Z440,Z440⟩,⟨(R Z1367 u31 31),(R (R Z5154 u84 84) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2401,(R Z5764 u106 106),Z2401,Z2401⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),(R Z4581 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R Z5283 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2635 u52 52),Z6103,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,Z7293,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R Z7578 u28 28),(R u65 Z64 65)⟩,⟨Z1046,(R Z4814 u76 76),Z1046,Z1046⟩,⟨Z1897,Z5527,Z1897,Z1897⟩,⟨Z2854,Z6800,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z325 71),(R Z4168 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,(R (R Z5063 u84 84) u106 106),Z1198,Z1198⟩,⟨(R u57 Z2089 57),Z5638,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6949 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4400,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1447,(R Z5176 u84 84),Z1447,Z1447⟩,⟨Z2463,(R Z5791 u107 107),Z2463,Z2463⟩,⟨Z3489,Z7145,Z3489,Z3489⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4616 u107 107),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1720,(R Z5421 u106 106),Z1720,Z1720⟩,⟨(R u116 Z2694 116),Z6329,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3696,Z7338,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3895 u76 76),Z7642,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z4834 u76 76),Z1079,Z1079⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5556 u107 107),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u116 Z2905 116),(R Z6842 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4218 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),(R Z5103 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2209,(R Z5672 u107 107),Z2209,Z2209⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7010,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z615,Z4454,Z615,Z615⟩,⟨(R u62 Z1515 62),Z5220,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2509 57),Z5823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z7192 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),Z4684,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z5446,Z1767,Z1767⟩,⟨Z2729,Z6655,Z2729,Z2729⟩,⟨Z3750,Z7400,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7462,(R u1 Z17 1)⟩,⟨Z919,(R (R Z4760 u76 76) u84 84),Z919,Z919⟩,⟨Z1822,Z5484,Z1822,Z1822⟩,⟨(R u62 Z2774 62),Z6743,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4018 u76 76),Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z4870 u76 76) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z5584,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z6891 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4332 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5131 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2325,Z5700,Z2325,Z2325⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4508,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5250,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2586 u52 52),Z5864,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3594,(R Z7249 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,Z7519,(R u65 Z34 65)⟩,⟨Z976,(R Z4782 u76 76),Z976,Z976⟩,⟨Z1857,Z5509,Z1857,Z1857⟩,⟨(R Z2821 u102 102),Z6779,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4132 u84 84),(R Z7758 u28 28),(R u7 Z309 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4890 u76 76),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2073,(R Z5615 u106 106),Z2073,Z2073⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4360,Z493,Z493⟩,⟨Z1375,(R (R Z5159 u84 84) u107 107),Z1375,Z1375⟩,⟨Z2414,(R Z5769 u106 106),Z2414,Z2414⟩,⟨Z3439,Z7096,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z749 71),(R Z4592 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2643 116),(R Z6195 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,(R Z7297 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7589 u28 28),(R u65 Z68 65)⟩,⟨Z1058,(R Z4819 u76 76),Z1058,Z1058⟩,⟨(R Z1919 u102 102),(R (R Z5542 u106 106) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2860 127),Z6812,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4178 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R Z5070 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2099 57),Z5645,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6965,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z547,Z4408,Z547,Z547⟩,⟨(R Z1469 u31 31),(R Z5183 u84 84),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u108 Z2481 108),(R Z5797 u107 107),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3500,Z7155,Z3500,Z3500⟩⟩,⟨⟨(R Z809 u76 76),Z4644,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u38 Z1729 38),Z5426,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 Z2700 116),Z6407,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3712,Z7350,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z161,(R Z3939 u107 107),(R Z7649 u28 28),Z161⟩,⟨Z1088,(R (R Z4840 u76 76) u107 107),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5562,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6856,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z361 71),Z4228,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1234 u84 84),(R Z5108 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u108 Z2285 108),(R Z5676 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩,⟨⟨(R Z646 u78 78),(R Z4474 u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5227,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u57 Z2518 57),Z5828,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7203,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),Z4698,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z5450,Z1773,Z1773⟩,⟨Z2741,Z6720,Z2741,Z2741⟩,⟨Z3757,Z7412,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,Z7474,(R u65 Z21 65)⟩,⟨Z935,(R (R Z4764 u76 76) u84 84),Z935,Z935⟩,⟨(R (R Z1843 u44 44) u52 52),Z5490,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u62 Z2783 62),Z6753,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4026 u76 76),Z7722,(R u38 Z263 38)⟩,⟨Z1129,(R (R Z4874 u76 76) u107 107),Z1129,Z1129⟩,⟨Z2036,Z5591,Z2036,Z2036⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4340,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5135 u84 84),Z1341,Z1341⟩,⟨Z2336,(R (R Z5753 u106 106) u107 107),Z2336,Z2336⟩,⟨Z3385,Z7069,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4560 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1637 95),(R Z5269 u106 106),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u116 Z2602 116),Z5959,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3614,(R Z7254 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R Z7526 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4804 u76 76) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5515,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2831,Z6785,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z316 7),(R Z4143 u84 84),Z7818,(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4895 u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2077 u102 102),(R Z5621 u107 107),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3046 121),Z6925,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,Z4376,Z503,Z503⟩,⟨(R u95 Z1385 95),(R (R Z5163 u84 84) u107 107),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R Z2427 u63 63),(R Z5775 u106 106),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3449,Z7102,Z3449,Z3449⟩⟩,⟨⟨Z768,(R Z4600 u107 107),Z768,Z768⟩,⟨(R u65 Z1698 65),Z5303,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),Z6269,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3670,Z7309,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7594 u28 28),Z88⟩,⟨Z1070,(R Z4823 u76 76),Z1070,Z1070⟩,⟨Z1923,(R Z5546 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2868 127),Z6823,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4194,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z5092 u84 84) u106 106),Z1210,Z1210⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5663 u106 106) u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 Z3183 62),Z6977,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4416,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1473 u31 31),(R Z5188 u84 84),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u108 Z2487 108),(R Z5805 u107 107),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3506,Z7164,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),Z4655,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,(R Z5433 u106 106),Z1754,Z1754⟩,⟨(R u116 Z2709 116),(R Z6493 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3718,Z7371,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z166,(R Z3982 u76 76),Z7668,Z166⟩,⟨Z1101,(R Z4844 u76 76),Z1101,Z1101⟩,⟨(R u7 Z1993 7),Z5567,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2923 116),Z6863,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4236,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5112 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),Z5682,(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,⟨Z3326,Z7040,Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z4480 u107 107),Z651,Z651⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5231,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u121 Z2542 121),Z5838,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7210,Z3545,Z3545⟩⟩,⟨⟨Z877,Z4703,Z877,Z877⟩,⟨Z1788,(R Z5466 u106 106),Z1788,Z1788⟩,⟨Z2749,Z6725,Z2749,Z2749⟩,⟨Z3761,Z7427,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R Z7445 u28 28),(R u1 Z6 1)⟩,⟨(R u90 Z895 90),Z4724,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1813 u107 107),(R Z5471 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,Z6734,Z2764,Z2764⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3996 u76 76),(R Z7690 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1109,(R (R Z4862 u76 76) u106 106),Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z5573,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4246,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z5121 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),Z5690,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,Z7048,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z658 14),Z4488,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5240,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2551 121),Z5850,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R Z7491 u28 28),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z4772 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5497,Z1848,Z1848⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6759,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4034 u76 76),(R Z7747 u28 28),(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),(R Z4881 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u38 Z2046 38),Z5596,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6905,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5151 u84 84) u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2347 u125 125),(R (R Z5758 u106 106) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7077,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4571 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5275 u106 106),Z1659,Z1659⟩,⟨Z2632,Z6031,Z2632,Z2632⟩,⟨Z3619,Z7278,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,Z7567,(R u1 Z45 1)⟩,⟨Z1038,(R Z4810 u76 76),Z1038,Z1038⟩,⟨(R u38 Z1873 38),Z5524,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2851 u63 63),Z6794,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4155 u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,(R Z5058 u84 84),Z1194,Z1194⟩,⟨(R Z2082 u102 102),Z5633,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3071,(R Z6936 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z518,Z4392,Z518,Z518⟩,⟨Z1427,(R Z5172 u84 84),Z1427,Z1427⟩,⟨(R u127 Z2441 127),(R Z5784 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3456,(R Z7131 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z783,(R Z4610 u107 107),Z783,Z783⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨Z2659,Z6323,Z2659,Z2659⟩,⟨Z3679,Z7326,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R Z7633 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z4830 u76 76),Z1076,Z1076⟩,⟨(R u38 Z1937 38),(R Z5552 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6834,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4208,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R Z5098 u84 84),Z1224,Z1224⟩,⟨Z2204,(R Z5668 u106 106),Z2204,Z2204⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z6996 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z605 14),Z4446,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u62 Z1504 62),Z5214,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 Z2498 108),(R Z5812 u107 107),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3515,Z7177,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z840 65),Z4668,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5441,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6547 u28 28),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3737,Z7385,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R Z7450 u28 28),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),(R (R Z4756 u76 76) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1817 u107 107),(R Z5477 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2770 u125 125),Z6740,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4012 u76 76) u106 106),Z7705,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z4866 u76 76) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z5579,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),Z6888,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4318,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 Z1322 90),(R (R Z5128 u84 84) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2321,Z5696,Z2321,Z2321⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4500,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u95 Z1600 95),Z5245,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2582 u52 52),Z5858,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3589,Z7240,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R Z7512 u28 28),(R u65 Z31 65)⟩,⟨Z969,(R Z4779 u76 76),Z969,Z969⟩,⟨(R u116 Z1854 116),Z5503,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2809 126),Z6767,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4044 u76 76),(R Z7753 u28 28),(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4886 u76 76),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2061,(R Z5611 u106 106),Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z6911,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z444,Z4355,Z444,Z444⟩,⟨Z1369,(R (R Z5155 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2402,(R Z5765 u106 106),Z2402,Z2402⟩,⟨Z3430,Z7088,Z3430,Z3430⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4582 u106 106),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u1 Z1672 1),Z5289,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),Z6149,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3645,Z7294,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7581,(R u65 Z65 65)⟩,⟨Z1049,(R (R Z4816 u76 76) u106 106),Z1049,Z1049⟩,⟨Z1909,Z5528,Z1909,Z1909⟩,⟨Z2855,(R Z6808 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z326 71),(R Z4171 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,(R (R Z5064 u84 84) u107 107),Z1200,Z1200⟩,⟨(R u57 Z2091 57),Z5639,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6951,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4403,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1453,(R Z5179 u84 84),Z1453,Z1453⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5792 u107 107),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3491,Z7147,Z3491,Z3491⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4631,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u38 Z1723 38),(R Z5422 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2695 116),Z6331,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3707,(R Z7343 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R Z3903 u84 84),(R Z7644 u28 28),Z141⟩,⟨Z1080,(R Z4835 u76 76),Z1080,Z1080⟩,⟨Z1977,(R Z5557 u107 107),Z1977,Z1977⟩,⟨Z2907,(R Z6843 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z342 7),(R Z4220 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R (R Z5105 u84 84) u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2210 u44 44),(R Z5673 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7011,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z618,Z4458,Z618,Z618⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5222,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u57 Z2512 57),Z5824,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7195,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z5447,Z1768,Z1768⟩,⟨Z2735,Z6713,Z2735,Z2735⟩,⟨Z3753,(R Z7401 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,Z7463,(R u1 Z18 1)⟩,⟨Z922,(R (R Z4761 u76 76) u84 84),Z922,Z922⟩,⟨Z1825,Z5486,Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z6745,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4020 u76 76),Z7717,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4871 u76 76) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5588 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),Z6893,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z410,(R Z4334 u107 107),Z410,Z410⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5132 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2330,Z5702,Z2330,Z2330⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z4554 u106 106) u107 107),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5254,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u116 Z2589 116),Z5866,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3595,(R Z7250 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7523 u28 28),Z35⟩,⟨Z982,(R Z4799 u76 76),Z982,Z982⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5511 u106 106),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2825,Z6780,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R Z4136 u84 84),(R Z7760 u28 28),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R Z4891 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R Z5617 u107 107),Z2074,Z2074⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z496,Z4362,Z496,Z496⟩,⟨(R u95 Z1378 95),(R (R Z5160 u84 84) u107 107),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2423,(R Z5770 u106 106),Z2423,Z2423⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4594 u107 107),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1692 65),Z5299,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),Z6203,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3653,Z7300,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R Z7590 u28 28),(R u65 Z69 65)⟩,⟨Z1062,(R Z4820 u76 76),Z1062,Z1062⟩,⟨(R Z1920 u102 102),(R Z5543 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2862 127),Z6813,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4180 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R Z5071 u84 84),Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z5647,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z548,Z4410,Z548,Z548⟩,⟨(R Z1470 u31 31),(R Z5184 u84 84),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2482,(R Z5800 u107 107),Z2482,Z2482⟩,⟨Z3501,Z7158,Z3501,Z3501⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4650,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u38 Z1731 38),Z5427,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u116 Z2703 116),(R Z6409 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3713,(R Z7354 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z162,Z3947,Z7661,Z162⟩,⟨Z1090,(R Z4841 u76 76),Z1090,Z1090⟩,⟨(R u7 Z1987 7),Z5563,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2916 116),Z6857,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4232,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z5109 u84 84),Z1235,Z1235⟩,⟨(R u108 (R (R Z2289 u106 106) u107 107) 108),(R Z5677 u107 107),(R u108 (R (R Z2289 u106 106) u107 107) 108),(R u108 (R (R Z2289 u106 106) u107 107) 108)⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨(R Z647 u78 78),(R Z4475 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u95 Z1584 95),Z5228,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u121 Z2535 121),Z5830,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z7204,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),Z4699,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1777,Z5451,Z1777,Z1777⟩,⟨Z2743,(R Z6721 u28 28),Z2743,Z2743⟩,⟨Z3758,(R Z7413 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7476,(R u65 Z22 65)⟩,⟨Z938,(R (R Z4765 u76 76) u84 84),Z938,Z938⟩,⟨(R (R Z1844 u44 44) u52 52),Z5491,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z6754 u28 28),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R Z4028 u76 76),(R Z7741 u28 28),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u7 Z1132 7),(R Z4876 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z5592,Z2038,Z2038⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4342,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R Z5136 u84 84),Z1355,Z1355⟩,⟨(R Z2342 u125 125),(R (R Z5754 u106 106) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z7070,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4562 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1638 95),(R Z5270 u106 106),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2611 u122 122),(R Z5991 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3615,(R Z7256 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R Z7530 u28 28),(R u1 Z39 1)⟩,⟨Z1023,(R Z4806 u76 76),Z1023,Z1023⟩,⟨(R u108 Z1862 108),Z5518,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2832,Z6786,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z317 7),(R Z4144 u84 84),Z7820,(R u7 Z317 7)⟩,⟨Z1182,(R Z4896 u76 76),Z1182,Z1182⟩,⟨(R Z2078 u102 102),(R Z5623 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z506,(R Z4381 u106 106),Z506,Z506⟩,⟨(R u95 Z1386 95),(R Z5166 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u127 Z2430 127),(R Z5777 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3451,Z7112,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z770 14),(R Z4602 u107 107),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1700 65),Z5304,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2648 116),Z6271,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3671,(R Z7310 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R Z7596 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R Z4824 u76 76),Z1072,Z1072⟩,⟨(R u38 Z1925 38),(R Z5547 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2869 127),(R Z6829 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨Z1212,(R (R Z5093 u84 84) u107 107),Z1212,Z1212⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5664 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 Z3190 62),(R Z6982 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4422,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u95 Z1484 95),(R Z5190 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2489,(R Z5807 u107 107),Z2489,Z2489⟩,⟨Z3508,Z7166,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z823 1),Z4658,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5436,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u116 Z2713 116),(R Z6495 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3719,Z7372,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3984 u76 76),Z7673,(R (R Z188 u76 76) u84 84)⟩,⟨Z1102,(R Z4845 u76 76),Z1102,Z1102⟩,⟨(R u7 Z1995 7),Z5568,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2928 u128 128),Z6864,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4238,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5113 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5683,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3327,Z7042,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z653 14),Z4481,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5232,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u121 Z2544 121),Z5841,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,Z7216,Z3546,Z3546⟩⟩,⟨⟨Z880,Z4712,Z880,Z880⟩,⟨Z1790,(R Z5467 u106 106),Z1790,Z1790⟩,⟨Z2755,Z6726,Z2755,Z2755⟩,⟨Z3762,Z7428,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7446 u28 28),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),(R (R Z4751 u76 76) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1814,(R Z5473 u107 107),Z1814,Z1814⟩,⟨(R Z2766 u125 125),Z6735,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z194,(R Z3998 u76 76),(R Z7691 u28 28),Z194⟩,⟨Z1112,(R (R Z4863 u76 76) u106 106),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z5574,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,Z4248,Z386,Z386⟩,⟨(R u121 Z1280 121),(R Z5123 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),Z5693,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,Z7050,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z660 14),Z4492,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5241,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2556,Z5853,Z2556,Z2556⟩,⟨Z3575,(R Z7228 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7494,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z4775 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1849 108),Z5499,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z2800 126),Z6761,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4036 u76 76),(R Z7748 u28 28),(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1148 7),(R Z4883 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R (R Z5608 u106 106) u107 107),Z2047,Z2047⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6906,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R (R Z5152 u84 84) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),(R (R Z5759 u106 106) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7079,Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4576 u106 106),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1663 1),(R Z5277 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z6035,Z2633,Z2633⟩,⟨Z3620,Z7280,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7568 u28 28),(R u65 Z62 65)⟩,⟨Z1041,(R Z4811 u76 76),Z1041,Z1041⟩,⟨(R u38 Z1876 38),Z5525,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2852,Z6795,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4156 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R Z5059 u84 84),Z1195,Z1195⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6939,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z519,Z4394,Z519,Z519⟩,⟨(R u90 Z1433 90),(R Z5173 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2449 u107 107),(R Z5786 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,(R Z7132 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z794,(R Z4612 u107 107),Z794,Z794⟩,⟨(R u38 Z1713 38),Z5418,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2665,Z6325,Z2665,Z2665⟩,⟨Z3689,Z7332,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,Z7636,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z4831 u76 76),Z1077,Z1077⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5553 u107 107),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6840 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4214 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R Z5099 u84 84),Z1228,Z1228⟩,⟨Z2206,(R Z5669 u106 106),Z2206,Z2206⟩,⟨(R u127 Z3254 127),(R Z6998 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u14 Z609 14),Z4450,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u62 Z1509 62),Z5218,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2504 u128 128),(R Z5814 u107 107),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3517,(R Z7178 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z843 65),Z4675,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5444 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6551 u28 28),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3738,Z7387,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R Z7452 u28 28),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4758 u76 76) u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R Z5478 u107 107),Z1818,Z1818⟩,⟨(R Z2771 u125 125),Z6741,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4014 u76 76) u107 107),Z7706,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z4868 u76 76) u107 107),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z5581,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4322,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u90 Z1328 90),(R (R Z5129 u84 84) u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2322,Z5698,Z2322,Z2322⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4504,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1606,(R Z5248 u106 106),Z1606,Z1606⟩,⟨(R Z2584 u52 52),Z5860,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3591,Z7241,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7516,(R u65 Z32 65)⟩,⟨Z971,(R Z4780 u76 76),Z971,Z971⟩,⟨(R u108 Z1855 108),Z5504,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2813 126),(R Z6769 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4124 u84 84),(R Z7754 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z4887 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2062,(R Z5613 u106 106),Z2062,Z2062⟩,⟨(R u57 Z3021 57),Z6912,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4356,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u95 Z1372 95),(R (R Z5157 u84 84) u107 107),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2406,(R Z5766 u106 106),Z2406,Z2406⟩,⟨Z3433,Z7089,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z746 71),(R Z4584 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),Z5290,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2640 116),Z6151,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7582,(R u65 Z66 65)⟩,⟨Z1053,(R (R Z4817 u76 76) u107 107),Z1053,Z1053⟩,⟨Z1911,Z5529,Z1911,Z1911⟩,⟨(R u127 Z2856 127),Z6810,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4172 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1201,(R Z5068 u84 84),Z1201,Z1201⟩,⟨(R u57 Z2093 57),Z5640,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6953,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4404,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1455,(R Z5180 u84 84),Z1455,Z1455⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5793 u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3495,Z7149,Z3495,Z3495⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4636,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u38 Z1724 38),Z5424,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2697 116),Z6347,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3708,Z7346,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z159,Z3918,(R Z7646 u28 28),Z159⟩,⟨Z1082,(R Z4836 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5559,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2910 116),(R Z6845 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4224,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,(R (R Z5106 u84 84) u107 107),Z1232,Z1232⟩,⟨(R Z2212 u44 44),(R Z5674 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7017,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,Z4462,Z625,Z625⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5223,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u57 Z2515 57),Z5825,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,Z7196,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),Z4688,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨Z2738,Z6717,Z2738,Z2738⟩,⟨Z3754,Z7404,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,Z7468,(R u65 Z19 65)⟩,⟨Z924,(R (R Z4762 u76 76) u84 84),Z924,Z924⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6747,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4022 u76 76),Z7718,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z4872 u76 76) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R Z5589 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4336 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5133 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2332,Z5703,Z2332,Z2332⟩,⟨Z3382,Z7063,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4556 u106 106) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5255,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u116 Z2590 116),Z5869,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3596,(R Z7251 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R Z7524 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4801 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z1859 108),Z5513,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2826,Z6782,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),(R Z4138 u84 84),(R Z7762 u28 28),(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4892 u76 76),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2075,(R Z5618 u107 107),Z2075,Z2075⟩,⟨(R u57 Z3034 57),Z6921,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨(R u95 Z1379 95),(R (R Z5161 u84 84) u107 107),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2425 u63 63),(R Z5771 u106 106),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3445,Z7100,Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4596 u107 107),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5300,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2645 116),Z6209,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3656,Z7301,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨Z1064,(R Z4821 u76 76),Z1064,Z1064⟩,⟨(R Z1921 u102 102),(R Z5544 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u127 Z2865 127),Z6818,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4182 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R Z5088 u84 84),Z1206,Z1206⟩,⟨(R u121 Z2128 121),Z5648,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6974,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z551,Z4412,Z551,Z551⟩,⟨(R Z1471 u31 31),(R Z5185 u84 84),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2484,(R Z5802 u107 107),Z2484,Z2484⟩,⟨Z3503,Z7160,Z3503,Z3503⟩⟩,⟨⟨Z811,Z4652,Z811,Z811⟩,⟨Z1732,Z5429,Z1732,Z1732⟩,⟨(R u116 Z2704 116),(R Z6411 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3715,(R Z7356 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,Z3955,Z7662,Z163⟩,⟨Z1098,(R Z4842 u76 76),Z1098,Z1098⟩,⟨(R u7 Z1990 7),Z5564,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2917 116),Z6858,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4234,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5110 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),Z5680,(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108)⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨(R Z649 u78 78),(R Z4476 u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u95 Z1585 95),Z5229,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u121 Z2538 121),Z5833,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z7205 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z864,Z4700,Z864,Z864⟩,⟨Z1779,Z5452,Z1779,Z1779⟩,⟨Z2744,Z6723,Z2744,Z2744⟩,⟨Z3759,Z7416,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,Z7478,(R u65 Z23 65)⟩,⟨Z940,(R (R Z4766 u76 76) u84 84),Z940,Z940⟩,⟨Z1845,Z5494,Z1845,Z1845⟩,⟨(R u62 Z2787 62),Z6756,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4030 u76 76),(R Z7742 u28 28),(R u38 Z266 38)⟩,⟨(R u7 Z1135 7),(R Z4877 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2041 38),Z5593,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4344,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1361,Z1361⟩,⟨(R Z2344 u125 125),(R (R Z5755 u106 106) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,(R Z7072 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4564 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1640 95),(R Z5271 u106 106),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2613,Z6005,Z2613,Z2613⟩,⟨Z3616,Z7266,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,Z7547,(R u1 Z41 1)⟩,⟨Z1025,(R Z4807 u76 76),Z1025,Z1025⟩,⟨(R u116 Z1863 116),Z5519,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2848,Z6787,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4150 u84 84) u106 106),Z7826,(R u71 Z318 71)⟩,⟨Z1189,(R Z4898 u76 76),Z1189,Z1189⟩,⟨(R Z2079 u102 102),Z5626,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6932,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z512,(R Z4384 u106 106),Z512,Z512⟩,⟨Z1391,(R Z5168 u84 84),Z1391,Z1391⟩,⟨Z2431,(R Z5779 u106 106),Z2431,Z2431⟩,⟨Z3452,Z7121,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z771 14),(R Z4603 u107 107),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1701 65),Z5305,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),Z6299,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3672,Z7314,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7605,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,(R Z4826 u76 76),Z1073,Z1073⟩,⟨(R u38 Z1928 38),(R Z5548 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2874,Z6831,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z335 7),Z4200,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R Z5095 u84 84),Z1217,Z1217⟩,⟨(R Z2161 u46 46),(R Z5665 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z3192 62),Z6986,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4430 u106 106),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u95 Z1485 95),Z5209,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u108 Z2491 108),(R Z5808 u107 107),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3509,Z7173,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z825 1),Z4660,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5437,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6503,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3722,Z7377,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3990 u76 76),Z7675,(R Z189 u76 76)⟩,⟨Z1103,(R Z4846 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5569,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2935 57),Z6869,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4240,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5115 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5684,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z654 14),Z4483,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u95 Z1590 95),Z5233,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u121 Z2547 121),Z5844,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z7217 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z885 u26 26),Z4714,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1791,(R Z5468 u106 106),Z1791,Z1791⟩,⟨Z2757,Z6731,Z2757,Z2757⟩,⟨Z3763,(R Z7434 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34393 ok34393)
