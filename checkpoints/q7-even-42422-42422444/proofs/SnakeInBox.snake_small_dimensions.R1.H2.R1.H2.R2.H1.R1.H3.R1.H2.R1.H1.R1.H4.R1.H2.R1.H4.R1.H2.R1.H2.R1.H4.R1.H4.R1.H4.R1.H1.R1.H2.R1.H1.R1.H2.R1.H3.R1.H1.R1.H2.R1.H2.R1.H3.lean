import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s21437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008898681950912552) (lf 155653) (lf 155653)) (node (lf 11611234467) (lf 1026943867054456922) (lf 11611234467) (lf 11611234467)) (lf 9076798002144061472918) (lf 3424615)) (node (node (lf 1302663) (lf 864790092957876276) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 1103486373316771876) (lf 1499191) (lf 1499191)) (lf 1859779) (lf 819754097288069172)) (node (node (lf 1777813) (lf 8265105215404137693238) (lf 1777813) (lf 1777813)) (node (lf 6778691653) (lf 882780300735184904) (lf 6778691653) (lf 6778691653)) (lf 15906676941) (lf 1117019160485757030)) (node (node (lf 125905692565667) (lf 9150666030031676768320) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 891809490222497840) (lf 6376005711) (lf 6376005711)) (lf 8121032793) (lf 9150548916650155622428))) (node (node (node (lf 2483101701) (lf 1116985075021316136) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 8855473106447699329120) (lf 3288719399) (lf 3288719399)) (lf 136904298930391) (lf 3375481)) (node (node (lf 1450129) (lf 8412679166894570913844) (lf 1450129) (lf 1450129)) (node (lf 8120623145) (lf 1103490772168654896) (lf 8120623145) (lf 8120623145)) (lf 61029942616103) (lf 963870384875814966)) (node (node (lf 2080595991) (lf 9150620988537844842550) (lf 2080595991) (lf 2080595991)) (node (lf 118211393151171) (lf 7305586274501646270484) (lf 118211393151171) (lf 118211393151171)) (lf 62129856716849) (lf 774704903854850076)) (node (node (lf 8412526040113757855876) (lf 8412724216084984234060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7584096337) (lf 8191327255104513048646) (lf 7584096337) (lf 7584096337)) (lf 3293449) (lf 6641602578033813061672))) (node (node (node (lf 1105927) (lf 8265060173910305767468) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 1103473177297993736) (lf 106114751766697) (lf 106114751766697)) (lf 696349) (lf 123154362793995)) (node (node (lf 99516339626131) (lf 8486529193584326639668) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1103500669249847366) (lf 1564735) (lf 1564735)) (lf 7047274597) (lf 105559156588555)) (node (node (lf 1843359) (lf 918839885556187200) (lf 1843359) (lf 1843359)) (node (lf 7047159879) (lf 7674728322658879438870) (lf 7047159879) (lf 7047159879)) (lf 2007267) (lf 8264961085922410414108)) (node (node (lf 1384489) (lf 1035944469373599828) (lf 1384489) (lf 1384489)) (lf 6107619411) (lf 3244315) (lf 810740300359565352))) (node (node (node (lf 24740957921293) (lf 819754094268170292) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550840499) (lf 1103472078591655956) (lf 12550840499) (lf 12550840499)) (lf 1843297) (lf 1035913685262712860)) (node (node (lf 10256777044238822162438) (lf 8412580088802280210486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581121) (lf 7305586267904576503816) (lf 1581121) (lf 1581121)) (lf 7584161833) (lf 117656804606038)) (node (node (lf 11476983971) (lf 1008911876090445888) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 7305766428382346068006) (lf 13893214411) (lf 13893214411)) (lf 8121147495) (lf 8412634117704157593628)) (node (node (lf 57727112224777) (lf 1026938369496268886) (lf 57727112224777) (lf 57727112224777)) (lf 48934106587207) (lf 3309887) (lf 8486367057400671240232)))) (node (node (node (node (lf 1204357) (lf 8412724196293774934056) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 123153758814298) (lf 26941055131685) (lf 26941055131685)) (lf 5973401685) (lf 3285391)) (node (node (lf 1140957193) (lf 8412634130898297126964) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 1103503965503078436) (lf 105015642841255) (lf 105015642841255)) (lf 1603338648727339076) (lf 864790088797028363)) (node (node (lf 85231410240267290920763402) (lf 1026920777310224438) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 891787499989942280) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574823) (lf 6715371533333206204444)) (node (node (lf 125905692598437) (lf 8265096220299510841420) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027448523) (lf 891817186803892286) (lf 14027448523) (lf 14027448523)) (lf 16712106200) (lf 1080949679992815644))) (node (node (node (lf 4630618117) (lf 810742496966901804) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 1117015861346893920) (lf 7449600047) (lf 7449600047)) (lf 15101272277) (lf 3473785)) (node (node (lf 1812111379) (lf 963869284760207412) (lf 1812111379) (lf 1812111379)) (node (lf 8120705065) (lf 134701986414640) (lf 8120705065) (lf 8120705065)) (lf 108203214782563847118798886) (lf 1008906378532012043)) (node (node (lf 6375858207) (lf 918836587021303866) (lf 6375858207) (lf 6375858207)) (node (lf 963883583311200390) (lf 7010501420816051503126) (lf 963883583311200390) (lf 963883583311200390)) (lf 1657386792259289136) (lf 7527082315773431414812)) (node (node (lf 88859811120682653817520134) (lf 8486529206778466173004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132506252353741) (lf 972891875701358672) (lf 132506252353741) (lf 132506252353741)) (lf 3162383) (lf 9150359772062875484200))) (node (node (node (lf 1122439) (lf 9150503889449974857772) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 1103496267042521096) (lf 132503030833297) (lf 132503030833297)) (lf 69825498701915) (lf 810733698323546123)) (node (node (lf 14295474325) (lf 8855473082258443518004) (lf 14295474325) (lf 14295474325)) (node (lf 69823216705591) (lf 134703731245130) (lf 69823216705591) (lf 69823216705591)) (lf 62129454243881) (lf 1080969472745799744)) (node (node (lf 1843357) (lf 8412670166292385923136) (lf 1843357) (lf 1843357)) (node (lf 7047094341) (lf 936831192845123606) (lf 7047094341) (lf 7047094341)) (lf 2023635) (lf 8264979100320919928860)) (node (node (lf 57727112241189) (lf 8412724220483030745172) (lf 57727112241189) (lf 57727112241189)) (lf 14430134467) (lf 3309863) (lf 7896026211044618059816))) (node (node (node (lf 112711552835717) (lf 8855256909476329340980) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 134700107366420) (lf 12282388643) (lf 12282388643)) (lf 15101321425) (lf 810740300963545128)) (node (node (lf 14429708439) (lf 864791192469504054) (lf 14429708439) (lf 14429708439)) (node (lf 13356277955) (lf 6125057697579801018376) (lf 13356277955) (lf 13356277955)) (lf 130857723248842) (lf 123154362794074)) (node (node (lf 15235113123) (lf 1116998268757950528) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 7969885243834116915238) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 918820094346887196)) (node (node (lf 7046766601) (lf 117656200626262) (lf 7046766601) (lf 7046766601)) (lf 52232641470535) (lf 3391829) (lf 7822338313941447966760)))) (node (node (node (node (lf 1335431) (lf 8486529186987256873000) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 126452293746778) (lf 97318390292645) (lf 97318390292645)) (lf 8120901719) (lf 3408241)) (node (node (lf 5436219409) (lf 954862083089530932) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 1103489671985922086) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 125909316706469) (lf 1008905281637974068)) (node (node (lf 102265185853586) (lf 100064014581814) (lf 102265185853586) (lf 102265185853586)) (node (lf 125908377182341) (lf 972852293282758664) (lf 125908377182341) (lf 125908377182341)) (lf 110621361578709332299202606) (lf 7895963154052764991516)) (node (node (lf 99517413499013) (lf 9150539935839179931724) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893198023) (lf 7969885260326791331908) (lf 13893198023) (lf 13893198023)) (lf 1720444884563640414) (lf 8486511165991677591580))) (node (node (node (lf 13221568645) (lf 7527091331768779194412) (lf 13221568645) (lf 13221568645)) (node (lf 62125695672361) (lf 1080989263351119972) (lf 62125695672361) (lf 62125695672361)) (lf 794715) (lf 3416479)) (node (node (lf 14161191059) (lf 1080962874132348980) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1103490773510832196) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1108016365720846534) (lf 100064618856502)) (node (node (lf 1826975) (lf 1116994970223067194) (lf 1826975) (lf 1826975)) (node (lf 8486466157489704943750) (lf 747680008495218710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507124990128) (lf 8412526031313100505116)) (node (node (lf 127004935774371) (lf 1035940072937799756) (lf 127004935774371) (lf 127004935774371)) (lf 1080987069898670284) (lf 3326223) (lf 7822230227550390878248))) (node (node (node (lf 1122313) (lf 1008900880974168108) (lf 1122313) (lf 1122313)) (node (lf 132504104607889) (lf 1103512759717183496) (lf 132504104607889) (lf 132504104607889)) (lf 69825364418591) (lf 864776894657298443)) (node (node (lf 99516339626117) (lf 1116991672091082804) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691405471) (lf 1103503968992739416) (lf 106115691405471) (lf 106115691405471)) (lf 66528037642341) (lf 112156226453515)) (node (node (lf 1843393) (lf 954868682575216704) (lf 1843393) (lf 1843393)) (node (lf 7046995977) (lf 6494001601647080685604) (lf 7046995977) (lf 7046995977)) (lf 1728691) (lf 864776896402423836)) (node (node (lf 2751782921) (lf 1008922873220038740) (lf 2751782921) (lf 2751782921)) (lf 5973385237) (lf 3178801) (lf 9150404808059149271080))) (node (node (node (lf 918828891648401540) (lf 7822284277342989189172) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187621) (lf 1103489670912180246) (lf 3557187621) (lf 3557187621)) (lf 6913040483) (lf 864783491727163403)) (node (node (lf 7896026205551422750854) (lf 9150503894947532996662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 7010510420318724866056) (lf 13624729795) (lf 13624729795)) (lf 130857051963562) (lf 136347495645195)) (node (node (lf 55528357437477) (lf 8855446067257749012544) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 936839988938145830) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575) (lf 8486457122796149047324)) (node (node (lf 97318121808009) (lf 9150593984532266614870) (lf 97318121808009) (lf 97318121808009)) (lf 103367511432038939215151126) (lf 3490145) (lf 7896161319033439420456)))) (node (node (node (node (lf 1597603) (lf 8855473075661373751336) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 8486529217773582450784) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8120967257) (lf 3539313)) (node (node (lf 14026940557) (lf 8855392017465150701620) (lf 14026940557) (lf 14026940557)) (node (lf 3691421737) (lf 134701315325990) (lf 3691421737) (lf 3691421737)) (lf 9003074083391570215076) (lf 98965107228724)) (node (node (lf 10537361557) (lf 1008906380545622070) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276495052932) (lf 891789699013197836) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911055) (lf 8486258964412544385052)) (node (node (lf 8412526040113757855906) (lf 1008918473160212556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040845519) (lf 8191327254005001420868) (lf 16040845519) (lf 16040845519)) (lf 3482023) (lf 8486529180390187106332))) (node (node (node (lf 11074183301) (lf 864785692495446060) (lf 11074183301) (lf 11074183301)) (node (lf 91880723694654925561987088) (lf 1103458883646619656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 794709) (lf 3441023)) (node (node (lf 46732801187861) (lf 8486511179185817124916) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 1103503967650562116) (lf 102816351084699) (lf 102816351084699)) (lf 1108016365720617126) (lf 102263642112058)) (node (node (lf 14966579351) (lf 8265060184905422045248) (lf 14966579351) (lf 14966579351)) (node (lf 4765294601) (lf 7305766419586253045782) (lf 4765294601) (lf 4765294601)) (lf 811091) (lf 7527091322972686172188)) (node (node (lf 1035920284480454790) (lf 8486466160781729382484) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1080987069898653840) (lf 3227927) (lf 8412526037910170271784))) (node (node (node (lf 756683911430455428) (lf 7084369478396991160372) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1080969475564863632) (lf 1103496267310956556) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 123160269340830) (lf 1008892084880637959)) (node (node (lf 7822230220957683957892) (lf 7822284278442500816950) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935583414) (lf 134706147213416) (lf 105565935583414) (lf 105565935583414)) (lf 66527500738601) (lf 1026937272333533268)) (node (node (lf 11208532131) (lf 8486466149786613104704) (lf 11208532131) (lf 11208532131)) (node (lf 7047159817) (lf 792723701350400036) (lf 7047159817) (lf 7047159817)) (lf 2007253) (lf 9150449837458353291292)) (node (node (lf 26940786647049) (lf 8855473099850629562452) (lf 26940786647049) (lf 26940786647049)) (lf 1098997070630109332) (lf 3178809) (lf 7896071247040891846696))) (node (node (node (lf 81605370723245044590002182) (lf 8412580087702768582708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 134152566751396) (lf 134700241584150) (lf 134152566751396) (lf 134152566751396)) (lf 15369789603) (lf 1008898684568207400)) (node (node (lf 1237129) (lf 8265096208204882935862) (lf 1237129) (lf 1237129)) (node (lf 8338874188302428700867) (lf 855758702970912776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941677) (lf 1080987064931844192)) (node (node (lf 95119098552483) (lf 9150611986836148224064) (lf 95119098552483) (lf 95119098552483)) (node (lf 1062963875027697860) (lf 8191246174918057443370) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577781975) (lf 963856088204754972)) (node (node (lf 96768366002312) (lf 9150621006130030886998) (lf 96768366002312) (lf 96768366002312)) (lf 9076798002144061571270) (lf 3424613) (lf 8855392010868080934952))))) (node (node (node (node (node (lf 286725) (lf 1080956277062582312) (lf 286725) (lf 286725)) (node (lf 12550774955) (lf 1035951066443415642) (lf 12550774955) (lf 12550774955)) (lf 9076798001593970114710) (lf 3457383)) (node (node (lf 1695879) (lf 7822338320538517733428) (lf 1695879) (lf 1695879)) (node (lf 4228309031) (lf 1103489671851704356) (lf 4228309031) (lf 4228309031)) (lf 1859747) (lf 819754091852234763)) (node (node (lf 1777801) (lf 9150548930943806783542) (lf 1777801) (lf 1777801)) (node (lf 55531042086981) (lf 7674737322161552801800) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 126452897923174)) (node (node (lf 125906229436579) (lf 1080969472141819968) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731147) (lf 8191327243009885143088) (lf 7449731147) (lf 7449731147)) (lf 1693419988264484952) (lf 1008892084881145884))) (node (node (node (lf 4630585349) (lf 7084360466799689891884) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 9150621011627589025888) (lf 4228259887) (lf 4228259887)) (lf 15101272279) (lf 3408249)) (node (node (lf 1712273) (lf 8486466143189543338036) (lf 1712273) (lf 1712273)) (node (lf 4362510377) (lf 1103496269726875696) (lf 4362510377) (lf 4362510377)) (lf 57731273252903) (lf 100064618561590)) (node (node (lf 4228112411) (lf 9150666024534118629430) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 8191291198819703324692) (lf 127007486173379) (lf 127007486173379)) (lf 62129454063665) (lf 8264916049926136627228)) (node (node (lf 1368103) (lf 8486511192379956658252) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 972886378143219782) (lf 123709085573325) (lf 123709085573325)) (lf 3178765) (lf 7084324435803647606824))) (node (node (node (lf 73735) (lf 8412634126500250615852) (lf 73735) (lf 73735)) (node (lf 97318390276241) (lf 1103478674856214536) (lf 97318390276241) (lf 97318390276241)) (lf 630813) (lf 756690508365234204)) (node (node (lf 117108525670547) (lf 8855464075059188760628) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 1103503967784779846) (lf 35738356244535) (lf 35738356244535)) (lf 57731273498665) (lf 1008911878707740736)) (node (node (lf 15101075615) (lf 7896161332227578953792) (lf 15101075615) (lf 15101075615)) (node (lf 5973270537) (lf 8191246163922941165590) (lf 5973270537) (lf 5973270537)) (lf 2007251) (lf 9150404801462079504412)) (node (node (lf 26940786663461) (lf 1080980466318393428) (lf 26940786663461) (lf 26940786663461)) (lf 14430150867) (lf 3195173) (lf 7084369471799921393704))) (node (node (node (lf 24740957888517) (lf 8264961099116549947444) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148170915) (lf 1103489670777962516) (lf 12148170915) (lf 12148170915)) (lf 1585320401457315920) (lf 1116978478555529244)) (node (node (lf 10256777044239291965446) (lf 8486367065097252634678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592305) (lf 7674521149379438624776) (lf 4362592305) (lf 4362592305)) (lf 8121032745) (lf 1008923973335646294)) (node (node (lf 12013854883) (lf 1026926274868363328) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 8191210143922015158310) (lf 13758980291) (lf 13758980291)) (lf 8121147479) (lf 8486421093999130017820)) (node (node (lf 3288670217) (lf 1035945568885227606) (lf 3288670217) (lf 3288670217)) (lf 52232775721031) (lf 3350935) (lf 8855301938875533361192)))) (node (node (node (node (lf 1335429) (lf 8486511172588747358248) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1080989262411497562) (lf 26941055082509) (lf 26941055082509)) (lf 66526426882133) (lf 3309935)) (node (node (lf 3288473613) (lf 8486421107193269551156) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 134701181108260) (lf 100617327796375) (lf 100617327796375)) (lf 1603338648727339044) (lf 954862086109429812)) (node (node (lf 85232590831888008332066826) (lf 1035927976699183158) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 7969930263337716285448) (lf 125908377247941) (lf 125908377247941)) (lf 69826438291503) (lf 7084306414808068325404)) (node (node (lf 99517145063557) (lf 8412670172889455689804) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027448519) (lf 8191291221909447508030) (lf 14027448519) (lf 14027448519)) (lf 2007277) (lf 1116978477548650524))) (node (node (node (lf 9463472261) (lf 9150395803058917769260) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 8855473108646722584676) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 3506553)) (node (node (lf 1812127763) (lf 1008905279020679220) (lf 1812127763) (lf 1812127763)) (node (lf 1405158271735988264) (lf 1103489673596534846) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 108203214755541699262988326) (lf 1026920779659116598)) (node (node (lf 1302683) (lf 954865381624414266) (lf 1302683) (lf 1302683)) (node (lf 1035941177349128326) (lf 738672809240461334) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192107185) (lf 7822230220953321111580)) (node (node (lf 88859811120685952419553286) (lf 8855464088253328293964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 123709085556881) (lf 999913473465630800) (lf 123709085556881) (lf 123709085556881)) (lf 3244303) (lf 6715425583125804515368))) (node (node (node (lf 1237127) (lf 954857685043019820) (lf 1237127) (lf 1237127)) (node (lf 106114751733905) (lf 1103500665089097736) (lf 106114751733905) (lf 106114751733905)) (lf 69825498701911) (lf 819740903148535836)) (node (node (lf 12147925125) (lf 9150620987438333214772) (lf 12147925125) (lf 12147925125)) (node (lf 96111964126363120197550110) (lf 1103500669920936016) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8121032807) (lf 1116998269764829248)) (node (node (lf 15101075613) (lf 8486457142587358347328) (lf 15101075613) (lf 15101075613)) (node (lf 5436383241) (lf 8191327228716233981974) (lf 5436383241) (lf 5436383241)) (lf 2023603) (lf 7527136358968959959068)) (node (node (lf 3288670247) (lf 8486511196778003169364) (lf 3288670247) (lf 3288670247)) (lf 14430134419) (lf 3391789) (lf 8264961092519480180776))) (node (node (node (lf 112711552966797) (lf 9150404814656219037748) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 1103472078725873686) (lf 12282388627) (lf 12282388627)) (lf 15101272273) (lf 819747500218302504)) (node (node (lf 14429905047) (lf 7822338321638029361206) (lf 14429905047) (lf 14429905047)) (node (lf 13624713411) (lf 6493992579054663139336) (lf 13624713411) (lf 13624713411)) (lf 130857723248810) (lf 123151745499147)) (node (node (lf 8338730055520019054755) (lf 105561572720704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 8191246172719034187814) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 954848888949997596)) (node (node (lf 97318121824421) (lf 8412724221582542372950) (lf 97318121824421) (lf 97318121824421)) (lf 47834326425623) (lf 3359063) (lf 918826689000734760)))) (node (node (node (node (lf 1597575) (lf 8855464068462118993960) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 1117024657037197402) (lf 97318390292621) (lf 97318390292621)) (lf 6510288981) (lf 3441009)) (node (node (lf 9731940489) (lf 8265096207105371308084) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 1103490771497566246) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1099008066820260036) (lf 1035926879402246196)) (node (node (lf 1286173) (lf 8412724203990356328502) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 999873891047030792) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16175194343) (lf 756690505345335324)) (node (node (lf 125906229502117) (lf 954875279644983372) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714443) (lf 891820485338775620) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640382) (lf 8855446047466539712540))) (node (node (node (lf 10000375941) (lf 819749696221659180) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 1117018060370149476) (lf 62126769446957) (lf 62126769446957)) (lf 745557) (lf 3359103)) (node (node (lf 10403111059) (lf 1116991671688183860) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 1103492972534120516) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1108016365720846502) (lf 864793392096739386)) (node (node (lf 10671579287) (lf 1116994970625966138) (lf 10671579287) (lf 10671579287)) (node (lf 5436399685) (lf 8781397859094644441110) (lf 5436399685) (lf 5436399685)) (lf 1085498367919390896) (lf 8486313007608072929308)) (node (node (lf 127005875314855) (lf 9150666036628746534988) (lf 127005875314855) (lf 127005875314855)) (lf 1008921229322190992) (lf 3227925) (lf 7896017203845363302440))) (node (node (node (lf 9740061023700435124228) (lf 9150593961442522431532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 864788446778294416) (lf 1103472078054785036) (lf 864788446778294416) (lf 864788446778294416)) (lf 123710025162959) (lf 954848891969896476)) (node (node (lf 117108525670533) (lf 837769592289312822) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372703) (lf 134704670769240) (lf 106115691372703) (lf 106115691372703)) (lf 7584161893) (lf 1008918473160097803)) (node (node (lf 1008911880251736208) (lf 963875879414054976) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7047159889) (lf 7010510435711887654948) (lf 7047159889) (lf 7047159889)) (lf 1108019663920054450) (lf 8265006121918684200988)) (node (node (lf 7046766631) (lf 8486529211176512684116) (lf 7046766631) (lf 7046766631)) (lf 12544182333624451366932) (lf 3211569) (lf 819747499614322728))) (node (node (node (lf 918828892453732493) (lf 7896071253637961613364) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3557072917) (lf 1103490770423824406) (lf 3557072917) (lf 3557072917)) (lf 15504023779) (lf 954855489039663144)) (node (node (lf 1237141) (lf 918834387998048310) (lf 1237141) (lf 1237141)) (node (lf 14161600707) (lf 8191102041038283653128) (lf 14161600707) (lf 14161600707)) (lf 1974509) (lf 9060728922)) (node (node (lf 55528894308389) (lf 9150593972437638709312) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082829) (lf 8191327237512327004198) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791) (lf 8855392004271011168284)) (node (node (lf 792726454291169416) (lf 1008923972731666518) (lf 792726454291169416) (lf 792726454291169416)) (lf 103367511432038939215052822) (lf 3514795) (lf 954855486019764264)))) (node (node (node (node (lf 873787397950718084) (lf 9150620980841263448104) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1062946280693907596) (lf 8855464099248444571744) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709622509781) (lf 3359091)) (node (node (lf 1187977) (lf 9150539922645040398388) (lf 1187977) (lf 1187977)) (node (lf 8120623157) (lf 1103512761730449446) (lf 8120623157) (lf 8120623157)) (lf 1099008066820014244) (lf 864791193073483830)) (node (node (lf 10537312397) (lf 8486529194683838267446) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276964839556) (lf 8191291194421656813580) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131957436235982) (lf 8855193845887406506012)) (node (node (lf 8412490009117514285188) (lf 1035940071327088716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 972885278631592004) (lf 1712209) (lf 1712209)) (lf 3178761) (lf 8855464061865049227292))) (node (node (node (lf 13221666949) (lf 8265006130714777223212) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491191848) (lf 1103463281693196296) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 794701) (lf 3473791)) (node (node (lf 10182981046450943836164) (lf 8855446060660679245876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104466155454634) (lf 134703328591940) (lf 104466155454634) (lf 104466155454634)) (lf 9076870067985174806694) (lf 954868683179196480)) (node (node (lf 14966841503) (lf 8412634137495366893632) (lf 14966841503) (lf 14966841503)) (node (lf 5973352519) (lf 8191210135125922136086) (lf 5973352519) (lf 5973352519)) (lf 811059) (lf 7822239228152575868956)) (node (node (lf 8486322021408760414342) (lf 9150548947436481200212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1728595) (lf 3277079) (lf 8486313014205142695976))) (node (node (node (lf 106507) (lf 7527091336166825705524) (lf 106507) (lf 106507)) (node (lf 1080969475564830864) (lf 1103500665357533196) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 123160269275294) (lf 1008892087498440732)) (node (node (lf 1237015) (lf 7896071254737473241142) (lf 1237015) (lf 1237015)) (node (lf 105565935583390) (lf 6124994647185017716744) (lf 105565935583390) (lf 105565935583390)) (lf 7047258153) (lf 1035944471588290644)) (node (node (lf 11476967587) (lf 8855401031261475225664) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098593296452) (lf 999889284209819684) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 2007221) (lf 7822338307344378200092)) (node (node (lf 57727649128485) (lf 1035944470984310868) (lf 57727649128485) (lf 57727649128485)) (lf 1098995421161226388) (lf 3277113) (lf 864783493472190504))) (node (node (node (lf 1187975) (lf 8486367063997741006900) (lf 1187975) (lf 1187975)) (node (lf 134152566751380) (lf 1103489671180615706) (lf 134152566751380) (lf 134152566751380)) (lf 1892579) (lf 1116985074618007563)) (node (node (lf 1777815) (lf 9150539923744552026166) (lf 1777815) (lf 1777815)) (node (lf 1613893) (lf 7305793433487435923464) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 1117015861950873696)) (node (node (lf 99517145063587) (lf 1026926276613275712) (lf 99517145063587) (lf 99517145063587)) (node (lf 1062963875027697804) (lf 891806191687614506) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16577781943) (lf 8265105201110486532124)) (node (node (lf 96768365985928) (lf 1035945570495938646) (lf 96768365985928) (lf 96768365985928)) (lf 8191327264458147414166) (lf 3457381) (lf 9150539916047970631720))))) (node (node (node (node (node (lf 286739) (lf 1116985074618417192) (lf 286739) (lf 286739)) (node (lf 102266125508770) (lf 1080987063388209242) (lf 102266125508770) (lf 102266125508770)) (lf 1777753) (lf 3506535)) (node (node (lf 1695903) (lf 918833286070501428) (lf 1695903) (lf 1695903)) (node (lf 4228309015) (lf 1103496268921569316) (lf 4228309015) (lf 4228309015)) (lf 1876069) (lf 837768495797583924)) (node (node (lf 118757323341960) (lf 963870384271835190) (lf 118757323341960) (lf 118757323341960)) (node (lf 117111747289283) (lf 7969885227341442498568) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 136348502573176)) (node (node (lf 99517413531813) (lf 1116998269160849472) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449731143) (lf 972874283515314224) (lf 7449731143) (lf 7449731143)) (lf 16712122612) (lf 1026906483659063324))) (node (node (node (lf 1409392645) (lf 7527082324569524437036) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 9150666047623862812768) (lf 7449485359) (lf 7449485359)) (lf 16711885015) (lf 3424633)) (node (node (lf 14027202705) (lf 8855401024664405458996) (lf 14027202705) (lf 14027202705)) (node (lf 8120705077) (lf 1103500667773452336) (lf 8120705077) (lf 8120705077)) (lf 61029808136231) (lf 100061598367755)) (node (node (lf 4228112407) (lf 1116992771602710582) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 7305604289999667413014) (lf 127008023044291) (lf 127008023044291)) (lf 1657386792662138960) (lf 6715425576528734748700)) (node (node (lf 56628540153895) (lf 8855446073854818779212) (lf 56628540153895) (lf 56628540153895)) (node (lf 132505178595533) (lf 999907975907491910) (lf 132505178595533) (lf 132505178595533)) (lf 3195149) (lf 7527046293573482151976))) (node (node (node (lf 188423) (lf 8486421102795223040044) (lf 188423) (lf 188423)) (node (lf 132503030833321) (lf 1103489669972656136) (lf 132503030833321) (lf 132503030833321)) (lf 1826911) (lf 756690501989793803)) (node (node (lf 117110136283283) (lf 9150611980239078457396) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 134703462809670) (lf 69823350956091) (lf 69823350956091)) (lf 66528037642343) (lf 1026926277217255488)) (node (node (lf 1286289) (lf 954868680159297600) (lf 1286289) (lf 1286289)) (node (lf 7047012361) (lf 891795196571336726) (lf 7047012361) (lf 7047012361)) (lf 2007219) (lf 7822257242551085383708)) (node (node (lf 2751782949) (lf 1117009263874228308) (lf 2751782949) (lf 2751782949)) (lf 14295916739) (lf 3162407) (lf 7527091329569755938856))) (node (node (node (lf 81000834017446539126980612) (lf 8412535051706494795828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1103496267847827476) (lf 12148170899) (lf 12148170899)) (lf 123710025179345) (lf 1116978477548142603)) (node (node (lf 12282159251) (lf 8855301946572114755638) (lf 12282159251) (lf 12282159251)) (node (lf 12953575601) (lf 8191029983444245594120) (lf 12953575601) (lf 12953575601)) (lf 16040878251) (lf 1117010364392734806)) (node (node (lf 15235080355) (lf 1035933474257322048) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 855775195645329446) (lf 13893198019) (lf 13893198019)) (lf 8121147447) (lf 8855355975473992138780)) (node (node (lf 7046832169) (lf 1080981565830021206) (lf 7046832169) (lf 7046832169)) (lf 52232775720983) (lf 3547567) (lf 9150449844055423057960)))) (node (node (node (node (lf 1597573) (lf 8855446054063609479208) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458404) (lf 1117018059967332442) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6510288983) (lf 3342703)) (node (node (lf 3288473609) (lf 9150503893848021368884) (lf 3288473609) (lf 3288473609)) (node (lf 855784546461073558) (lf 1103478676869480486) (lf 855784546461073558) (lf 855784546461073558)) (lf 13134550210374361710628) (lf 963869285364187188)) (node (node (lf 837756402579759250) (lf 1080963973643976758) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111747289221) (lf 936823496263729160) (lf 117111747289221) (lf 117111747289221)) (lf 13503521126143398363182) (lf 7527028272577902870556)) (node (node (lf 125906229469349) (lf 8486457149184428113996) (lf 125906229469349) (lf 125906229469349)) (node (lf 14966989007) (lf 972881980096708670) (lf 14966989007) (lf 14966989007)) (lf 1999084) (lf 85770363420700))) (node (node (node (lf 10000343173) (lf 810742499382820908) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688749) (lf 9150621013826612281444) (lf 62125695688749) (lf 62125695688749)) (lf 16711950553) (lf 3187075)) (node (node (lf 10403094675) (lf 1026919677798596660) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732671016) (lf 1103500668712976446) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 108203214782563297027211302) (lf 1116992772206690358)) (node (node (lf 1302679) (lf 954865384040333370) (lf 1302679) (lf 1302679)) (node (lf 1035945575395639430) (lf 7305658333195195957270) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507191877809) (lf 810733700873879580)) (node (node (lf 88859811120685952352403462) (lf 9150611993433217990732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132505178579089) (lf 1071971067906293840) (lf 132505178579089) (lf 132505178579089)) (lf 3260687) (lf 7084360464600666636328))) (node (node (node (lf 1368199) (lf 8855401020266358947884) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 1103503963624030216) (lf 132504104607913) (lf 132504104607913)) (lf 69825364451415) (lf 819740897712504843)) (node (node (lf 14295408773) (lf 9150666023434607001652) (lf 14295408773) (lf 14295408773)) (node (lf 96114251527134608588390430) (lf 134704133898320) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 66527500754985) (lf 1116998268757737483)) (node (node (lf 1581201) (lf 8855392024062220468288) (lf 1581201) (lf 1581201)) (node (lf 7047159877) (lf 8191291202118238208026) (lf 7047159877) (lf 7047159877)) (lf 1859795) (lf 7822284264148849655836)) (node (node (lf 26940786663433) (lf 8855446078252865290324) (lf 26940786663433) (lf 26940786663433)) (lf 963886882651390098) (lf 3440941) (lf 8412535045109425029160))) (node (node (node (lf 774704907479523460) (lf 819754096684089396) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550824099) (lf 1103473178237517846) (lf 12550824099) (lf 12550824099)) (lf 123709958062288) (lf 819747494782369803)) (node (node (lf 118209782145171) (lf 7896125297933001785398) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 738665112659066888) (lf 14161584323) (lf 14161584323)) (lf 130857723052202) (lf 126452897726554)) (node (node (lf 1351717) (lf 8412724209487914467392) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 891803992664358950) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 8265096193911231774748)) (node (node (lf 92919941079177) (lf 8486511197877514797142) (lf 92919941079177) (lf 92919941079177)) (lf 52232641372183) (lf 3490135) (lf 8412634124301227360296)))) (node (node (node (node (lf 1335443) (lf 9150611973642008690728) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 131949851967578) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769429) (lf 3457393)) (node (node (lf 1187981) (lf 8412670159695316156468) (lf 1187981) (lf 1187981)) (node (lf 1107989974220062870) (lf 1103496269055787046) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1099008066820260004) (lf 1116991672695062580)) (node (node (lf 15944730714125) (lf 8486511180285328752694) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 7305586270103599759372) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175194319) (lf 8264898035527627112476)) (node (node (lf 125906229436549) (lf 8855401037858544992332) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972615) (lf 7969930296323065118788) (lf 14966972615) (lf 14966972615)) (lf 1720444884563509310) (lf 9150593952646429409308))) (node (node (node (lf 11074117765) (lf 9150404810258172526636) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672337) (lf 9150666050922397696102) (lf 62125695672337) (lf 62125695672337)) (lf 745549) (lf 3383707)) (node (node (lf 14161207443) (lf 98964502954036) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 1103496271069052996) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1071983720075411622) (lf 1008908580172857402)) (node (node (lf 12819095707) (lf 7822338327135587500096) (lf 12819095707) (lf 12819095707)) (node (lf 5973270597) (lf 7305703369191469744150) (lf 5973270597) (lf 5973270597)) (lf 132507124760752) (lf 9150395794262824747036)) (node (node (lf 127005875298467) (lf 1080976069211586636) (lf 127005875298467) (lf 127005875298467)) (lf 1080978823360118928) (lf 3162391) (lf 810740297943646248))) (node (node (node (lf 11342520453) (lf 8486529189186280128556) (lf 11342520453) (lf 11342520453)) (node (lf 1080969475564863656) (lf 1103489670241091596) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 123710025162911) (lf 963856091224653852)) (node (node (lf 117110136348821) (lf 9150422830154240180278) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911309471) (lf 1103512765085892696) (lf 105015911309471) (lf 105015911309471)) (lf 62129454227497) (lf 963886877550231636)) (node (node (lf 2885984291) (lf 8265105220901695832128) (lf 2885984291) (lf 2885984291)) (node (lf 5973352457) (lf 8191102056431446442020) (lf 5973352457) (lf 5973352457)) (lf 2040053) (lf 8412580074508629049372)) (node (node (lf 57727112241161) (lf 8855464092651374805076) (lf 57727112241161) (lf 57727112241161)) (lf 119311307530437) (lf 3244337) (lf 7527136365566029725736))) (node (node (node (lf 385041) (lf 864790090541957172) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 1103496267982045206) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1876195) (lf 963862688294420520)) (node (node (lf 10134659209) (lf 7896161326730020814902) (lf 10134659209) (lf 10134659209)) (node (lf 15235342531) (lf 747672311913824264) (lf 15235342531) (lf 15235342531)) (lf 1941733) (lf 1026943869403299936)) (node (node (lf 55528894341157) (lf 8486529200181396406336) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 999890383721447462) (lf 114912724033677) (lf 114912724033677)) (lf 16712130775) (lf 9150539909450900865052)) (node (node (lf 96768366002340) (lf 8855464093750886432854) (lf 96768366002340) (lf 96768366002340)) (lf 122610110881991) (lf 3375461) (lf 8265096200508301541416)))) (node (node (node (node (lf 872488965) (lf 9150666016837537234984) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 9150612004428334268512) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 136903762043093) (lf 3391859)) (node (node (lf 11879456905) (lf 954862085505450036) (lf 11879456905) (lf 11879456905)) (node (lf 4362526761) (lf 1103489672254357546) (lf 4362526761) (lf 4362526761)) (lf 1892455) (lf 864791188308672523)) (node (node (lf 86321998758028) (lf 8855464076158700388406) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 8191327223218675843084) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 9150341751067296202780)) (node (node (lf 8412526037914533249156) (lf 1080976068271882316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6510223437) (lf 7969930297422576746566) (lf 6510223437) (lf 6510223437)) (lf 3227913) (lf 9150611967044938924060))) (node (node (node (lf 13221798021) (lf 864785694911365164) (lf 13221798021) (lf 13221798021)) (node (lf 91882494582086001678942224) (lf 1103464381204840456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 794653) (lf 3506559)) (node (node (lf 12147925139) (lf 9150593965840568942644) (lf 12147925139) (lf 12147925139)) (node (lf 104466155454618) (lf 1103512763743715396) (lf 104466155454618) (lf 104466155454618)) (lf 62129454243941) (lf 963875882433953856)) (node (node (lf 1302685) (lf 8486421113790339317824) (lf 1302685) (lf 1302685)) (node (lf 7047094343) (lf 855766399552307222) (lf 7047094343) (lf 7047094343)) (lf 1666396739890462770) (lf 7896026204447548293148)) (node (node (lf 1035927981128999046) (lf 1008922871206723668) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 5839167571) (lf 3293463) (lf 8855247895680004816936))) (node (node (node (lf 221195) (lf 7822239241346715402292) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 1103503963892465676) (lf 3959857203) (lf 3959857203)) (lf 1008928926440472734) (lf 1008892084880637963)) (node (node (lf 10256632915856606773254) (lf 864791190053584950) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 7010438362724686807048) (lf 105565935550622) (lf 105565935550622)) (lf 8121098345) (lf 1117009264881107028)) (node (node (lf 12013838499) (lf 9150548936441364922432) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098593296392) (lf 8191147093527231856678) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 2023543) (lf 918820091930968092)) (node (node (lf 2751766537) (lf 9150666041026793046100) (lf 2751766537) (lf 2751766537)) (lf 1098997070629994644) (lf 3391803) (lf 8265006128515753967656))) (node (node (node (lf 1302673) (lf 8855301945472603127860) (lf 1302673) (lf 1302673)) (node (lf 1098977826827436180) (lf 1103473179177041956) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15504007363) (lf 918828891043889196)) (node (node (lf 14563860617) (lf 954863185017077814) (lf 14563860617) (lf 14563860617)) (node (lf 5704884293) (lf 7674728314962298044424) (lf 5704884293) (lf 5704884293)) (lf 16175177933) (lf 1117015860944044043)) (node (node (lf 125905424130211) (lf 8855473088855513284672) (lf 125905424130211) (lf 125905424130211)) (node (lf 1062962225558880396) (lf 8191327239711350259754) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577650871) (lf 8412679153700431380508)) (node (node (lf 1400875) (lf 1080981566769725526) (lf 1400875) (lf 1400875)) (lf 9076798002144061571222) (lf 3359079) (lf 8855401018067335692328))))) (node (node (node (node (node (lf 1106053) (lf 92367433187368) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1117015860944044122) (lf 1417261) (lf 1417261)) (lf 53332287348821) (lf 3162479)) (node (node (lf 113260302041222) (lf 8265060178308352278580) (lf 113260302041222) (lf 113260302041222)) (node (lf 3691307031) (lf 1103500666968145956) (lf 3691307031) (lf 3691307031)) (lf 57731139018789) (lf 864790093561856052)) (node (node (lf 50031738724379) (lf 1008906378532306998) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 8191246156226359771144) (lf 125907840311491) (lf 125907840311491)) (lf 1957999) (lf 6641584557038233780252)) (node (node (lf 95119098552453) (lf 954875277229064268) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449862223) (lf 999895881279586352) (lf 7449862223) (lf 7449862223)) (lf 136905708437720) (lf 1035913683048022044))) (node (node (node (lf 2483134469) (lf 7822230229749414133804) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 1080987064327864416) (lf 3154468903) (lf 3154468903)) (lf 136904298930389) (lf 3449251)) (node (node (lf 1543675923) (lf 9150548929844295155764) (lf 1543675923) (lf 1543675923)) (node (lf 8120606761) (lf 1103503966308384816) (lf 8120606761) (lf 8120606761)) (lf 108203214782563847118798918) (lf 1008906381149601846)) (node (node (lf 6375596055) (lf 9150449853951027707962) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 6125057705276382412822) (lf 127008023109831) (lf 127008023109831)) (lf 1657386792662138928) (lf 7084360458003596869660)) (node (node (lf 88858040197222780681601030) (lf 9150593979034708475980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132506252353743) (lf 8781650087062056714310) (lf 132506252353743) (lf 132506252353743)) (lf 3244301) (lf 774711500924616744))) (node (node (node (lf 319495) (lf 8855355984270085161004) (lf 319495) (lf 319495)) (node (lf 132504104607917) (lf 1103490769484300296) (lf 132504104607917) (lf 132504104607917)) (lf 53332690034775) (lf 810733703893778460)) (node (node (lf 12147990677) (lf 1026919679543509044) (lf 12147990677) (lf 12147990677)) (node (lf 69823350956087) (lf 1103512763877933126) (lf 69823350956087) (lf 69823350956087)) (lf 7584161895) (lf 1035933476472012864)) (node (node (lf 1581213) (lf 8265096213702441074752) (lf 1581213) (lf 1581213)) (node (lf 5973352517) (lf 8191291199919214952470) (lf 5973352517) (lf 5973352517)) (lf 2023651) (lf 837755298638151708)) (node (node (lf 22542605918217) (lf 116556688998484) (lf 22542605918217) (lf 22542605918217)) (lf 14295916691) (lf 3260711) (lf 7822239234749645635624))) (node (node (node (lf 81000834017453136398098442) (lf 8486322028001467220020) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550856883) (lf 1103500665894404116) (lf 12550856883) (lf 12550856883)) (lf 15101321433) (lf 85770967695388)) (node (node (lf 12282224791) (lf 9150449851752004452406) (lf 12282224791) (lf 12282224791)) (node (lf 12953567408) (lf 675614717875765256) (lf 12953567408) (lf 12953567408)) (lf 16040681643) (lf 117656804900950)) (node (node (lf 12013887651) (lf 1080969471202115648) (lf 12013887651) (lf 12013887651)) (node (lf 113263389532354) (lf 7305793449980110340134) (lf 113263389532354) (lf 113263389532354)) (lf 8523800679) (lf 9150503880653881835548)) (node (node (lf 57727649128457) (lf 1117010363385856086) (lf 57727649128457) (lf 57727649128457)) (lf 48934106488855) (lf 3490121) (lf 864783495888109608)))) (node (node (node (node (lf 1204359) (lf 9150593959243499175976) (lf 1204359) (lf 1204359)) (node (lf 1351106279510409228) (lf 1117019159478976602) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 66526963769431) (lf 3375473)) (node (node (lf 5435957257) (lf 7896161325630509187124) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 1103486373450989606) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1603338648727093284) (lf 98965106933812)) (node (node (lf 86871888846994) (lf 1116992771199811638) (lf 86871888846994) (lf 86871888846994)) (node (lf 125907840311429) (lf 8191327221019652587528) (lf 125907840311429) (lf 125907840311429)) (lf 13503584177088541343790) (lf 7822176177757792567324)) (node (node (lf 125905424130181) (lf 8855392030659290234956) (lf 125905424130181) (lf 125905424130181)) (node (lf 16040730831) (lf 7674737355146901635140) (lf 16040730831) (lf 16040730831)) (lf 69826438225983) (lf 8412724189696705167388))) (node (node (node (lf 11074084997) (lf 7084369473998944649260) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 9150666049822886068324) (lf 35737416605737) (lf 35737416605737)) (lf 1117015867454570708) (lf 3219847)) (node (node (lf 12013707411) (lf 1035926877187555380) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 134702925938750) (lf 1531963) (lf 1531963)) (lf 131407143297191) (lf 1116992771199516683)) (node (node (lf 1564831) (lf 1008908577555562554) (lf 1564831) (lf 1564831)) (node (lf 1035945575865442438) (lf 8191102048734865047574) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507124990160) (lf 8264952078723155656732)) (node (node (lf 100616656707747) (lf 8855473095452583051340) (lf 100616656707747) (lf 100616656707747)) (lf 132506252353681) (lf 3293455) (lf 7527082322370501181480))) (node (node (node (lf 1630343) (lf 9150548925446248644652) (lf 1630343) (lf 1630343)) (node (lf 132503030800529) (lf 134699302060040) (lf 132503030800529) (lf 132503030800529)) (lf 69825364418639) (lf 864776899422322716)) (node (node (lf 14295670933) (lf 1080962875072053300) (lf 14295670933) (lf 14295670933)) (node (lf 106115691405495) (lf 1103512764549021776) (lf 106115691405495) (lf 106115691405495)) (lf 7047274537) (lf 105562176995392)) (node (node (lf 1843345) (lf 9150539929242110165056) (lf 1843345) (lf 1843345)) (node (lf 5973254153) (lf 8191327230915257237530) (lf 5973254153) (lf 5973254153)) (lf 1859763) (lf 7896071240443822080028)) (node (node (lf 57727649128487) (lf 9150593983432754987092) (lf 57727649128487) (lf 57727649128487)) (lf 1744981) (lf 3522861) (lf 8855256902879259574312))) (node (node (node (lf 918820095555379332) (lf 7527136372163099492404) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482805) (lf 1103486372377247766) (lf 1482805) (lf 1482805)) (lf 1859683) (lf 864783496492089384)) (node (node (lf 118209782210711) (lf 918834385582129206) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 6494001586253917896712) (lf 15235326147) (lf 15235326147)) (lf 129757540335786) (lf 136348502523994)) (node (node (lf 29140078370853) (lf 8486511185782886891584) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167947789) (lf 8191291208715307974694) (lf 5167947789) (lf 5167947789)) (lf 7986798647) (lf 8412670146501176623132)) (node (node (lf 97318121824393) (lf 8855446079352376918102) (lf 97318121824393) (lf 97318121824393)) (lf 103367511432038939215151174) (lf 3318163) (lf 9150503887250951602216)))) (node (node (node (node (lf 1597587) (lf 1026913082473742376) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 136347898544218) (lf 130304007577765) (lf 130304007577765)) (lf 8120901717) (lf 3482023)) (node (node (lf 11879456909) (lf 8486457135990288580660) (lf 11879456909) (lf 11879456909)) (node (lf 4362526773) (lf 1103500667102363686) (lf 4362526773) (lf 4362526773)) (lf 1099004218327990436) (lf 1116991671687872523)) (node (node (lf 1946378261) (lf 9150593966940080570422) (lf 1946378261) (lf 1946378261)) (node (lf 1026932878448541828) (lf 7969885229540465754124) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507192058063) (lf 8412471988117571960860)) (node (node (lf 6641602578041397330052) (lf 963882478899740748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040714439) (lf 936856481612562500) (lf 16040714439) (lf 16040714439)) (lf 3318163) (lf 1008892086894460956))) (node (node (node (lf 13221601413) (lf 7822284272944942678060) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446953) (lf 1117019159881777254) (lf 62126769446953) (lf 62126769446953)) (lf 745501) (lf 3408255)) (node (node (lf 1220629) (lf 8412724202890844700724) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1103500669115629636) (lf 105015911276715) (lf 105015911276715)) (lf 1108012517094375590) (lf 1116994971229945914)) (node (node (lf 12819095703) (lf 918839883140268096) (lf 12819095703) (lf 12819095703)) (node (lf 7047012421) (lf 792716004769005590) (lf 7047012421) (lf 7047012421)) (lf 132506990543024) (lf 7084369465202851627036)) (node (node (lf 819747502366670982) (lf 8265105231896812109908) (lf 819747502366670982) (lf 819747502366670982)) (lf 1080987069898670224) (lf 3211543) (lf 8264952085320225423400))) (node (node (node (lf 11342585993) (lf 9150611975841031946284) (lf 11342585993) (lf 11342585993)) (node (lf 1080961228892078224) (lf 1103490769752735756) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123160269340878) (lf 85767946993675)) (node (node (lf 117110136283269) (lf 7527136373262611120182) (lf 117110136283269) (lf 117110136283269)) (node (lf 864796144299327646) (lf 134705073422430) (lf 864796144299327646) (lf 864796144299327646)) (lf 8121032805) (lf 1008922873824018516)) (node (node (lf 2886000675) (lf 8412679173491640680512) (lf 2886000675) (lf 2886000675)) (node (lf 7047094281) (lf 747687705076613156) (lf 7047094281) (lf 7047094281)) (lf 2007269) (lf 8855301932278463594524)) (node (node (lf 3288670245) (lf 9150611997831264501844) (lf 3288670245) (lf 3288670245)) (lf 1098997070630109380) (lf 3391797) (lf 7822284270745919422504))) (node (node (node (lf 647185) (lf 8265006135112823734324) (lf 647185) (lf 647185)) (node (lf 99517816152213) (lf 1103500666028621846) (lf 99517816152213) (lf 99517816152213)) (lf 15369789635) (lf 92365016858635)) (node (node (lf 14563860629) (lf 954863182601158710) (lf 14563860629) (lf 14563860629)) (node (lf 15235375299) (lf 792708308187611144) (lf 15235375299) (lf 15235375299)) (lf 1941709) (lf 1035951068658057312)) (node (node (lf 88255274378863047984037892) (lf 8855464081656258527296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886822541) (lf 1071947978162110502) (lf 130305886822541) (lf 130305886822541)) (lf 16712130743) (lf 954848891365916700)) (node (node (lf 92919873962120) (lf 9150611998930776129622) (lf 92919873962120) (lf 92919873962120)) (lf 119311441649815) (lf 3391845) (lf 8412670153098246389800)))) (node (node (node (node (lf 1409359877) (lf 1080956278002286632) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693858444) (lf 1026943868799320160) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14564384981) (lf 3252619)) (node (node (lf 14026940553) (lf 8265105214304626065460) (lf 14026940553) (lf 14026940553)) (node (lf 8120705079) (lf 1103489672657010736) (lf 8120705079) (lf 8120705079)) (lf 61029942616135) (lf 954863185621057590)) (node (node (lf 1302559) (lf 9150611981338590085174) (lf 1302559) (lf 1302559)) (node (lf 6912925767) (lf 972854492306014220) (lf 6912925767) (lf 6912925767)) (lf 62129856913457) (lf 7822194192156302082076)) (node (node (lf 8412526040113556504708) (lf 1117004865827717196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7583965261) (lf 936857581124190278) (lf 7583965261) (lf 7583965261)) (lf 3260681) (lf 9150620974244193681436))) (node (node (node (lf 7231862348606289805445) (lf 7822338316140471222316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91882494649641645491159056) (lf 1103472077786349576) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 696397) (lf 116557292929035)) (node (node (lf 14295408787) (lf 1008905281033994292) (lf 14295408787) (lf 14295408787)) (node (lf 102816283967642) (lf 1103496271203270726) (lf 102816283967642) (lf 102816283967642)) (lf 66527500755045) (lf 105562176700480)) (node (node (lf 1581215) (lf 9150503900445091135552) (lf 1581215) (lf 1581215)) (node (lf 5436399625) (lf 8781505945485701529622) (lf 5436399625) (lf 5436399625)) (lf 2023669) (lf 819740900128636956)) (node (node (lf 1035927981061849222) (lf 1026937269984641108) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6107603027) (lf 3195163) (lf 9150395800859894513704))) (node (node (node (lf 1155085) (lf 7896026217641687826484) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 134699570495500) (lf 12282405043) (lf 12282405043)) (lf 122609909481630) (lf 1026906486007955484)) (node (node (lf 10256777031044682629126) (lf 8265006136212335362102) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015844192414) (lf 7231799291609604079624) (lf 105015844192414) (lf 105015844192414)) (lf 66528037642281) (lf 116557293273172)) (node (node (lf 15235063971) (lf 963875881829974080) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 792724800862027814) (lf 113813212455107) (lf 113813212455107)) (lf 8523817079) (lf 8265060165114212745244)) (node (node (lf 7046766629) (lf 1008923970718351446) (lf 7046766629) (lf 7046766629)) (lf 1761367) (lf 3277119) (lf 8412580081105698816040))) (node (node (node (lf 1695889) (lf 9150449850652492824628) (lf 1695889) (lf 1695889)) (node (lf 134152566636692) (lf 1103478676735262756) (lf 134152566636692) (lf 134152566636692)) (lf 15504007331) (lf 954857688062918700)) (node (node (lf 1220745) (lf 963870381855916086) (lf 1220745) (lf 1220745)) (node (lf 6778626117) (lf 7969876220142187741192) (lf 6778626117) (lf 6778626117)) (lf 16175177901) (lf 123154363039840)) (node (node (lf 99517413499043) (lf 9150620994035402981440) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062963875027648652) (lf 855780693203468336) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2039929) (lf 8486466129995403804700)) (node (node (lf 102815948431523) (lf 1117010363788755030) (lf 102815948431523) (lf 102815948431523)) (lf 9076770979996205891734) (lf 3408231) (lf 9150548923247225389096))))))
set_option maxRecDepth 524288 in
private def p21437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32661268530992f063413f4c9589f631da649c3c307b1324612f827c991f0c2c24c4c8d8afa03ac1484c8b8ab61632644c47509d1321e2a2858c990b15f4075841f07f9320e23c801a990306146304c7f81a60f6a63ec47908ee006a63dc0d504f931e606483d898ef155c2c64c7584060aea639c26105750ad612e82b498e3035413f4c498262028c6244c6f8ab6155c0ce4c6d88f613a22d7c5af0bc20b2a037c02b00dd31ae0cc819b04c609ea17ac2f505e6154a634c2ed0629319e1c5832a98cb0f0c1eb4c63872e0caa630c25f04f1189e025862698bf13dc2774c5d88ea124a628c13f010d31360258c509897085c2c642d185a2021a5f5c21709de153c0af847504f606725efc13b18952ec609d8bde96df13f42c64635803e014a318c02f00b118be1cc851a8c5b0ba419445bb88f612da0d5c287184a16ec0d54627826e021a155c2ab1835187e1c583b28c370ba418a45db80320c5a2e3c5550b19165e2cb8c1a8557171c2ed82aa8c2f024c02c460d85d20c62177c4f904350bb617782ed0aa5182e0298c1d18490a5605183b2851b0a342a582948c130cfc5b740dd870e03722d1c05b0b4509de01d82768c0f028412d4601976e2ec22d0c04f189906a602d85a082130d545f540538086014a02ec05d0211019602d8064821701740854047808e06a20d6c047035906ae02381aa81bf011406f40e1808a0382071c04501c5019e02d80668bf3189c30045f38c4e17e22e5c6310b9516ce30f85b28bcb18b430345cf8bca173a2f8c5f30be1179e2f985e68c07185c30145fb8c2e17ea29ec6350a7917f631a85fc8bc7178c30645ef8bde182a2edc6090bb5170e31785c28a7b186c29e4c1b808e306a612c0ab008a30925e6c04f17992f5604f8bd488d3028c23444958aae125213ec55b04f906de02681b6837f01340df41bb809a06ea0dcc04d037106f602681bc87b315641ec432b809e0caa078c04b01e1124e2ab84928937155c24d44978aae125a24cc55709310f762ac83dc87af15641eb43db8ab20f6a13dc55b04f509fe2ad827e8b0b15542c2432d809e0cb2197c04f065d0ca6027832898b715cc5fb4be78ab62f9a5f1c2f117c52ee60268bb898b314042c64c5789ee1632611c08d1845315628283788663013c1984005839a00122f0c5ef0bc1002600b80090631314e04e8059809201625ecc02f17b131460968086989f05640cd45ad898e2fc203cc5ad00f1313605285a898970294624c38d010d168e2d18064988f02740434c1f81fa0fe260dc2271835187602780868bab092404345c9806e01ba2d5c0790b56037a2d8c3a90a6d168600e8064812b025404345118b6201e2166c6310c3a14f2002c08d0009069e2ce85d481bb047c03e858f0a220b3428e82e104b5001602180dd0bde17240d380050006307a06ec0430b4216f406e45df8c12177a2d1c5a300f1311603e8252988716742d3412b825604422eec6310bb930c604b8215186118f620180fb07f1189631386248b5f16bc03c45ed8bda17cc31e45e98c6217a2159c25d056531060d9828e987f04dc1494c3d8ad2112c2ca4c3b825e0b6a019c095006518ce31a8633180930e607c81f8986f0e3c0434c2b812630aa61ac13b010d167630f859c9847011c0e68c228b4b18bc2d24c33977e17d2618c03500d916a61c580868b4716a431685a2985f02641ba8c2d806e01c211ec08b041608f2615c02b00d9174e07c81f281bb014c00080dc8b73169431785d28b5716e430f85aa8067046c01945b58c5a16d2614c053182f01e460b859a984f04bc04345c58c1e149a2cbc5970b89309609080dc9847007c0294c218c5a17122dfc62f0b7d16ee2dd86090b8d307e06e8053183b16d42cbc62d0b3506862cb85c88333066400581a09837055c0d34c19847201e42e88c178c5a16a2019c03300d930560268159036d0ee61dc85928c2b01340ac81b88b33166430a4c138abe164c5e0cbc10b0530460068019032d2f4e0188bd2981f063413c416582c605942a94c0d88562fda605c5590b1930260758292980f15842658582980b157c2ca45d78c62175a601c0c717ff156c5ff4c018ada0c7c1f74bff84be09ea5fec57717ed2f965f2801a8b0f15d42aa84250b0d2fee2ac83c3083e03241ec4bf98ab20984067827a97ef15542c34bf58aaa15cc2c24bf38142094a2f5c6350bd50946128808697e316441dcc5250c6618d430743b1876201fc1dc4bef8012005c18a42798ab609e25f6cbed16160cf45824bed97d62c341a08b0297d70d4c19d8b0897d318242dd4be784c209e25f2c15d02be154a5f1c04f07220ca25f0c52f17bf0e640434bdd8a8e15341fe4277802e0bb417780d904ee154a5edc07b0102054a2c4c5550b1111a6234838d076d2f66024809d03e20162200c0a104b10fee200854907f52f5e1c58459809e0ba4195445788b2021422b4bd587160eda5e9c049013e01625e8c13108d20e3422d4bcf80920e2c1954bcd87160ca25e5c1950306006a5e4c16104092f1e31185f78c6217da5e2c5050b192f0e2a8854903660a4a5e0c621177f18d43194bbd878a0f1c00d4bbb846614a25dcc161037d2ede208841912a92ed65da829f05521f2c20787c8976b2ed415088db081e237a5dac7d9081e1f725d9c29f05521f3a5d8c95d081a25ca5d7c2330419) (q (ReplayFast.packedGroup 6 0x10fc21c84410ebd37d63ba84431321378649a84430e99371e15288829b7b36f444d8de1129d36f66e38dbc9be70a5c48b4df1897e34023eec2a70fb9377e1528dde9bdf0a943834ded89122f1c67c495f8ac6257a478c29711e135ee6bd87269bd70a843d6406f83f601bc10f4de985461fba49ec2a51279379e15387d49b2b0aa43d74389871236526f2c2c105cd24ee152893a9bc715e42584de1852e23ea6efc2a3101d377614b890e9bb71efc14e886a9bb3099c16a82ba9baf0a8c38e4d819b021b0a6eac4e3099620426e9c29b054e1f3a6c5cd7d1b15278622589e098ff0c3463f4d93853624726a1cd431b263746365829b0d35373e15487b09b9b0a9c3ed4dcb854a0a9c3f34dc9801a06726e3c2a5053623626bec2a51af9371614d88dc9b870a944b14dc1854a25ea6dfc29f10f536f6438829f10b9361e6c388789b5b36b443b4dbb853e21826dcc13d010d36de0e284a89b4336844484db5898a34024bec2a512f936ce26e8582826714242628c12816704cc059810e9b630a944a54daf81460eda6d6c29f10c536ae26885269b5310c44594da7854a25da6d2c335094d368e2b385090b21368621888929b3f07e410881f697db0f2c2a9410997da04226cec2a110c5366e22689ec9b3300f418c470785521c1a6cbc301156d36561c985329b270a946c8c2970d5934d669a8686915333e42c185631151363e209889e9b1b036c1f84d8b92f20a5c48f4d89854a255a6c1cd8312f5361e14f88649b0b0a945174d83854a28ca670c50919c1360615286fa92db0a944b64d7f89462f026bec29b11c135ee14f87249af3091c1734d778c4a160a6a4c87d10d20a7c4664d438d0e1a5469ac29f0d0121b614f886c997b12f465e4d0b8b16342a696c5671a5933260488cc888b3107c22c400584420012054c39b1a6900960548024804f009c6a44d33868a34ca6a0cd411a8533fe2ac8cfe99cb04c46724d75897a32fa0d4c0890351322627a8c888c2f00ac30b46d1886210ec3684d7384ce0a3a677c17319dd35c62618171197d06ee0ac81ba9adf153c25b4d6d88ea13d424a4d6b8aa20a4a6b4c1eb1829359e1cc81ad8276116a0abc1570359359601c80d8946f10cc220843f0eb915b62b685630ad228da6b1c4d31abd358626984c709ba28b269ac33f1a992fb669a8bec9a7f027412d41099a6a2c340848b109a6b34fc69a4d5f89c2137440a406f812601ba6aec47f00352f062af8bc10b21356e1748bcc9ab313dc240836309d1355e12984ff04b535560ac81be997b11c465f850919792d065a086d7081e1b525a0c41508161b8a56fc04b15be0ce419f8b409aa7150c29f84029aa30c7c37b4d4f8096013c1fd80830102116a6a6cd4d06960d445cf4d4d971e0d5c5c945c1809e34e456280bb86a22ac2012c025022a02ea2d9c5b30b81352e249854d07b52b8e027804d0af212da56fc04b00922b7c1998ae29a670cf46994d49841601926a3c473092534b628484a686b734b41ad4d4586820d3457d4d439a862e441ac8b929a870d3c1a88ba29a830ce41a28343173534fe1a1833f068a2ea222cc57d08b134f65848335160134ee5258341148d34e600980071a6f15642ab8318968f0cfc5a34d359a6a0d541ab8ba29a6b2e741ac8b9e9a670cdc57e4d3188e61252697c54d0a8e0ffa690cd2115e934b62f3862a897311c424444b58972151c25a4c9f8786327a695c55f0b2134a6282806b06fd349e0ba848e99ef33dc0ce4d25820a031c5ed4d198d4e1bdc0d28678961f013c0258049161e2b941f38b069a1f343c2c443b3810601ec1db84fd0765343e2158cb51a320204041842508ba348c21585850ae6343c18f8d109a47013c026804b16860a1c5b54d2183862bda68fc21104a53476026804b04be0a4a68dc04f009a133c18f8b6c9a331a9c68bc4390d3d3456027804d1a2711cc25b4b6786022d9a688c6f708721b6a687c6e31a1b10e436a4d0b98de0872684c00b036d341e2a6855102d5089e28c847b0961042e0548115021505960b281b6835b089c0d64d058ab62f12681c2a5114934062b0858299ff0f0c67ec57d0aa533ee17f84d7091133e62af858299571254249803d195533de281858c96c717cc3094b53850a2d4a59fc5eb07e12cce59f828316652cee59d828716c532962168bf6884310846524cf5977e164a679c18d0a9e09e2678c41b192533be26a848a99db00740294ceb82c206e2674c15903d606e222cc0eb07860f5c1fe83ff072a1162673c16702d2154a672c46708b9338e065827e99c3159c2c94cdf8142309a66ec0a10262021a66dc397065d336612b84f309d1335e108815b0409335666a8af703a22d7a66ac1e50396078c57a46338c661882669c5990c5116ae25781be808b01142d54cd1807a006a667c47d199b15ec2a94ccb80160162664c521047d331e1ca832e99630e446584cc5859e099c15d4cc3998633143df84d51189331626f84d10f71330e46687bd09b2230a660c42d0b1132fe238848a997b12a465dc5fd0be932e6063827a996f033c13d4cb58aee1612659c4f30b1932c6178832a995f155462b431b89f614da189c313001a0c6a656c09900e132ae17583149953151c24a4ca786021222652c57517ed328e27a8c769943098413d4c9f86160f6a64ec0eb0afa100a64dc57d0521) (ReplayFast.packedGroup 6 0x98c132801a9bb709a46ed4ed3809a27ea732c57d01d63b0c1ff8085065530067698c009bb709ac00d4927854a3992473c9270592239a4f3c44b13cd1f763ee8dda9e2f1bfc37984470dcd372e36f84070dcd1f063e08dcb10420a8c4c24ea78afa0f2c1358552827b0f042268c00823b3a941528ea68223047409e811099ab33544a74f1581d60a32789c0c704fd3c462a8828e9e1f32742174f0d9d4a3a9c15282971d5f3abc47d4ea79d4e253c20989729d4f105c7534cd58ff60a8c44d48d5858e0b1446a40b199aa07a40f281d315dd02be05780b10aa53c2e2b984b69b7305146dc47c18f82234261fc28f187e0b6a6efc2a70fc51f766ef87dd12e5376e45e87b7055221da4fdc04b01020b6c146489d8ac227ea3f2c7c30fca376a42cc89d12a11f0e3e188589e13155c7824f079d1e1a62782c4f90b193bc6778894c9e0710444a14f0199f2160c152895e93fb157c2b189fc9dff12fc26888c893f3159c4fc4efd80fa0b720b9c17502e61ea277dc54b17ed3be6174832c946b130451a4ef78536209277ac43311613bce2bd84b29de30a9444c4eef8fae09e21dfc3bf077a254a6c3c43311350eae34a8d910d950e8e1d583a3010d35f66be8d869abb11f46ae4eed88fe06c425b4eeb9cde006a774c411113d3b9e18283da9dcb00f418b801903350fc62f683f09dc7036c1464ee18446024460c4b3f967e188247fc5630aca23fa3ebc17b0316006a3e3c7d7053e1f1a436c86d05360a94474489d854a227276fc8d1130a0a5c49248f191e224fa76ec57d18113b6e27e837e92db25b445b4ed9854a22526f9c43913ad37166f988bc9b7737141528dba9b8b371443a48f191e222326eecddd11653b5e21989069dab07f41064ed38bd61882712c433140133d667a860e93a338944e84ed18aa23b32374c4330dd139660b98e589d9f10c450549e58892112c4f24ecd819210ac1ec4ea188723a82765c4391d953b2621c8ec89d9710c44df49c188622702764c43111213b1e0ba8ec5898232fa761c3fd07fe116e1ca845a9d8301fc22e4ebf87922f2a75ec26119713aee11982310fb522ae1e485528f4f224c21988aa846f08dc3d34eb9806e047275bc29712d53ad62188439138d0af616e82bc939f08cc29349a7934e10e421d8990934f273c21f89a69d673a0c6698db49c4f0a5c4ae4deb89f634c26d0c4fb0935261e7138986937b38bc6d049898016006418a4987931210ec21889869313262421a89bc999b155c2398ccc90b3216414f8dea90b31eac15488589d6311e40be84989d5f104c48b4ead91f60a643fd4eab854e0a6c3e34ea985361f2a753c419128d3a9675288bd0826226a752c419082e224a47cc41711f13a8e21c843312c13a463e187e59d220a5c14c87e48f870a94153829b0f853a7615282a70fad3a6674e841308323a62750c43113853a7675084171d393a864db8411139d3a7e025804902093a7620489f09d370a6c3534e99881a26ea749c0c91ceb10ac73a83d89bb7376c43f48879d26221a74bc09704ad3a5626e84e30f791f063e088809d2710ec218888497770e845dd4e918fa20a8c4734e8f85361ac2746c42b0b113a2e2bd81b308e612ca620c57b188135ce1678d729d1315dc6064e87871e0eda742c44d1a553a0e28484c50a493a066f9829b054a237a73fc4b7096639f61cb83289cf70a6c4884e798a020c2c24d4c598aae31625f8c3a10ace1424263844b17e139de2388d750bea17ec5df85fd0c52368c69683e31b6939d62a48c0c93c311244f04e739ce610d421889a69ce7281c21d899e9ce314ec13a4e6f8af611fc2a94e6d941a10c450e4df39be625ca735c44d089227c26eecddd12d139a67338a07086e1e52733c431087a1e2a443c887086a22aa732c2a90f6537661338dd9015a0afa731c8ad086222da436c86d11013986730872f086e22aa730c431087a1cb272fc0c907b5397672e8939086a258272ec431087624da72dcbc70b0539660ba87a69caf1d44218875299ff099c67f4b8f86a60d341a08b8e9cab0bec1ed4e53887a198a728c973087a1d62727c47902fa12526a3c4fb1a8d3936066801a9c970bec05b83da9c8f391c3b3843b0f29391e221843d134d1d86723843b087a1d82724ce491272110c3a94e49887610f43a54e479342110c3c74e459c8a221c221872e9c8b10ec21e872885ef13ec17b4e43849a07d2720c9c7086a264a71fc55504ce15dc2a94e3d91ee10c447c476b8ed610c421b876c8ed726f421e876a9c77251421889469c7310d449a4e37938a10c44e74883912210d44414e3589fe16323d1c17502e61e8a719c441086610e43c14e2f886638ba718c433141937ee0d98dfa9c5f10fc4424e2d887210cc5034e2b92d20a8c4024e2985521ed2713c433087e10e44cc4e25886610e450447c185521f026ecc267057e37640874e23854a1f7a710c53f0a8212c270fc43f0ecd320e2258590861f126c24a830f190538761678e1b849a0b9a70cc43d1125385e1338e158af60a4a709c4390e5d38462be80eb07f9383e1d4846c9c1b0ea42974e0b849e021a704c4431315381e22188829c0b10fc3b04e03887e1d2a700c2a50ea937fe2a585849bfb099c16782bc9bf715ec6b942f785ee0bac2494df9862a12623adcdf71bf21d6c21d876c9bf310f422189889bef))) (q (ReplayFast.packedGroup 6 0xc7c380857b0d5a1764143860915e517660258049168e2b9215ac53f0b190ab622582e1009e013402580491a462d0c5838b6b0d5a074414682ad05820b3c2ec8c3d0d6e16d46108637184a306c2ee82b48d231a8422586b08cb70134025828505062cba08ac1090aea045432d8bfb1ca5196e08a857d0cb6042414d8bfb0cf310f4325465b82122fec21e8646822b15d4084811508721b7208ac11507d3042421c868a822b04242be829b1a2d042608486fb022a1b8c1f486910cb615f474d465b82121bec32d83e90d221544026804b05263a6a32dc1150dc6013c025867887d30454371804f0096196c1f485510cf30ffc20f86e88cb7152c1f4ccb71edd045632d869107d21bdc7b98d190cf2196c348804d009204540fb818d0dea07e411583e90dee013c25a850702121bec2b18287053e1b0c12686f909a236ac5b6861307ce35da32dc3e90dee013c02686ff0d4e1b5c75743e995be196c3538d190cf2013402483e903ed2b7e08486fb1a3219e40268049097e1bd456f8691031a07da56fc65b0d4e1bfe084829b0df5196e32d804d00960a341608d190cf201240fb816d022a042437d8adf0dea11c425f848b0bea17ec37f8bbf0c5230141f28df095bf042468c8679031a360434846d7809a012c35ac54f0a8e0a4a32dc04d00960a3416080491a3219e40fc811507be042437d80830102093437f845d0df21274041804f0a3a1424099851b07ca0f9c5d343e982da045408486fb0ac6346433c828705361a440c686f508e2122c2fa85fb0bfa18a425583e71be1088665d84aa822b2b7c08486fb1a3219e4026804b0092001c008811504421a4414d82a50d4e1b0c14682cf05821bfc35a825d07d2128c0fc81f70dee09042bd8d15033d0fa636b840515be042437d8563009e01342c18633182618841f48507094a14f437b846f1ecd088636b8adf02121bec68c867902022ffc353829f05061b0c64b827b0dea152c2a782208c83188c17d8f5c8443042437d8d190cf2013c026804b009207e425b82e50dee12fc59e41158dae042437d822105360a7c34886c31a3219e4040807b009e012c00780070202051c5908ca104fe196c0868185164a01b408a8b148443013c025804915c22b7c1ef81090df619040418081009a0104353828d16ce2c845ff8691054a1b0c17286ff08ba2cd45a1808d0442308c2278451182d2d9e08086d7809601240828b670dae2da40638f6a96d3042437d800f000e1a4406c82a5028e1b0a5b3c04b0092041408486fb019e03243488bdb1d36346433c804d00960124599c28d084b0b940fc4109821210947b446e98dd21b5a084c10915bf013c026804b00922b6c5968345166110960848d0f1a3219e4040804f009a01241f683e516d210ac65a86a7050a2d842128f0b0dee07e45b682dd098e093437c44258dae013c0268013000e1bd418c8b668213042465a86a682130a1c68d8d190cf232d4353804d009207e4041808100f6013c025828302120edc126852d05ba12d45998b3d093e1bda084c04f0092004c003810915be10ac21283190dc63c2c6a84d1b9a3219e465a86a7009a01240fc8081009e012c5a2828316720b745fa824d0dee131c37c4d199eda1bec0e08f770b0e1b8c7bc85730dee346468d4f799eda161437d4f779eda32d437d4f6d854e0a8434886a704be300c65b8f6c9eeb13fc12385309ee71a9c68ec57b1a393c2e239804f009a3c2a7b8c22b05cd3dbe65c8f6d8dae3dae220865a9ed3161c3714f678af612ea7b2c3df16821b7420386fa9ec712bc0dc4e3397fe067265ec567197933261128cc8800b0a1c002476b9c661daa647c501191d009e04580269ec315dc65240dd845203725f5c21117d52f960178be49ebf06246984f5d8bee123a7adc18504f13d6628385249eaf028c61b4f5588520f62319c63319f12f262758bc909753c8e6a08aff1e462c42076c0ed07fe24cc1fe4bed9bb62fb27a9c0e505253d460758e110aa2326a6f1c3270a2e378a7a7c1bf03f13d3623980938af606cc73f4071812601c27a5ced31a853d2623b8309092538e671c8937087e2512740ce811b593d1e2a7854705213d160d7816a9bf3039c16d49f98abe27e2655c4fb08ea32ac6fc461b89f634c423981b31d5e063c30d4eaf8af612da47cc8f91d5d39ae0dc828c93cf145c6dc49859cd6279c5034925924a26127a1c4fb1e8311d424a48ab84ce3b7244ec57d115515b62b6889c8f5f3d0415482a508761eba7a0c43b1bcd03060ca80c09bd337a44464de79bce21ba79fce2b116537366e688749e7b3c843ee4f3b84be333a781c4171e0538e62198e389e4f0c241e283da9bf33c9c6fc4f39906e10e441d425380f6094a79bc2eb003537e627d84751e3a002c00c8df881bf029c06f4f3586420be2799c39708053cc606a8f2f87b63cb62a8827a91f3106447c4ebf8aae2fb475f49f98ada27e2795c3a919593ca6077829292670e54195492592660b0c4924f2788ea13ec277815b1e3933f612f8cfc9e4b0aa414f87d29e470cdc5824c3f8af630fa060cbcb1e320302473c57b1bb6154a46ac8d511cd257627d8f1c8fff1ffc151895c9e4310e46e74eb5924e21cc3ecc2a70fb1373e74e8dcf10e1274675a89d09e3f0a4c05a85528183030413d4bed8afa2fb278ec20509dd3c6e060801a9e33) (q (ReplayFast.packedGroup 6 0x19640d183eb03661e442388509197a12a430185f90c76184c6d18ce11d06149c0948223023605d4630872e87d71e543a0829b0e5e09fc07f81fa87cf04241f343898712145427443e18a2a13aa1d5c7531e821e3c38a82ab0f2a153c2a382790e5e0a6c3a083ab05260a3c167874904ba0f843c9824d0ba50f862a78edd0ef6151c14782c108de13441f0847b0f210f862af8ce1026618dc31c82cd0bf20f8469643ab8e2a1d4c1558f410f2a153c13c872f05361d04237878f0abe197432c81a303661e4425f83ab0f2632f428481750952180c2fc863b0c26368c6708e830a4e0e040948ee087571e3c0d98791097e068c2a7846f0a9a157c084824d07d612041d5832b19f2188c31485f70c0633ec25584a90ebe0c7c283877b0a6603ac64e8c9b075a30d21f5c4810f1e1e4425f846f0a9a0eac67c85150c4614cc2fb83a519f61d7a1f3c24d0a6e14c40fd838f013e31421d9c2c11ee10eae20284111cca1dea1aec29b0e5d0d6e1ad858285570aac3c78ca90b090aae5fa87910ace11c41d58793049a14dc15585850b1207ec1cd86050aea101402885e70ef6068418f835c87572fd43c884710ace12f428483ab0456090429387230c22184c30785f70bf22efc6ba84a919c205d4141872f18c21d021d5cbf50f220eac31d8de519c10eae28484bd08e217ec30182ad8b32122469683330a490aae5fa8791049a390c29885850346141c2ba84ad063e1dea0d5c18d18c1068626084d70f222fd43ca416998720a320abc10917ea1e4417382c1025e04843c985371eae14c2090cce1186635d208dc09107023062086c92112fe0a5c465410798920e2c1fc40ab840a05a4274405d88621afa023c4390211003e026804b008d000e02e800f00061014041808108ba0454084804d0096041c152829b01560a9c084804d009604341468109009a01240a382e503f2046621e8642821b0a6c0a38678820f013402580490d32112c08c8107021a1b5c34082a1167610943344107809a012c3438107053e0a4c3404119809a012c32d410d809e013461e86390c4a12dc6038692820f0134343829f0d02099c4fd40ab8d36011e02389fa80bb003c346804d0096012415282a705361af433a8b330d41003e00786e50212000c2158d0c801f0454084800f00ba051c729405d809a012c1d58f4b008f099c149400f80060424687842b08961bda001c04b0092041400780030dce04540848047081e30343824047801e000c34c80830102117408a804d00960ecc6878b7316961c1414382a50d621b3c0648d73021a199c35c8b4f020e1bca007c6f90007020c040845d0212003c003800301b2011c2258b0f1a1e3d940258b4b009a2dcc0e882870232046c5a78b1d011200743054047801e001c00180d902120454346805d008e0aaa02ecd0f0dca011e15281470d79000e00186e1019210dc32a40038766343c041808108ba0454084807b009a003c30480030dde0324331810f02a60ab402383e716e62d3c14381070d5a35cc35b4047809610345a540038c122c3c2b481090102013c026804b001e103c5d08b7316961ba41f586e300ba044c0878b4f184a16f40d082a70356011c03a80030c1501762b48109081e01345b9804b1696013c5d083eb0dc61ba43048b0f0102003c00880c90c96043c5a78121015630942db85bd0b7e068402e8157055e2df41538005040a27ec3218241170518262b48d0f0212013434a868f081e0f045b986e30d02182406486468c131a3c040800f0226043c5a781070d0a37f45ed42ab97ee182208ac5490d461b0c76686a30aea343c08485770d220aac08a857f056a372c22586ec8d8704545ed46a3822a2f6c08482ab0d46105408a85490df61b0c5fd86ba8df7101463c8b408d87042415586a3082a15f414f8bfb0d3d1a8e08a8bdb05561524361840518f23d92155c6a30556343c08484310ddd1a8e08a82ab056a042435186c30aee15d434886ed852e1a32361c115056a1a54372857d1b211a8e155810907be1824084844b022a0aac15a85770d320a5c35842b582121b2c68785750d850aae08a82b50d0e0aac084857f0d461b0e35e844b0d9d1a8e2be8dd0856b0a941558109022a34d42be86c30d190aae08a804d00960ad4152829f0d0215ec146869305561a6215ac04d00961a1c14d869b0af60a3436386cf05570b042658632822b2b7c08a86fb05560ad40848ae10dda0a6c35146ed8de63a3c1e0857b0e06300460346a382121bb421886a28ddb15ec38082c10c66132c21886ec95c310c43704adf8212106415a410d8102003c38082cf028e0432380c04d00960a3237fc439087a194a37dc11507651be608486f788721b7a37ac3bd07dd0aae08481150d1a020c040845d0d32112c37a804d009e2dac0248b0700962d0c1708011050e0744340866905560a345bc82cf1b3e081237ac109022a1a3434c844b0106020422e82b5081e013402580490dea2bcc1a286330cb70b0432d828d0d011bd62ae804b00921ba4349857b0d021b8c1f58ae5068a1a0432d86328dd312946bf46e38cb6301414383f0856b045408482b50d2a1a3468786c388961a62353c28516c1176619c8b9687671a9c08442b5822a042415a83b30bb21a9e78b844b08921b82304c70508961b922ecc08301021174084804d0092343c38286e5055a) (ReplayFast.packedGroup 6 0x16be051846c8b2716ec28d453b802e03c2266c4cd0a29137e40a87bf02ea1ea20b7c16f02e22312266c4cd09be204c262881089bf12fc2688818899b133426c84df1455145628a881509a6207228ac4e109b628ba256cce70409129e0f4805288df02941da442580fa02141da440385062c9a1f5c2870d4d05860b081b687cf097c01c827a860713ec64c42b1897e12aa11ac23511ae0a9442d4235853e0a6c43741578562212418183e70562212411a8157104a135c2658843108a13ec6a38473053620c40498f490c350f9e158884902ae209415387a4846b0ac442482350afa20c40ab8ef6846b08d43d282b11092055c412867d09ae132c26e8843108a211c6f5818f053620c40d983b3845a376c76e43ab807a067a11ac2b104690e0628b84b285631624158842b107d0ac62c48439085a21020abc2b102ae21241b788430b0a15cc260884486df06341aecdff04f1055e1588157108a12fc2628843108e063427d8cf30929055e1ae815686c33c6400d80bd04f50d76158818d1bd60c0e26e884685630ac441887a506060a84424430397ea1e94267884485630ac465a884885630ac412f8c0f02ad0ac63d284cd108a15ec3d28585046b138c424422d88fa0c9425b415789ae210a094c5510a960ff208dc55b1e75025638a8753012a055c094811b0f2a08b411a8792845b09341164235846a13dc3af42358f2208b4115850909ea1e3c23884bd0a4e18442fb82ff091108b62c4815d820607ea08dc09509ea04a43c887150ea602540ab878f08e213cc3c984c50a12046c0ae84f909ee17dc391875f091205d4181872f0eda0826067827e82531c5404a81570ea62fd43ca8129049a386c0fa812f03660b7c3a08be706b904a604a84f50e2a1d4c04a815717ea13dc3af84f90e461e543c9878f09a2157c17f839f045a14a411582e7058204a42c18ded0c4614ec2fb85dd1a4e123c397820917ce0ac43a4412997ea1e5411a872f053605d40948740845b134430886130bee18946938583046a1cba0b3c54b04f105762af86110c6e36ac1d9859282af1d4c0b3822d02ae1cbc5fa879505361d040ae879302da04a65fa879509a2157c084813f029a021c1f581290b0505762bd81b309fe093427d81f9005e03e40cf815d0525059e3a9816d0f22059c3c9824d09f61e3c08d8795196a162408182cb9aaa07e20b3c7910ea605b40b38795023608b20b3c16d02ce08b627a878e82af055c3ca820d8b0a16242a5810104f5055e0c6878f09ae08d40c6878f02da33e4094c6230bee13dc24782ff0ebd046e279879302420ecc0d040958ea61c5408d81290e5e025411681570a621e4a0abc71502da06343c7822d02ae1e541658791197a048410681a305820a0c3bd87410afa097c14742cb8e2a06343c7816d045a02540c2817b02ae1e542af82ab0eda11ec2758bf904090aae2688301082e123c5e38db2845b02540c6878f02da0424115824d03d61e4c0b3879503421e4425a847b18da13ac1788cd70fae02f465041a18a1235d45b18daa82cf2fd465a87910e8232f41418120812b141c0c6878f02da059c3c88bf50f2a157c1168793027e2fd43ca81a102123d5c11a8db30c4617dc28c848f012a0bec17f837f0ebd08d6202841708221db43bd80cf192508b65fa87950abe386c097823482cf06840b38793049a386c0ab82c105561e520b3c567034211c465f85f50bfa129c2fb86110bf618a42928527067608ac6da81570f2904a608d87530e2a04a40b3822d0f250abe2498f1d06e232aa116c109045908d61608234855711c42af8593182618dc31c85f70bf236942464235849a042429b8531071e141c0438593075a18dc3af85f703420bfc247422d849a04fc64c8f570a6d059e3a4825d02da1c54084851d0b8e1e5414d8741045a059c3c7817d031e0aac16082af036604fc3c8814d098a021c11a877b0afa323407585510a9e376c2498321060e100c1d8875f07320e7c5d64235898a104411a8bc0855f1e5414d874102120a34072801b08ee3d24249876d060e37da155c55f0b2618dc2eb84dd04ea304c1e880b7080a10443b68c930ef5059e116855f02da134415582c102ce164a155c16d055e08b4268855f02ce0aac2c842af834606cc65e879085573c543bd8235889a1e0a116c5070a121e440d9857b041f11ec25941678c6e18e431d85f70c4a16642478583068e1492094c1290b8e1e52094c753055e05b414d8741059e331413381fd1c361e4c6fd87910a121314646877b041a1e3c0948166841b131473b4129898a142432e865903121c8c1168235041a3a0c2088133178204a41c085ae841b1d0432e86590c26183c3128bbf1b6a33846d18405088a04a47a882cb0ef6177c227807882cf05b429386110bee172c6ba878f03120834391411b8ea61c5415587950abe3d043c783ab07ce1e4c268811b045609041258723084a1d04630872f02ea059c66281fd041a17342e786250be618642c18d27068e14a20b3c7230f26083c30885270a0e14243c881b30af613ac6368bc9040a059c76e8be2841f05d42fb85cb1a4e083c17d805f06de1d7c1bf83b706c20df2212c2ab0f2a0a6c397827f019e1daa08dc7531e821e3c38a82ab07ce1e4c08d81f487d715ec202841708221db43bd83c301d60c9c1ff411b8f2a13442af865d0e2a)))) (q (q (ReplayFast.packedGroup 6 0x166c2da872f01f629aa380c5570a7e151426b84dd1812247412688e08bab155c2a284d70f9a1f7c1728c8c89b309cc5698acb150e2f641ab8a4a824b007c1e885d5024a136237bceff1182131446144d98d2a2b4c05085570ab6135c35c84dd118504962ea83d1003e136405085570a8214fc2a2858b0ab6049433a8ae309ae1374461852f049a145c43c8c4d19be0a7c14888648ceb155c2ad84d709962302092cacd07a2007c26c81c101f6040c53c8a4f014e023c31a859b0b6a038409282810cf22aba2eac3d1003e15542ad85d50cd323343348675159a0e8421188bc8ceb15542ab855b09a62312334c5550aae156c46284d315a5175600f80a10baa1a5435c45d58aaa156c00f85591136108c21c88bc89b302842ab85550b16156c26c87bf118a17542118103117a136c5668a4f074207740e8833f119a2a2c54c8ac50a5e05647b145d58aae15542ad85d489b302842ab85550ab613642eacad30d2a1ae466144d9814214fc2a285550b16156c2a184d90fca3234604812f17e6096c297804d0baa2f841cb8c9c89b3040c21180fb0aae15142ac855b05ca323438084d90542104c3dc81b709ae0c04005801906322aea26cc5570ab61eac431886509b22b3452783a103ba21a433a8a8a803f0f442ab853f0a8a15542ad86691142229c00f87b3124e1364150887315a6217c17280fb0521007e0e085550ab619a445386f701f6040c3888acd14f2293c053801f011e014c2cd85b501c2049414f8aaf05ca21ca388c55b0aaa229c2ab870389ae228237bc55b0aaa229c2ab88a107a2135c56946698aaa1564334868d93761a340a4843913e119a615286e504e60f442ac86930dee0b944a18669029210e44aa46f78a7e1514148828f01f607ac54346e58aaa1c0c37280b90dee0a9c0a387108def051c34646e58ffe0a943ec469385360a9447a88db0172051c39e441388262a3c1438a6e8cf304bc17282dc8ceb091c0cc4413850a0a0c53643d1880a0f4437b86750cf21a4c37280eb08251c062aa85590ab61c04756889a8e03156475585590ab6217415087b08df70a9c6ce46e5880a1a5437244138aaa15642ad8ea508261c02372c53f0a863b0a349c53f0aaa156c2a181470fca03ac70883ff072a36e233cc6f707a215542ad87030e9e19e40a387dd082a1ffa33cc3d10e061bdc33c46758dee10142aa85430d2619d437d86e48e9f15642ad8d8f111d19e633c84150d191cbe05380e08def053c0a883d1080a15542ad872f0dee1f92397c14902a20f442ad868d124e19a2382c5550ab61f92381c5550ab2156c3f889bb054e223a380c8f905320a6c3fd44138aaa15642ad8ea50172104c20b87948df3156c2ab802f033a056c0cc858b0c2e2f6410d4095812a1e5a1e8c3d10b03051c0a885808ddb2aec374c03d0d8516062ac876a88b7054407c83ff1d310f46376805508b61b0c2c083d1080a14fc2aa85590a861ba41ff89ba8b03101429f85430df2105c37483fe88b71bb402b804908b6160455d8335068e2b145668bd507160ed40a083a28ddb101405b810507a21ba62aa85590ab636f407586f9137517261ba85c8824b049406f468d8aaa156c37645a98aae156c34688a088b7116c0a8845b0b52101437486930e020504043470188a60e9c23646e988b615542ad86f9114e052437446f98ab23c0c2ad82a5082e223a37bc1410a861a4c7088453010d1bb645386e98aaa15644dd80b90f01116e202853f0aaa15642a18e990dd20ff41ff84050ab2155474c869508b51ba62ac85551d3203ac2ad8f0d0ab21b9e0a3876a820f1a54349853f0a86041c04345a9829e053402b8405016e15542ac855b1d3217ec78645818d0a16a42c046b98b1614bc349853f0a862f8404386a7872e0fe22d4c6a706820d4c1ac834d0dc61ae42d446e38aae156455a8a49157e1afe018860c8b5310142d486bf07161014370c6930d2a021a361c5570ab2183235fc4050a7e150c07c83fe8b531a4c34a85a9148d1ae62ab855900ae291452483ad06250e36042858b071a2f82353c6a707a21a8e2ab85550ab21a8a353c5570ab20f4426b84dd13a91a8e4eb84d313b91a662ab85590d32131426889d28d33155c2ac89d5097e276234ac53f0a8603a409883fc8d2714fc2a1804b009e0ffa2c0c5550ab2156c2c088a7137602e43c085550ab2052474c468d81721df2312c6250a5d1a1634284170d1a1554342855b0f7e02e438e84130292203a346c4db0d191a462c589e70a5d1a3634285570aaa156c20b8413118a287405c81490f391a162ab85550ab21a1426d84e313ad1a162ab85550ab21fdc26b87fa8cfb15642ad877f114602e44dc46798ab2156c3bd889f017226da33ac5590ab61b5432a80b90d1919a62ac855b128621cc05c874e87f70c9c1fd4667982a06dc0b182788bb7002c2ed465d8312140c24a465b86160f5a32ccbed003518961cc8cdc8c37186c6908aec8c37186c0e681c716b1186e5ab81d916bd18663c884310f0d182e1e185958afa03ac1ff43f18ad20fc42ca4407877a15a461e844b080e0fc2038c02b00e118261e18c848c0b33c420d803b07ad17ee07581048beb140c7af45e787520de22e9c51318d9173e2a48f108b9b0e2c19745c78b8e07940ef81d316a1171e2e381c503ae2d7a2e3cb5903962d5a2dfc1b303e9) (q (ReplayFast.packedGroup 6 0x150429f8545048a091c27f8029159a293c382852d0df2185c01684b1043a2b14675833515a603f414940298aaa156c12282470fca0d3419b801f0a8214fc2a2824509fe00a455f8a47158214b437c861701fa12c41498ceb043900a6140834d003e15542ac84ff005a2924525852d0b42055407380290d0905562a080a7842613aa03bc019001a342a03ac01d0112047c04285570ab20c4c17486c306d20ca401e803b03520f7c2d380df0b3a29840f0805280cb150429f8a7714ea29c42968bd70d8612cc00580a7036d00861ac801f0aaa156403a8065006e29c455b8685040e16dc2d280770aaa156c122824701b6008414087e480ef155c2ac8abb062600dc1b481a914bd00862de85ef0bc216dc2e1801f048a081c1ac807500ca084c10a8037153a2a0c55a8ab7004205540f0852d07ea05dc55e8ab9098203740978aaa80eb2fa42cf8089003a129a032c5410a7e091412484ff14aa296452d8bd70d8614b4259803d0e8e0872014c11f07be00b403280e30052297c1a88a3880cb28f41a88a78805300a417d802d003e155c2aa85590ab609141248247040e16dc2d2806500ea0bf417f89d71d3a225203ac1a91492050430f40658b7a17bc2db85a509fe081c28e836906fe0df403281a90a5a32c403a807714a21274286474782c233ac053c5550ab2029c342c141085d029e29f8545014e0a42016c01f048a092402c802d001a00c43a3874914c61a143884749848a007c1248059005a13fc0068747001614fc2a285550ab6091c1a687490a5e2b2c7b180fd05261f923a4c059001a16845e681030d291d1e5668a69179a0f7c1e886e582062b4a00fc245049213fc1cd852f0dca0d24199834b158a293c02c802d001a29a400f83df1cf91b9612286e50c2e1d1c01b8abb06ae291201bc0370d851d1e1cd872f81c20cf41ab8a468dcb13fc1cd852f0aae156439783130dca1d161bd84e704391cbe55d835706a62914388c103156d1b962ab8559062600f4372420f8a26083a0eec1dd16ae07a457441dd83ba077c57a461b857e04d415d41d58982205a0e7c439087a1c3a0e4c61b039207540e7861b03920754575470191fa24b416189508ddb1eb43d187de8393186c0ed81e103922bba0e7c1cf15d11ba619f833316011b9618c82eb06f51a9e1a48b9c8d471104221898c8d33152c2a784b08d2706cc0fc4691868a35320eac1d503ce07845a8468d8a9635ba29ac5351aae14ba187c501061d19f628084928cf3061478946758e4e1d5c677870a8cd3251c21e874c8c7b10f421c876e8c6b18d421b84330e8918d63a384411255186630c892f087a1d1a30cc43708621d222dac78d087a28222d4ce57087a10dc4b0418188f20604647459b897613665f184e8864f10cc4a941258e5210fc39540e1949e16d45664091988606a200fc0910aaa1564346801f0b1614dc04883d101c209cc092832715a504962c5853701c209cc2ab853f0aaa150c3518125020603e45658aa507fe2a1c291802f145e1b0c6cb412584e6162c29b812506ae2a14209c35106ae0d1455a86e9157d049635185570aaa29245218a3f0a4628bc180833d148a1ba452340e18aaa156c334409181220494070855b0ab2078e0f18870828b21c421c887681c3104c28e829f0552024400f83d10a7e15142ad84d9124e217c0708ad301f6051414944d987a2156c26c859b09ba2b4c56684230742218a2cdc53f0a8a051460444d98a3a156c74a8ad3159a0e8421187b6828b0f440d986750289104e1548091003e0f442ab858b0ab614dc46187bd09ae051656981030dda05b40fd4091828a0a94092801f0aae162c048853709ae25da048c145054a049400f858b0826024429b895a88270a9414d858b0a6e2392048c2a504e61514646809101361bb20a2c2a5053604942ab85450ab2104c4ab88e11292323405c875509ba0514048441387a213445698273064f040c37641e3886621d2092c125003e0b9c170858b02a205340a381e3012214dc26580a70cea1a6405c8618812314fc2a28c09009a04bc00f83d1010e024420941e3803e0b9c092814d064e13641e882e101232b4c5548acd0206024452781e30c6a069c66443278aae029c33a829b0b51029e09785410a7e2b8c0438327014e166a2d4c4cb09ae246a2cdc53f0a8618f226cc125003e0b9c16083d10ab6304c783801f05ce0534097808708270f4429f85430106104c56a8bb10d4d104e07d8ad9010614fc2a18bb11e650496209801f07a2162c29b812515a5104e2aa855902a210ba092c53f0a8a156407086e5028e1a4c09281b318720a4a092c67d0d3212fc2d440e18aae156c45084d11149023e5e38d74803f0f4409284d904e6007c07d82810cf2104c6b48a6b050a2a0200fc59b07a2007c09284d904e614fc2a2855501f6040c376808f01c20a4c356869081c302842a0853f0a8a150c0268d690e0233a46468c9d014f2ec4258408f947e2a1453581e9011e18d40538c1d01c11a462ab85550ab2247c47d84c109a602e449089230d221d0a380c04f19d235a41938cdf19191bb65668a8b149e175619f834b0dda2b122dac33f1589166e1e8812509b2040c09282a705360f4426c85d5159a293c04786350b3616d439780fb14f1175609282a7054a0a6c1e8801f09b209cc2ea870103d628fc542808f0c6a) (ReplayFast.packedGroup 6 0x940b18e7e804b107c5f1832d1cfa10ac21484050a9e152c2a88559063a013c05f802509d2174c27c828b09e2322425683db04c2099c17d8e7300720adc1948123057227d2194c5650abe241215cc1230b4e21340ba88a4856f240414d889e8073158c1e08431007218842f583ef089a178201cc5831b66135c50d4025883e2f8c1968e7d085610a4202831d004a281c01c85d30516322450287ff09ba20441ad4025883e2f8c196804f017e14442e98be306520e5403f832d1cfa2f34012412389ba0e841ad40258a9e152c2a88559079e13a427c828b09e20e7425683db16460adc15c8c2d17162d3458d812300491446027841f017e2f8c1968e7d085610a4202831d05161444412478388861e0a288c54f0a9615442ac84e90ba613e42788511095a0f6c13382fb102223fc26e835a904b261450b481187420e7c4cc47ff94020bfc4cc40bf817e39323c0c0a30f011ba62b48c828b3b0cf437440d98ac203621c4c4f30711151e2a0854683c302940f0421384263a5a2bcc5790b39039e04e80e68657029419545e789fa179a305c41f0c1508b62bc822c8adb15fc2b6460589ea31722e9c4f30ba517261e18604813302642e447fb80922f923f8c26b1e3d1f662798f1c8f67156c67e456d8abe15b23d8c2691cdd1eb626b8dd48bdf0ba417983da8b672f8c6ad837a821736ec6ee4025821616cc01245498a9235aa2a3c5470a9e17ba3d5c22b073614a22b8c4db0ae20c7c23881a509550ee628483b88f530eec6c6850c8f4b2cfc2c1479597c631523c0c38f184d1dfe1968ba28efb11c4653476d899e06945b647579a921d5c47282a512451d5e14b829b13011d3e4368ede83c30e3c0f043e787ce0d823a4c51b09d11896312853684eb11ac14a425d84ba09d23a3cefb04f11d1616084451ea11c16167826719191be627a849a8b872ffc63080cb189d122e0ba85f70bae39c424545c18b861702379c30105fe263a295c52b0b191a16260831f1749189e17a83288c3f005400c8989061e0c620dcc1ef037109f606783d90aa20f141e387d704f9046e12f811b1dd502b6056810e8bdf0bd419645e39d0237122f0c919117e0a6c514439d87420e744ce45df930a28a22e1c1d303b916f66b085bd09ae132c51545bd9ac216f451745c183ba07440e28aec8b7b12146b08a348b4f117c26b8e5a8b470f0c1e280928abb13fc1238536894f0c341ed43e787ce31820cac25f019609f201cc5630ac215942af855d0de628244f489111422065445a80eb08460a9c40381b3178638441ff8edd051a114c1928ddb00aa00e466f81f2832b157c2ae86f30ac627a42b289110ac228440ca80eb0846167c0d981b518c2129c1e4832507fd129e01c84a68b3b11f419284b0807300e40178104894f006c05e8e32832b157c2b08a110aca24442b189e90de61574239859d116a03ac21185a3064a31840ca84a68b47097c1ff8ebf18c1167e12f8edc8b3b157c15388070abe15845088565122206cc2b189e90de61574239822d0b3a376c0c781f70062125a2cec55f0ac627a42b28edd12211646282821e8b1f278c2258a028a2328144f28a148a1b15242a882908493013412444a783060d82250c3c30cb5127e20f8c9288bf135c2474413827611721face5302110f3600d8bbd1dcd0e0e7168e36866326142c8432b8a5a0962158c51b072613ba145c4f718d909260ac811e8453103c20a894282ef027c0bb421d814a30da0f0c52d076d075600c832a835312bc1cb8330816b0134145855305da02d45de83cc82ef2f3c006805882ab04ec22f41358092311a08fc2ed19a1039e0f78d0900b1038e6c188c681bb235449240d988e20ac2053ca8515060db452940799bb6326a03bc0ef0afa0ff203ac4af19b501962ab855b02b2067202dce230f7100a601d80d8804315542ac83a71d31007e00f84a109462b1a00fca9b093e2a4a00ec2450492007c014801d00422b3455a8abf068a2924016c03100b1008612382450052007438285410a7e151427f852d0962008455d8ab106820d1455b8a450c2e03f401682928043007412382450e0a155c2ac82491a720c4c5e983a507520082016cceb19d20872010c02d00b6008469d405b949e2b141a18ad2805b15142aa85590a8610bc7878bdf1919008629f85450aaa15642a18359068a021c56080e71e1e2f7c148401d8aaa156c1228247004200743f2402182aa00b4014801f0aae156427f852f14922ad42098313006e1d1200ec54109fe14b405385a10a5a00b401485410a7e091412484ff003a29143618bd71ab603ac01e84b3043a1d1c34a401d8b420e2c1408029048a00846ad8be306522954559805b003a01da010c15506b2047c1408029003e091412483df01de019401080e280b705541ac85a1071600a400f82450492081c313813500ca008403a8c2514f50076108815506b2168429680290a8214fc1228249040e007455e8ad517ae356c25980ef0e8d007600e808900b6010c2d0811f0502155c2ac838302ee168c03c851106d2177c2f183130c3e2adc5418aab08ca078455c80dd0b1e07520bbc54504522aac5568d5b07ee326a0aac029003e155c2a0855909fe2aec56683130a5a0dc4274402980520d4400f8acd06722b141c58247048a1c142e0853f0a8a055466f829082ab039c2d04029803e))) (q (ReplayFast.packedGroup 6 0x107c0a985651e2605b42d3404f831a3c4c325820906dd012e007805d0082045404086ad00960b5c35b82c3010606241a282c8809709845fc8cb907d50106007805d022a00cc769804118062fe41f5404197ce347420282a918062fe402086db08821982020cc070c4617dc0208643088219ca020c16d031a3b1436c84410cbd00ce08a805d001e094c7698ca117ce300c5fc83eb1a3a012c02685490dae1ecc15483e90066105c20886d48067012c02685490dae1ecc01984410da900ce025804d051a0b0468e804f0092010422086df0ce61b6c31f8c8109960c7c33f80330c66304c5828b1700c60184228844f0a1630a21f4c04f0026001c32186530cc219540c68417063e0c6432f83011721094e1298115009601240828149019e003c1f4805d07d7198c22086dc87d30a7c325836f88821a7a129c11500960124692411580ba013c026804b1a8615241b7825307d2000c08a83fe87d3052432384370d1d094e02e8d43001e0a9412981490cc610dc377436f80ba350c027836f07d6000c30583e887d710a434584330d1d0dbe007805d054a094c21486dd08661bba129c05d001e0a9402780030c160e0a02ec4d100b9020e027804d0096094a02ec08105ba013c026804b00ba020c1648189068a094e1f58b3883130134025804915e20a1c56e4083809e013402580490b760a141418adb068a2cb202ec00f01020b7402e804d00921aac041866b0546170405886810326094a041c36f0b12161c216800280bb16242c285730aea0174215842d1a210176041804f098201742dd86b10d423394342842d0896042202ec04f05922e2418f86a0801f020403d804d0092003c36486410bb207e412c81890d8a134c02e8cb50d360b742dd82c880bb1b2c02e86871ba2193c35e84110096013414682c1001e1b243678ed30266385c363464f809a22ac76944d181020134025828d0a921b5c71f82da80bb1904327818d0d8a05b42688e9f0cde0174084466f801e1b24211842d08521af436586bb0ac60aaa268c0cf018e1342327cf1304121342320c00f00f60134024866f04b602c22ecc04d009207dc2e0866e8b7701340258593850a0a0c59842c9809a012c15ac84d16c9003e15a857f0102012c2c986c70996003c34d8dd10d0e16ec35982d70d9e0b2459e82b50b261b1c2bf800f1ba21a1c34d85bb0d661b3c164808105ae132c026828716c916ee1308bf91972134635d84410c9d003e268800e8b271344027804d0b75136e040807b1972054a268c53f19650ad6040804f009a012c36582b508421af426885730aee0b74363869b063e0fac59c8283165913463658ca5056b1b2c15a8584897b11c425e848887eb00ec75c4393804a3a7c0a8841f000500962ac8cb704fe24945ff85510a96153c132816d080a10a4215841f07261f5c3fd8025028e04241fa804d09a215942c1859309b515962b185650d41164e31185f71caa123a26dc43d0cbd13460fc84b7049a16f21c9c925085232dc2a88ee7028e136c1c98593073a13443b04593924a10ac2148cb70aa23b9c47f439397fe2fe41c98e1a89b732dc2a88ee7028e249421584291c8e32dc2a88ee7028e249420f8bff09b6158c2b288ed08861cf226dc27f031632dc2a88ee7028e004c4928429080a05b447e87610b0619043e6416582ca32dc132855111fa033c13f83db007a006c7938c6a86cb0d9426784db14590d9640a84c1103502a60548b0d0bb22e7a0b2ccb704ca23f4067827f0322006c2f780cf04fe059410b8c0a82cb32dc067827f02ca099447e8191029a0b9c00d854f09f213a41b28c2682cb033c5ff827f10da32dc0c88bf902ca0e4e09f82de82cb15640b281bb0a9635e42c9839317d60b9a0b2c54f0a9615440b284b6924b033c482ccb7120315441ec44ad895a13ba2cec2ff0b4d02a6054859d161123fe0a38e4691fb098c65b48f98a020c2c6a548f58136040c01683dc892b11e40ac849491e3162c29848e98b1614ba409c5591d322b4a28ac51509ae357c271881291c3289420b89cc91ab10e44e047ff944a10c450941ed83da1ffa353c3370d4d22fe5cd8ba306662ea205ac0eb016922762be83ff1a5e154432c48898fde26cc26a89ac8653158c19447df91121dca3e6cbbd07b5196644e86588eb3097c148471d87822512385c70b123e1f3415488e08e171c2c40a829d12f11c2e150829f0fbd1c26384870b0e6e0a843ac470b853a0aa43a147098e121c7414f870a911328dc221898e90ef210439a486f9bd224fa241cd6500521262177c43b08860252100c4f909060804275420384060bba436c18504fd0e761ce8765087a2692432c98d060226a2431c2e7029a309a42dc28716a519a63348bdc909b0a1c59e484999422ffc16c48479bea110470f4845814a0eda421c54b0a9e12ca420cdd70eb120fe10084831e8908f601385b9047920c61e1849f083e182c05f881185d20f5a3ffc09b0c6102660c482451b420c6c04c821e80ef115403b47e789ae1f7a3a9c4d712c519a64998d2e8bc323a415087e68a2305e40c3801a879f2fbc0144089811233b21cec43b08861e4a1cac669088210e43a9435b9276222215cc81512f20a8c46242b79bce0a946ca4235846a23c2145c2a512e1058e4bb8d851185048e4618d93145d00e66c988c2804b153c2a5841f065a) (q (ReplayFast.packedGroup 6 0x1e6422089d288cf132c4ba430f8996135c0178083061e17bc320430f89ae00bc187445d854a228a041c151010511564df84370edd0c3e32f8a188107191c01787ad028e093409f8455061e020c29b44558c8e0eb464c8147010713f40414413887e2722201c8b7054e20221d6c02f0f5902ae05584ec805f00bc0a88403005e191c2098295075a0e02209c02f0c8e051c20183a50105100e0aa8646870304fc04342d59e8e12c2148ce590f69092603e8ec082ab13cc289852e829f156408a838c82730b5404340d78b1614da017c66f04be32dc017408389ae1d82017c0d70cde053c2bd864702aa145c017841308ba04e43ac402f805e053c06b866f04be05542ad86470af6145c0418249036a15fc217838107ce0bb422a8ba1066e2e62124ceaf08fe1a120aac66f04be156c2bd8155036a0f9c23e82f50961055612f855b0af612d425982f508fe0f9a06bc66f04be156c0a7857b0c8e0a440aa85350a2e033c21480d71eaa324412483dc82ab0a44323802f0c020aa423383f10af1035e12f857b02aa0a3a062c0d701890a4633784030a6a191c28b825f0af603ec1d182908af3135c3f6843f0fed14d6337814f0c8e097c2ad802f0af615e429a86870c4e12c2343c1b50d0b11f41f344038806191a340c67f07b20f5c18280be8cff0f1408a80bf061a0f72339c47f0a9a11f405f83d88a6b01fc1d385348b5f15ec73f8eaf078a204222ac45509c6135c4f088088437086401a821a880716bc23683a7080515e625a88430966150423e8627179a01fc29a414f829e19cc337825f0af2359c64646738cde15e42cf81b5095e32741e483e68af315e43378673036a0f9a339c59f0cdd115627184548cdf00bc30082a9054a135c3dc445589ae205a0a7c423029d0fee27e8e0c829f191c1fd845308aa053a18bc5c9062d180627187e6829f053c04343fb81d611b41fd83af08070504043438189c6135c20b87f6805f191c017838087e313f41f7c3a90806383a18bc31718c900be0d980eb1e2a00bc70b8c3a87030fbc323802f0c020fc4381866f080a102c1c086848cdf0fbc1f886810e0606cc34343ef8c8e00bc30082a507de10141c08f0287df191c01782a50cfe19cc0d983ef0ea50e060d9857b04d619ba017c24d0d2616fc01781b30af609ac09f8057079a0e0404346018c0206cc1f886810e061a2c26b88b68d17103c343c3ef09ae22b2342c4d711291a0626b88c68cff135c4ab4601854a19cc26b857f0c0206cc4ab83ef12c50e4e06483928ce7135c4bd43f1836615ec13583f08c97110470943f18ab6097c0ca83cd0c950fbe1e0857b07e211342a783ee8cdf025c7aa83d7019a0f3404982e91d5d191e26b864685170a2c45d45ed9a06256a1f7c55f0af63abc259831d0a0e0fbc2f68d2a8747053c1d140c5818a006a323c4dd0c8e1e6c21b8a0a87e311341e0828f05260b0406d83f08cd71104219878484d709ac7a9466392ea300c31f46478c8e052c26e8c030cc3369c4614249878e0922323c64709ba3b3a32fc43913a5196621d8439131519566c488a08ca73804398464f9b82231a325ceaf05ea024a0cac18b0329191e26e8a1a8c8718f4220878e8c8325d431fc2a5118102b630d80ac84fb10a413e45b189fa16c21fac41b18c904ae095806b07e90e4628c8086844f0524217419d8a32089c1c88c6c806b00d40ce4625807a0452125c24b010d0096067802502c9187e0678c908bdf033c5ff45d98486021a2ddc20904f606440bf85511dce0b5a1fac3d9078e0442095c3d907ba0f1c1e2812b07e9168e3d58d2887eb0fd418b439398fe0e4a2c8c5ef0d1915962f184310215144601e8c6a812f15342d14073812e01ca001c0030f99143e001889c8a17000c32c44db8006218a0b2c00302c91346001883088a3000c28840bf800602fa227c0030f010f9e00183e68807000c31243eb8006382a13ec00304f90fa6001861e879b000c6ae43b380060eca08dc0030235047e001811e843b000c10e43a38006309a1c9c003079901e60018078871b000c473436f800631f21b0c00307190c3e0018f5685af000c1b042d1800636e2164c0031e6d030600180c08567000c168425380063c62128c0030745085e0018dda8387000c3eb419b80060c3a0c4c0031761054e00182508233000c5e540878006021a00dc003003504560018bbc8213156c65940838ab6097c313408185820aca03dc533003a2dba031c555178901862ac8cb2809b02f4025c0031ddd012618283d6808f000c0688f1a808306d477940118a52334c2c1400f90b6100c59440079cb6123a001c041002201840238011000e003c0a3810900060464007827f031a0e4a023c01100c2004406780028023003c0a380410dfe0422003c04d009202c40e0807b009a012400380110096322c02385c080970704026804900961702030c41f1a9d017606a890118f5013e0e18a40808f085c02382568097001c0088197000e00446378cf6808f32540cd404182a2003a019c6330a1d004e0358590801f004c007804b053e010408a82a90cd6013c35582fb060200cc34f4013801e0104025829f002600cc34f80470882192a023c149008d00ce0198115010201ec21484db0aa2397c0a94013801e012c14f8041022a00cc20282a90cd6013c355808100f6004c00383190852) (ReplayFast.packedGroup 6 0x10ec21a87828d431ddc21b89c68c0f181c22186a08d6f1adc49b84370e951b5636a872d08661caa36ac441086e2242367c71308661c3a335c74d086e251222ac66b08a91b2e3c8843714051b2638a843710010e3666783cd07191b1e2b0856312b11b1617185268d7b1d0421b89068b77033c2dd411999e204621e3c441078d144617d85108d77107c63246b7888610d43a846b38d6624d421d89468d6710e421f89388d171a2c7658e248d63280421b878e8d5b105c208888e8cb7106420889ec8c0f1ca421a872c882b1054447840f11250f1e21987508303060433f865a877f1404185865b1d6219fa08cc8f502310afe3aa8441129106c61df81b0823310a41ec8105078e050407840ad815a0afa020c0ed02320102288c16d0b450dbe3bd843713bd0306060851084a72f9c639816d1da9004e303801281833cc418480c081a70c2412940c381a6030c1b7451198e203542888f308d571e8c37681711045168e2d180128d471cdc22188d68cc70e844d045358a6a1ce421a873e83ff04540ff8d0686cb198c3ae404d84c2013213bc47304ed05963d68364804b0594012465f87523b6a1b0c07f06c103b623b80ec8bab0f1477342af89f60aba1d9c57d0765010e0218c2887d3002c1f4410d86ae1752083c0a3020d034632f810c8183030406846a1886e22122aec57f0ab916d62da8431086e1e5a34fc431087a1e1234dc69b088210cc39f469b91ee10dc39d4691819e3cb47aa468f8aa23b9c34740c5818a070c13f468f84c6031425382528d1b38f421c8ed68d173b2c4e441b18e3a250a00ac2530029012e150804a82d706c40b54687917210e444b404b9ba621a200ac2d7002a012a026c04d19411a160c58ce282d707fc0b5463d8c7a0452334c669087211043c84669939610f43b8466388621d7a276c6630d4613b2092c1250882381a248c4910fbd105620a840b113d1966406840f0ff9192e3258773087a2732325c43908821e4a31ec1ff0c9508461088c728b1f18f433444498b1e11246cd44138cb2104c4d0466f8c7e0a7c25046699c121dba331c6a30ee1197e32f829b1b7d197e47182a510cd0b2e16581fa85871c0421f88f312820b0c494404781a2062c0bd80468c9706c468340d184f209fc0688252808f094c023827a8c8f0a9446d46438c861ddc21f87688c87110422189928c7f37842208e028c7b110470245e19e4a1782313c4431af5128625088eb08861cea250c441087e1ce224ac4a1088212521eac63d0c8627220e7c3d5039e1fd2300c4350876280a04cc4ff013116be17e886489bb0634789403989ba00bc01c45798d2234cc57d83491605127e20f83c3009202fc24f4535888610dc47744e3854a1cda0b2c18d02c9125e22084330f111246220843f0ec90f5622084390e290f3e3fb84410e2d0f2e1e684b2861f0b9c09f8152860f155c24883d4833701fc12c40ed860e19f205ac4731a260ba473f40af8c9638643954083879603b2020c501033500be04183cf008202d401781ab061e02bc7a683090c090c3e26e84968107137404141ad8a020c3a041c4cb016a00bc0208605079e13d47a48e4f010609bc0d6830b135e054421d8a20879f137401780411ada063405a84e3079e125a271c4dd09c60f3c05a826f02a206b2271c4e3079f00bc302804108ea0f3c2bd81b31a260ba404944e3899602d41764497899623221e7c041005e0f3c0c680b5015e125c0a884dd0359125e05a802f008202bc26e8534879f03ac020802f015e15f42ab84e30a0231842bc842304ee125c4c483cf00aa31a410b82e90a1d15e6271802f0a02261a29ac4cb05d9138e63b802e835b132c0d643e7831e05f400d40af8afa06cc1d9818f1ad9010605a80af005e02d402083e709c610a423984f50c0a3d242d781b50105138e01785570786106c2e480af07ae11cc184838c87cf137427183e7180602d438d84410ff10f9e27183e689431fa4221870e892b10fc38643e7808202d474a8151054a13743f143cf884603ac0828149079d010605a8041015d0c5615388c885db276421c8a20835b25f44644197901a046e21c87f8815f138c26e84cb103101062508040810711cc188814e808300bc27a802f08e615ec2ab8d31092600f40418041032e097c17683e6808311cc2bd849500820e5c6894083805e34c42398493007a15ec2ab857f015e046c0418c03032e304429a411b807a06b400b83c9023506b601e8217062a32340d68608815f00bc6988473092600f42bd85570afe0c2c18382170af239fc21781b5015e006a2bcc02f1a6211cc249803d060e155c2bc83cb071915e60178473092634c401e8307042e03ac2bd801b092a0a4a2aec41911c114d624a8e7e89fb045425ac0bf1ea91286784802e8237046c60843fb8a260fea24dc55708ea3a9a23cc57f1e7908a611489550816251a057c0e5052607b4057810481db15f40764467854a39121eac3d50aa5066e24d830703350f9e0c183e6875b3dd42ae844f1af10c3e7a4830b11f2124c23c80be84fb107c250427788ee19a205acc95005d020e01e84730af6020c01e84730af6155c4c48315085e0ba468981ed04ee02d408240839e9239fc0da814e805f135c25a830f075a020c017827d08ce132c31f44ed887e1d8a25ac4cb096a00bc04184d70cc512d6265802f09ae))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc0b54083802e020a024c3c5009105ae136816a89db155440942b7856e21ba26ec5591e09072667581c8899737ac2df81b3098b07dc04e8258897739741528886895315fc3d787dc894338bc1528e38892f36c444b44918d660a944de44818fc20a9c43d446788ce3922237cbb7054a0bd21b2c6b7054a181a15ec2bd06c911766ef887c884f158c2b0845d0d8d04762bf811c824b18fc1528124883f03ac21181048817373c2058eb48187153406183da86130c241eb439f88320e7a0cace45054e06521e3c3c3083e15f40758ec2874703ac2118276873f10444f9439988722172194c43d1171012e025832886ef1bec75487b686cf1c9421b886086531f3c14d87bc86233bd444c42f98a6a0a6c30342f588323ba2048c091011103c678182a50d59026e082812d01e100b604d802c85e313d42c6405d9e26017216fc1b51c2a37e42e7405d98c200942bf805c84f30a8415486a280bb09e402e80150e1211043e382a90542236216ec5630f490b2e00a82bb831a0b0c154806c851f11ec2cd40cb817a032c00d4263853a2482060c015018108862b781a5098608846b842098fe610e44004205853e1f120e1c19304f1017602e86f8835710c438941958d9210c421d87ea831b1b3c21b84410fe504de34f86b0809b109c5fe4015809a32d400a404d826e01320c5c0cf058d013602682c7009a1a44734417b935a10ec50e413798060052088c39f0cc504264d684430f3903161b387d880db177c22184350f1501360268c810029013602681ab0029013608480150bde065400a804d036615ec2ad847b0fe2097c1478e15026e15fc76e806d03860bd474c84bb0a320e8a036c25f05be0a3a026c55b002a097c0ca811117ce05ec0c5816d004a300c02684810a16031427b870d1ab21d2403f838f00da0dea062c209058611540c68205018a13b2104ce410816265c21a89e88223098c00a8c03004a08240b6863505860444162858e832b00542f7819484c7318400a4195802a300c0ca41fd88e212a20cac015005e097c2ad819504c6328402680bd03fa15ec0d98dfb079a0bd416084bb0a0e304c08841fd804a00540ca826319422f9c0bd816d009a00bc12f855b1bb207f4240850b0ada160c31185cb058606345d7820484cb0e643a44263802a097c0128263036630fa131c0250c6a0b0c1028111058a04cc10484ec848714244e741118d4211040884205892e1b620c6c18d088210dc425419b923a131448d418d8e3e10cc390418585f612f2088c4330f19043e15d861b05b9034e1c5846e818f336c2e6852e815732c40558019059501be17e806f099616ba02ec31101a5011e08782c2802b011c0a48014808f005475e8015008e01746ac801900ba120406384e909e213e410240c785d6063400a405d802a01741cb82d080bb061400a805d1916066c1bb8cb9018e0994088419b802a0ca465c4185802a011c1b1805c80ff01fc28d405d8486005465c84dd0aa2153c0c2805d05f1061600a81851972098c2ad852b020607e40df851705a1061600a84dd03360ec402e81848337009400a867902060bc40cd43298a9e154417cc2f9008d0bc628c82d0859712043ec419b8a36066c1654243802a011c175818d9e62261a00ac0150ab6315a087c29f0d3501be26584d713a5005600a806f04c2013400b80250282043a0c2c18d171e06145cb833b1725063645f86a7172a0cf45c84185868e0cd45cf40c584660682037c01517f21d6a00ac18d1a0a06340c2886d018a3d6c1318685002a01bc07f86ee80df13e403784f9048631b417886988487090c0a0839085fb0ca417e89d6831b04240c682098d0a1c34104801502f612042ea42c78dba271421b877485870f1c335418d8d0a156c161818d04fe09e405e85510a96153c13182c6858703143488025092219bc31f82c30942163c14f816d0e8e211a248c0c50d220094202842d0cde211c24882c30c8604cc276466f804a1c5462d89250cdd1c560628025085a10a4337c66f108d0316062876a841309fc13c80cb0aa2152c2a782088bab081462f42fd85fa0c044d6432985fe0c044c842c78df213d416484ac8413156c38684f709590316067820904f605ec2a58265058e303406285d51c8d0b1e0678209031a05b44828405083e0ca42ad8f2f18ae0bec2d38760858718fc16182c709410af621b843d133102ae6318cb10155043e08782bc8db71b6c4eb470f840a1c022efc767086e267a2c7c58f092213b409086428773159c1dc44f1890213c2231c35f05f1106e4c285df104a111c4ff43f589ee1c021aac3a108c50c5e20d83f505d20c5a11fc355047e0d641a6835315f91b7e7918d411a8a1b7a312c79d086e28321aac23f06aa0d3c1a38b0c86ab2c041aa8b968af3203c218880485bf31845f382de80bb0c4c2ed80d500ba18941ec423f847e15e41a4834b162115e65858351175100960a38024889f113c1734025804a15e21f0c4f30a26166a1b3c3e106cd1c361b180148e072c4c0e88b748e030ac4275423f97362e541ab8afe834f00ec18c4053847e069c02946ff99b60be2377c1bf03ed1bb61c588448143028412b457982a21daa054c57901511b7e6a08d3c889b27dc506844d14651b7622084330f151b6e220879c804b009410446d9938610dc3b946018c02266c21889a28daf) (q (ReplayFast.packedGroup 6 0x15f402b81ed010e09ac2a486b5023e0d7c79a4033858215840e0802f03f2068c14480d903fa0c741c28339149e2bdc28582250a9a08ec64e85d1088a1794019409781d6025a003c55d071a1bcc003408f802601840758241005a04fc04781fb00aa040c04bc57d01063b0c1e4801a811f004c0308067027e00bc0b68097011e051c334409781d61014041814d012e07b408281471ac9025e0758edd0a9204a42ca893306421872030c01300c21414033857f005e3a642178ad30b190186033857f1d3200bc21783ad090a0c4c5cd86f3028e0182033c241005a00bc22c856d00ce1a0420285830c4617dc120802d0d020574120802d0d0205b40c3848f022a0bec08083da80cf051c22c83ad073a0186102816d0ada090401780610b06188c2fb8d750b3a11fa030c39f0cb632f409081a3058205a2016c1af02f207d2009c02f090a019c04b801301d6018421180db1b9e105c1808ad3173600b40d3803b00320c94287402d805a041206dc5c900f70ecc0da84d080c3004c04b80670afe1f74790857f0fba15641e187b10876127c15b4013812e019c2bf801301b6018403d8dce81b7025c2bf801300ce1f0475a8563005e1f74207844b0b062f0431986210a0e0b042f587a901b6373c0a781ce81b700bc2b185830c4217ac2bd83bd0dea0b7418e80db05a9004e04b8eb50ac6019c017812b0822160c31185e9026208b46e78301077a0f4c22085a702da09cc00987070e4d08b62bd84290092088e3398e7f036a1a02098c4110ac615fc15b859d02da0524102412b812e15fc3ee8f21012e15fc3ee87af0256004c066412b812e091c033409780ce15ec0d9826b012e08b408fc4510445025e04b8149012e019c20a816b0a79025e033857b036609ac017857f019a047c282806b012e10bc2768bc4812f15ec04b8e5f072616cc776411f8afe03342378067005e121417f80e58af606cc13580970192397c2ed80e5025607da072c55908a2164408f406780ce0524072845908290396033814902620b8c75a806701ca13fc01780c708220c7c5d18429082904c6033814900ce039412285b1024a0184072c0670292109c033802f02623ad420885830c4617dc11c82e308e20c7c07283890882373a1c4c42900921dfa171c481054a0aa43dd4239840a05b41c4413186ca04c420a422985f6169a098c131007f061c01f413180ce0476214804909fa085c0bc883e80cf15fc033813117f63cf40e0806702622fec103802f04520da4035811d178a2b4c52f81030122293a114c06702622fec4c342239dba12d40fb420386022aea098c06708b20e52045c60902620f1a033c06708f215fc03387dd1d6a103c01784270b0618842f58bbf011612a2072cdef0ce9022e3e086e9187a112c28382c1040235643d480bf094e006c0728e6a80cf00bc26e849509c613c4122806b06d2044c11481c1040e15fc1018c3b085e2e1458f8b8d01160b8c11182390b72019a278c4dd045200bc2bf848505ff10bc18982ff1735138e24a84dd005e1444248449589ba0e521c4c5830c4617dc65f859d05b500fe02a803e85b724f4445407b80f610fc15b42938c2a0a4a0a7c47b040235640a780bf094d091e24284f1005e15fc75a87dd08de1f042b1858308962f0431086330a0e11ec10085eb0582053c05f87a9094d073e0e78205028e12a20e7c16d039e091c09f814d010e11ec1c441cf8afe0adc3ee84950f8102be0e782a7015d01de0d9842301d63c544558bc300ee0b6a1c6c55f0ac2138a17fc30105fe371c18082ff126904ae0d985590af609ac02a812b04ce18f41c6412b8192040c095439189f20e4414743639e0222a20b5c429009206cc2bd826b0ab219cc22883631876099c0b5867f0aa5168e0a082da896b015410b4363836631042e78269096903362d482a51cc100fe03480cd061a00fa182c3051ab20d8c37f453d802a0d92288c4270452160c31186290bee166428886870baa32fc25c843902da0bec2d188ba8a23188c2fb8621054a144421c896f12aa11c465f83bd04e214f2288c6290b32188c2fb894b0a2225322eac899112e144665f85110971105636a82a505850e561ca82a5015d08a611482a50829099613284e88b5f051c023459b9d921e9a28cc07f1d0d13c600c8dc8830b06141eb44e389e226c2047c08f1a010d9e2bf85e1002a1d3a023c57f0b360d9c00a8709008e0a8414f84370fb5011e28c83670b361a4402343678b3636ec1b3829b053e10dc39343678b3636ec1b3843709c5166e012859b05360544730459b82a214622c7c6d5054e06322b7c1cb19790ca6194873280f70ea427b851300f5153e41384331051146635e843d0a3106ae364843d035514d629a8431086e1e4a29aca05087a1e22295c52b086210dc391452b90a210f4390451988621cfa278c43f13b50eae2ed83aa892b157c17f84190b4d09b60d78edc840b08141368364862f18fc1548494840b31841024279862e182a102c26d04f209b42788519040a1f5228cc26d09e215fc221870889e309b4278826d0afe005431382348a2f145c14d86468a2f21cc14f885e89e30a6c15286a285df11c42f985f91b6e32fa136c2ef02a209b4630819483371bdc14d802f033511fe4d1843d0ec50bbe0e0815105c20bbc15e42f9849a16fa136c02505f10886238822082d7) (ReplayFast.packedGroup 6 0x3be2bd84731d1606cc7578397032a092c07780b50c0906560d984730af6155c3f88eaf0b7e0f9c1748604831b001c0a3813682d305a4094418b8a8e3be424941878a1216b203cc00707a900b6164837a800f00b46018cb5000e062c03c40db83962e1a03ccbff005b061c0a48007196a069c39a81b1031a00b427f8cb5000e01e40c381a702a21cd406d81a2805b32d40038079030e069c46887350f7e23340c288cb0886223401681b0831b061c0a48007196a01e40d387bf105605c42428199030e1cd40c6887f045e110c4468195034206c20cac255032906c6220889a834f069c0a48186834f001c03c8cb5031a210421b8e2a81b710a41f7402d8852036c01641a388860ada0d0c42907e106762208cd4832b14545ac418d82a2061e0c38cb5031a01e43ee80071b5106360c38cb500f21f7400384311c55061e0a38007196a39a207bc18701ee2fda0c3c25f0525061626a85670a120bbc309852703ae15ba0b4c08b0546166a09cc43d0e3503be16980ef051904763088637023904ae27f82670a6e0e9c1d7813918e901e6003812b00f2057e7b08149058d057667a89ce822f093400a857b075a06cc17c869304d6045a0a7c06b028a2e8a098c451026105165f185b306f904c60fa81f700aa0f341e58e7f096e07841748794823b142408e412b996a01e40038382823b1b14670407f80fe096203cc07902a20474082812a823b01e4098812b007e0472098c079025604c42148681035e03640ad815f07e904c6214868100ce08b2095c00700f23d8408fc14900d9045e02a819f079a006404940af82f206bc0ff80ae80f3001c03c8e891cd103c636b82bc812b288c2188a0e80f301e404a40b3945210c450b40af835e173c6fc8548812b001c7498e72802722bc75988b0800f004c012801302a2047c003808183560a9c7304007800e047c3b54007890a018408f8007010210441b74081887a10c42078778800f12140038061023e004c0958e61005e33e431182e101020b3c6fe80b30a1a02bc2954081805e33e431185dd0bee0704295861902ea02bc2458cbf0776154407880950d96045c0408c4081e300bc67c8621177e10f4218877901e21e1a095c11f0b6904a6104843108661fd208fc147002503c60d98120815f17dc2458e4b1a4d004e0098007090a02bc2cf80150b8502be242801300c210540a48013090a018404bc12b01173a8c71d406784d209b2030c06700c21162033c2790115004e009809718060b0c04b80131806005403340978bde004e04b80131d6a102c01780071b9e158c2c186230bee03c40578301091d03c6003802f0ac60aa42c186230bee373c18084330522117a03dc2a5092e216441382431de1004e04b8007005e03c400984270b06188c2fb85e9023e01ec0a2887a80f704a4180807a823f03c415284270b0618842f586230bee047c1808433097222ba08fc497111e216409e88908027047c04b8013036604c40f18007005e03c41b186230bd217dc03d8301005e03c41b18621177e15ec42c894309ee0a3c2838e85128901ee03d848e826306cc1fd802f01e20d8c3148599054a001c2bd802f09ee0a3c283854f139e0c4208fc097000e00bc08f8130828b1df4438413181e2109c2c18623025605142fb81290602349c79c412b854a166a094c4971d8e20da08fc57b0366083c0d9802f01e20d8c3108bbf000e166c15281b1023e27440948121064e250a094c94712e220ec0ba82aa824300bc61e844b05823b8c16e411f8abe257a03dc07b091104162ac8b6e81b313140fa40af890a1aaa056c2a505521ef45dd87a0812f004c03cc55918ad004e03c80971806004a04bc079011d01ee29c807a811f38e425082a5110501ee152817504e60f4c41b4079800e121403c842900f6005430f80cf1dca0f7203dc079000e12140a48205029210a41d583d707ba15441e280bf02b2056c2e78549015a37e203cc5ef097501a621d86e91369001e003855b1e09019e154818c802715fc1654007802605440098147000d018635d830d00f500ce2828c0a805b01240194007802604fc0a6802d000e14142bd819d010d00ce2bd8222800f001c0ca402d805a001c0578147002500b622c8013028e00b40038013075a00bc102856d006608ac03080670b0618a43108603177e17ac034847100f20a9c45288cf027a22c203cc81f0ffa203418f8c3d089612ac16083f303463b8a034c3151031019e17a82a70cb101862b6850500ce160c31186290bee16646d585290a0e0e6c03084bd05f60dfc1008d59017e01a4001406186520a9c03040678ada101417a839f0cb614240d084711b5609c430882cd0bee0eec0c24033805a001c1028505043e185c10c81c9035500b62ac8c4b0026051c003856d02da00bc0ca8505005a160c31185f7091e0bec033802f032a15b42c186230bee1414242816d197e00ca033c6170c62027c1bf40338066056405880618e3210f44054033843633ac05881aa805b001c17a82a70355001e0098241027e001c2bd81b30b7e1a4c0c3805707660e42003c013048200b409f8061011e001c0fd80550206025a003c067075a1574017816d000e0bb40c3816d01d60904016813f05c2081c01784711a02188c31485f70c06123417d810503f200cc0d180790a1a3d1c06c814d063a118c043410581d6))) (q (ReplayFast.packedGroup 6 0x23c18f8b9f198e2eac2238082806700fc0a48032807f00cc0a88f61007e001c02480890ca5012600386da807f000c019815102d6000c01984290d0205e40d7803f000e05447b0806102c607dc07180af1eaa03d414682c10c4a190420881328067000c02481470a0a01ac0a28cb5006610bc04b857b036612dc135847d0261025e0038061009a103428285bd029e0c7c047c641145900ce0198002810701ec50640618caa27da026c96d1439012600381368027001c3b04003800e004c03080031946016a001c0030092004c033806109a2023a001c0030092019c268806100ee108c0038083009a052422a404d87460132024c0030292018400983650006052402440939b9a0a94714404980c2004c024800700b606b42c7406986b6110c32940498006052402480610026000c0348205031e05f4092842909fa04541844069809201840098003082a10a41df404980d2001c00980610caa1044329804908860d6a024c007002601843298049011311040d34049802600bc00380610caa000c214822d00921904196831f1745004e00980698292000a009c01300c2000c0348f6110ee068c43b81ad033901a6001801300c2001c7b082b880370e8c04184d101d6108c2ab8483083e015400d850f05d2124a026c06709a2108c280804d0bf60524241404d80aa0312009c01302be000a009c003009a004c21483bf023d004e001801300ce13440af4013800605240038069196a1e740098007196a1e74082808880d3001c03486db1ec2000a034c007000601343ce8069045a0222034c003000e01340308429145e215c4bc82330f3a27dc51685bd063e01a4044c443135901a60e0828100921a0419681af17022db406c81f11862056c5848b1916f6165c044406182a2000a009c44113ad000e0038003012601840098069192a100a034c80d054e22ea009c0130126001c030896d00063254145401380d2004c0668061000e01a40498a1f005e045c4f58a19082233e431085eb016501a603080930006001c50d80ef00d21c140614069944e03bc510802f13de104468086210bd604f45024061812602b404b8069192a001c03084390fee0a9c44a40ad812e024c20c802f000602fc67c86290b3202d4056845c816b024c001809700d204fc1e380b4817f207c15388ce812f02fc64a8096818b03b400d4097812601a404b800300ce10e40628bfb1de103160018069073a127c32540c380ce13d423a870e812f02fc0348097017e03bc034800308b23a8203dc963054a22b202dc05b05520a9c43c406980d2325405f401389f6393c1268e1d063601ec70e84fb1e920c0c7278013035a11d406240bf8126001c0c68431030d02d621c8197054e2262034c003012601a4017841913fa160c3148599015a11740a3853480d3024c0178419000627f42c18621177e02fc2bd81b3018611cc74580ef016a141c2f6867d00d1030e0d9802f083227f42c18621177e001c51889f502420f0450540bf8006024c05f802f083227f42c186210bd610ec07880c31d4103c64d78995136a04f44ce40bf805e10644fe85830c4217ac0038a31145627d409e8a0a812f15f42ab84fb1c3a3d0c04b82f7079211dc256409789360f9a049c007196a000c3ff8c951cd901ee23a82ae80271394273895c800732d400181c1002601ec3ee8147010101ee0018013055207042188081028e3732009c003038232d400980bf0fb9004e0018431038232d473388b3028e38aa001ccb50026000c03d87dc8007004c0038093000603c44b681ab08b2025a078c6e7000603340778458819b001c030868a8007001c0098093000625b40668c590921033606684ba80071b9c0c680ef0006051c07840038a02000a059c13d1401024e0098cb5000e287405f8093035606d2049c007143a02cc2bd84730996024c0be818f01da269c0d88e46816728a44b98853000e287451184c70a12273c3078bbf016506d622c8382817f32d40a38e68800711d41858e791d62063c08a8003060a02fa0d5c4cb0366063c1d940b393e228a42b4841b0662368c2838e8b1445004e28e8cb5000e004c21884390876201401784190166373c15b805b04fa3ad42b185830c52166405687da8167004c03dc1470355004e1d08013087202cc20c807b036a00bc0e4885919f23acc31484970b323d6474541c984fa2fec23341b5800e01840d341b181920454793800307b2085c18340c38a020c2c7588e79031e000c07680be80f706c40598419005e10ec21c83a10a3a0d8c31485990a4a141c745807b05b63acc0618bbb128101ee066807b01150336280830b1d6239e40c781151cbe03320d8c0b30862001c0c341a79db225220c3cdc31cc502ce65a8007087a10e405981a1030e269c5fd8e4683431e745fd89d6816732d405941878a020e0c733830b1cf20324758818f000502ce0ca80b3030e15ec23981b3016a3abc049867d05e6269c72f8e46832b001c73640c3907a0a944164013831a0e8465a80ef0862030c6d48419116a147400940c381de32d40618195028e16d20cac419005e0e84759819511aa09f43004195883233e431585f108920d52061c431142e10c40778187141e0e8426385090a4a18442eb843b08620e0c733899f193e0c2c0618501016e126467f816d04ba24c20c3c431074227e420d8187141d) (q (ReplayFast.packedGroup 6 0x56e7468cc10115053e0a78a17002a22d47468cb5138e2444220878d028e3ada0a7c015116a000c73d40d5853a25aa031c1f901620eb402584c7029e07e40588063093a0eb4025815101aa203c41083a10a122dc428c8b7681ab054407b40638006053c0fc80b1075a012c0a880630fa21f2c2c387d317e21f22031c1f90162053c1d6804b02a20a0c143806301ee208406a881480c707e4058814f093a0eb4025815102b6140c0a883ad0b12161c0c580fb168a2b9c031833f1691056e407882107420ee20a7c02503f2019a09ec0670fa1039600180e5121d04260908109009504e605a8301012d04de126803e8263000c09c813702620a941548683002a19b209cc131053e04de09b80030b5e04c209bc131000604dc34e86890542005433841378262000c14d869c826304dc098813d02d504de0b7815b002a04e40a781370225053e0a7816f02d20a5c65a86a882df33040a7415b82b604c421b867682b7000c0988437053a1a92098c13d027219440ad8139027a04c4328416b886e1b020b4c139087a10c432b4131852e04c20adc649002a1914001829d0c99053e0ad8139829e04e409e814f0d9a05a434b801501b219ea0b4c13d029e0a5c366414f8292053a0b1c3731959053e65786d1029d057e0018bb8829f1b4c21a86ea827b04f4660814f02b7199421b86f0829f052c09ec13d01ee10c4378413d81ee1bf209cc0030d5d04c6001864c821f022c00185af024a157c0238bfb021e00546388f31026205b4114410f800615fc2d7810f0afe10c40854137887a192205ac08f016a2312099c5af109d00d60ac803482370944236406380c60ec208bc095000616bc01f40d589a6045c670404b826e203409c804b026e2034064811a8097012c06a881c823f012c40e40d59cea04f2025c04b0266047c40e813d01aa3b4413d413d826e022a08fc11f004a1f8a09bc14902671c6c21b88028263000c5da412b8006011a094c0030e9d02d60018d8a80cf02d4033412580060d9a091c0031d21048606288cc8217000c08540ab89e602aa08fc0031765016e02d8af903a22d9208bc4710a1218dc31c863b0bee17e415641158006178a089c11301ee22f2089ce610006051c6d6411180060dda087c0030b5e178a084c0030532248a082c63117cd03de077858881e32fdc077c42b011503b652780eb958a0ce455d4033806620d2072c2991165024e049886a81c7000c11a40d9853a006a068c58500c100ce019891e819b15542ad80608197000c0db404b8006012a062c0b50afe030e0018756817f0064006819e8133347c04c40bd8416024205cca690b1902d600185ae81171b9c04580b500060a5c34640b58b3600540948003053a1a32059c0030ac9025604a800301a202cc00a881a81670254059897e812b283c04a84370f3d02560a580948167000c131401b8006006a057c0030e1502b65dc8700813309840874097800636f2049c743017223ea047c0031af902260018517114e389c48140838b5600640d440818006048a03ec593056901ee00181be80f30664545807789be01dc0b78173105501de40a816f10ad01ae284856b177e17f4670828303f901760c9805c80d33bf412d406780061f0a030c0030fc9016e0e981e915e101362d7841a8093318c633852e808308fc63386de807f000c068401b8036243a019c17502e221ac00a87d0803710c448b843702921d0a009c07d04b5001e1c7851a8007006c2bd800304be00fc0098007199a00cc0658c03019e00542c280ed057500ce12f818317ce0b7a003c003007e001c60180cf08a9006e0018c03000600cc00a802500820c5c02080330036211a020c5ef000500ce019803f000602f4020403f97fe000a019c0030036004c00a800717fe033c1e7804d05520afa00dc0030aee00545ff80f718c1004e012800380363d840098049000600fc21980328007001c00d8f610026012402d8003085206040198435056d016e02d82b88093054400dc01300c2006c02487dc80c315dc5fb801b002610ac0b4401b828e006a024c431006500fe6e78cd48067024c79f401b8ed6004c74480811cd1004e00180330036091427f8013007e052c6438c8d0256168a01fc0030036001c04c8061007e194c21b807a803700cc001801300ce012400180130066006c033c42301d609dc32e401b8026006c08980330842001c71881a08037004c001803300360184024c02f007e00cc0098421000e1984211807700ce190426880490c9e142420b81330e8a2f02030c0330026000c030801b8bea140c2118067003501860198013084201360038624807f0544009cca3000e00cc0098bfb007e104a009c013007f00cc033849f007e15fc0038061028e01344b640618066019c24f8078807f000c784803e809b10e4024403f800e00fc0bd8033000e2ff420e8412807f00cc2c38007143a37cc033849e8067328c0018033007e00bc65a8007009a0184071841109fe091467c8621177e01ec74285070a61013601983ad000500fe0198c95007e32d400381490c4900fe01f8c95006500fe65a81948067328c01f80331ec205440a4800700d2001c084403f8066001c01f84128093069c4eb403f8066001c01f8a1b087626aa01fc033000601241d88e89000e051c026811101ca00fa024c00700661d8201fc0610b7a) (ReplayFast.packedGroup 6 0x108c08d40418aae15542ad80788067012403485550ab6000c0208095006608ac2a0853f0b16150c03585810252030c2848ad90a3618bc1588397015a01fc6a98c1f1b3d01ae00780030aaa156c084813d104201ac28485c480d3155401985570b7901262aa85570ab6160405a40418aaa156c08b80330aae156c020819b0a8200cc2c587010092139c56c815f153212946588ac4809300cc2a0858b0a7e150c132874909d2001c0244041806614fc2a184bf00822b64003851b0c5e01261cb8d5307f203f40704041806615542ad8003018a16bc2848128806714fc2ad8033009201dc034804080ef0fac034c36100ee354a024c0330092027429f854300f60fac0348361183d01ee02480fd0066012404e853f0ab6150c35c817707f20d84020c15301a100ce024809d003a00cc622812d010a0c3c159813b0156354a019c24d0066155c2aa855b016a050408740338082012403d81f1049a00742ab85550ab6025405a80e909822a2c54c8a79050e00ca03dc53f0a8a3ca203bc5a1072e23a2034c3f70b421ae2024c01d0aae15542ad8049049a01760cc81651516016e03380768093010400e85570aaa15642ad809700c202d401f81f7017e36642608202808b0d2c55d404386ae2ad2020c0430082108c0018ce90a8215642c581bf177200641f48049015207842754043837207bc04e8cca8083010400181bc808301ec127855900321a541f586b9074a2624020401b824e006a012c1310085006e0988044802711ec1f040118af2003e008800f0382000c3334011823a053c66081c101b1003e008800f050e07140e980130b8203e459540138022003c1438283034a0a7408e81c10036004c030887b0b0e330462d888110e6044c215840710e1004e00d8011001e0a1c0e581d30382000c0098099109202c407a8b368027006c008800f0506072c0e980c10382016c69f8b7e801f003c02881e903ba02c454c8c4b001e030402880b103820282007c011053a04740e0800f0026009403085871982220443981130896115c5ba4025801e2bd407c8013001e2bd400881c1000601f416c8efd0209004e0a6800f03822bd4318805c801f030408e8013001e0394007802500220a84060829d09c22602007c0c100220a7408e80cf01de033c0ef8011000601a45f382d9001e03d413f4069819e0304008829d0382161c660863109c209244ad898312e2112c06d401380220774058806900b60a1456d80d5019e0304008829d023a070412a801301ba03be270887c81bb000c0bf81910b0e14ec16b40d580d2016c0e080b103ba030400882a1053a047400180d504aa21fc10880dc81ab0094060811d01c901a6060811d00d20354072c4e102410356058800303820474008829d054207740348025013221fa034c0b1018207040018069019f030408e8bf5004a133c27088c88183035401280e501aa070407780cf01e20044150829d12e610ec49f85bb01823942078c003023103be072801105420a74077894e81cb083406a409985b23bf404c40d58022047464a82a1053a035443c887f0aaa2fd42c3887b10e60c7c1108e351045036606a806080bb17042e3801105ca03e403e81df001d006e01280d48023004402e801b029204aa02eccc1002303dc02e81c10036000c08782a90022239464a80ae80bb009408840118382000c07b8011004a03c4072843d028e1c92008c0f701b213840e0800300c2006c09282a900ba157c46f882f07421064118801081b3070400180d9004a019c08e886b1d1a048a06cc1c101b202bc087801a8247048c08940d98006022c06c8919122630340c285731229048e0018398823b056c072c1c101ca048a06cc43101b1039613780d581aa03942c4811105320a8408e84370e69047608882990296053a088c11101ca000c0a5858901aa047421b8742823b052c00182a7086e1c92088c0e50b120472077c43301a9039607780e502220a6408ec0d5038210c4078411181ca0a9c14c80d500060442072c0d50006053c214811d0542039208ec0d5023a053e06a8431022504762148d86822310a421988fa81e3000c088891681cb10cc42e40db81ca074c0e280db16b503965ba81df03d207945aa8af317b22d7206ac0d905420354012815b01c9036600180d502b6243c153802510c10356001814f11ba0aa406c80d5121203c4483816b194903c6001814f11ba0aa406c82a310c203c42a5827b019e0472078c46101e1047621c88f681ab000c0a788dd055203645fa814f00062374151886102d2059c0c9883301aa325448640d58006053c46e822f0546218406a8567099214240ae811d05820b142e5825311a5059e0a7800311ba0a8c43082a906ba03620a7c29d029e0a6443a816702d9053e150829d12d2053c2c2416d85420a742c28968829f0a7414c8875054225a40e080030a9615d42b98953037605a40b6896303860c7c0a784fb018e1db20a7c4cf034a07044b38255029e2d7a0b6c2a1053a25a42b98169098611c42ba854b02da05ac14e829912a621d42b885ff0bee123413d8301019e25120b5c0d50ae605a40c2854b0006155448688dd0546218465c873f08862dbc47740ef885a03ba06dc70316ea2f6406d41698006259414e890a829f3aec11b883881ab053c40380031222035414c88b481ab053c403802501a9)))) (q (q (ReplayFast.packedGroup 6 0x156c0cc80070a8214fc2aa800300c2305400580630966045a009c5570aaa15642ad8139000e0b9c09780a30026000c00e8159037e38841c58086803b001c0fc401982a236ba009c00b001b155c2aa85590ab604e2005c44f000f155c2c5855b006600640058007002600ac00e83971cfa18b40068a45015216842968425028a07dc10a80be801b004c00e800d00e60904005852d000e155c2aa855b003f030c26980b4801b2f6400e803300160e5c3168cdb17c60c7401580070032155c2aa85590b16156c1bc801f0dc62a1424382fd001a00e200fc033001600741cb862d000e0d4c1a48710803b00ac0098007001600642ab85410a7e155425b85bd003a14b400f8a47157e2f6404c802c803f155c2aa80070b7a004c126801e8057004c003800b003200cc03a81ef148e0cf41a08a49149611ac0f04013800e002c2ab855502ca144c28a4007800e00640288a4e800f002c01580330aaa156c003801319b62b14001801f048204cc18f8116803f00cc2aa855b00fa0222009c0070016006401985570a8214fc2aa85590ab612dc73f8a4f072e0ba409a8abb001a004c120813880270064527809d027e0962006c0330a7e004a003c0190066150429f80071cfe293c0068c52800f002c00c803319b62b14527861717b201fc29680068017006401985570aaa156c022801f02ca293c56c809d00b2002c00681b9065a2a6456284a500ce025200fc0450032156400f8ce903de010c527807700060fa4377401f806615042c584d9008a00ac2ab855500be16f400f801d012a135c42a405f808a15542ad8ac515b22a64252811680a3000c0734045806615042c584d91c41010e2c585410066136200cc0430066162c0228145006e2f8c028801906f20e2c2ec801d02821bb2028c0430066162c5f18045028a00dc1bc805f01760062022c5570ab20c4c021805100de034c022835701522ad2037c03300862f8c2c585d3018d006602180330a8214fc03780a5179a17341c5801900e20ed429680cb096501c6021803300de15545f185591ab602b4055842f0bce162c0a282130a8213ba037c03300862f8c2c5806f01420512037c06f0056155c2aa85590626011428a801d02ad01160228acc80df00cc0218be30aae15542ac8369062601bc00e851515922b341b58aba80df15642aa855706d20c4c2ad819900de017c02d80a68087003c028802b0aae1564020831306d2010c07083750122297a021c5570ab20c4c1b4802b06ae0d1455f83750122295a020c05100ee03aa015c0330aae150429f85590ab6081c01580bf03322f646cc81eb1cfe0cb403c402b840e00cc020804300e200ac0428bcd1ab6003405d8a39147e291401985570aaa15642ad8a4f090e0d34525842f08ca3cac5268039089902ee01980851ab615542ac80ad00f602aa056c359069e2aea055cab706a22b4a042c02b007e30bc03cc0ed00ef01dc05d8a4680ef0cdc1a28a44807f297c52b8345147100ae2ab85410a7e15540f78073096e01dc0158a5f0b7a15542ad824d0a5a007c01f402b8056058a03bc53f0a8212dc2ab85550b1601dc2de852d09d101de01985550ab2297c5628c2f010901ce0f780330a8214fc2e68077096501c60218041040e00cc2c58079015a01cc0f7807101562a5456685570a8214fc2aa855b157e12dc25181370b7901ce056804100f2081c0398a4901632afc1a28acc815b01040218079040e026439780738066162c5f1803706f201cc01985550ab20524217823e813300cc2c58c2b00e20264055cbe3014300dc1bc409983de155c2a0853f0aaa156c25b8099158a16f4126803f098202d204cc0330aaa156419e833b044e2b4a03ec31f007d01e601985570ab2162c52c807914aa0c4c0a2837b14ae0bac19f8319006228e203cc34914bd010e020804300df01bc5668a5f0c2e0384527805d806e0112021c2070aae15542ad805d014a095c29680330a8238845f18cd88083081c2ab85550ab6017c0218041014a028412b852d1c420172020c207008601bc2ad8067008101be2ab85550a2a05540b2404380be081c01985570ab2162c03e809900f200b40a2831300de02a40218a4481530d441a48a4880df155c2ac80330b16017c103807d013201e401681450626150429f855503de02a403782fd1cfe081419182d081532ad41a98710805b155c2ac858b157e0d241ab8ab1005a291a03cc0330aae150429f85550ab2028403c8ab106a20d345238ac103de10bc25b85bd0cbe01ba04cc07d00be026456280a18066162c0a28be30b4217342e98424813301f402f80330aae15642c58acd158a05141898abb06960d1c3728a4e80fb0c7403e8051068a0ce40708079157501f602f80330aaa156403e807f00f2021655d833500f62b4a03fc5570ab2162c5668a4f066600b455d407d80be155c2ac858b066e0cf403e8ab5149200b6189800907d200c4016407d86820cdc01985550ab201e455b807b88d610ba03cc5570a8215642c5831306e213a403bc21d0656050c0f0406b812e10cc08540698aae1554444404d8aaa0132019c581006501262ac808a806700cc2a080cd0092093c6f180870ab205040454049880215542ad8559012e03340248439022a050422985d88093156c2aa80c30aaa156c2ac80970aae02d418084d308722aec08a83130282) (q (ReplayFast.packedGroup 5 0x10bc2aa85590ab60ea40a880e3087e025a00fc01f0aaa156c001804d0111007e0a885550ab6022200bc53f0aaa15642ad8543149a005c51e801f14960ff41f28e9902a2022200fc01d003e15542ac807a803f005c526801d1aa6108c1c583df147a049c2ab85550ab2156c080829514760da406f85b70b4a007c522813901460e0200fc0071486155c2ac803705d2366451c8027147d005e07d8a4b002e0f7c1e8801e802f00745268017003f03cc51d401781f6292c00180b707a2026c1f18017179a291a00ec013000e035a00cc5550ab20f441ef8e988027007400c800703e6155c2ac801f005629140098a491b320ba4523833d149d00ae009801f14920d24527401f8026007c0158ab501522b32015c013003e02c42ab85590032007400382e91b3207ca00fc10d003a0064016401d800e155c2aa800f023e00746b18aa8803b1554007811f0026155c00e801f021a358c566401f8aaa003c08f8013005500762aa8019003a047c009801f005729242918a4e803f155400c801d023e004c2ab8d63006a2b3402e801e803b00740158a3f039a29f2015c1d9009d00760038a4314fe071c5464019800e155c2aa858b0ab6007401584cd19d60064545821900b5006600385570b16156c0ac80188057001c0fd800302b200740038f4e803b00bc0e0802b003a004c01d8039095e2b3456c803d021a2a2a01ec521044a155c2ac834b15760c4c01b8369047a297a01dc01d149d00be01c802b003a004c2578acd005e2b6201cc01d006b004c070402f8a42003c025402b803a001c554401d8026001c00e8a4306ae2a8a00ec013003a00ac28f8523159e12bc1a28abe8057007400981e70aae1564054834506ae2afc55a860d095e0c4c01b803d159e0da452c802b1509007600985570ab22924291801d038202a419e8a45148e0c4c01b860d095e0da451c803d14a228fc015c225047900760098a490a46001c2ab858b0ab6012c0ed8a3f02b2019401a8199007a0dfc51c821b148a05841b6802f00d1004e00e8013000e155c2aa81fb0a29007e54580070aae15542c5855b043e016a00ec0130056293c5458ad3003a007a019c4af03aa16aa016c00703e500ae07d85550ab2028c234846b076e10bc1c58d52803f001c2ab8559069e0d0c5588aa106260dd40ec8369017a295a00ec38b0b1602b431686c307be00ec1e880b88033086c0cc4013802600745228041071600642aa85590ab601aa00ec01d005600f436185570aaa156c5278e210016007a015c5570aaa16f4527401d8aae156418985570ab6007405f8207007a1b0c007836906ea024401f401d807a34da009c0130aae) (ReplayFast.packedGroup 4 0x1242aa855b0ab2054404b800100c2015c02a80030aae14fc2a1800b00121834014810301f20ffc044840914ce2b0453b809307da0a1456881891559002e02485550ab615640a88097001a000408180ff0035001600085570ab21afa000c01d17a2007400980070b1600040058530800315542ad8559012e004c00e8017000200142ab8011062603ec079801b956e298c20483d080230074009855b0aaa0ea408a85590872025a002c00d0046003c28e82e1029a002c07d8011000a0894626810700422b52008c007069e2a92000c01d000e007c6a9838b0002136c0064005811a014a000c01d002e14fc2a1801f07fa354c013838b07be001c0088a9f011a003c0018a71024e00145488033157a08941c3801b00020092008c01f0a7e150c1fe8d530846001c2ab85550ab2156c1748d9903f6019c00840278716001c2ab8559154e003c13a8369004e2ae401b82e91b32297405e8a88804f0d4456b401f802e0074009801f004e2b440158ac30aae15542ac842f06720ea41898ab880570e2c1978be30ba5009e00f8017003a0d0c5618d5b069e2ae200fc017003a007c013802b068629ca015cd5b069e29c2013c01f003a004c0138a76803f005c00e8013000e162c093801f07ca0fb40018027154a2b040028a97010614c2013c5550ab2))) (q (ReplayFast.packedGroup 3 0x155c2aa85590b16004c299800d002200c43068e210b7a2b1419d8acc801b004c0028001068e00340a880ff00322992008c009000e162c00985330aaa156c55a8abd153e004429081510185004e0028405000215542ac855b013e004c1c58581012e102437080888027001420280010a7e15542ac8543002e004c22d800c802f000400485570ab200c41898d590631004e0028ab106822aea008c0050002006407f8a62800b002400080070aae150429f85550ab6004456a8aa500262b4c2de851f096212cc00281ed156e2a1c24380808027002400388f08023040c000400980060124004800b8292011a004c0490292) (q (ReplayFast.packedGroup 2 0x6746800080073304000c001000e002400280c9001e005465c81490d1e000a004c1490165001e0a38000800b00040a4808a8007001c0014001800a0002003c43b000d0006000806c800f000440740038fde0006001800105e2001c005810e800f16bc2bf808f002a02ba002cc57000300140048001000e) (ReplayFast.packedGroup 0 0x80030115))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21437 : (runProg 6 (evenMask 217) (s21437,get4 s21437 0) p21437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h69 h76 h80 h87 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5165 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1056 117),(R Z5817 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2240,Z3787⟩,⟨⟨(R u71 Z327 71),(R Z5351 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z6366,Z1341,Z1341⟩,(R u121 (R u117 Z2550 117) 121),Z4254⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5474,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u36 Z1726 36),(R Z6861 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 Z2815 126),Z4702⟩,⟨⟨Z897,Z5650,Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z7716 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u28 Z3091 28),Z5027⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5192 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z5844,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2274,Z3858⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5384,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 Z1403 28),Z6506,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2620,Z4334⟩,⟨⟨(R u7 Z716 7),Z5501,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1802,Z7046,Z1802,Z1802⟩,Z2888,(R Z4929 u109 109)⟩,⟨⟨Z916,Z5732,Z916,Z916⟩,⟨(R u36 Z2047 36),Z7827,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3357,Z5057⟩⟩,⟨⟨⟨Z88,Z5261,Z88,Z88⟩,⟨Z1219,Z5978,Z1219,Z1219⟩,(R u62 (R u46 Z2367 46) 62),Z3947⟩,⟨⟨Z472,Z5403,Z472,Z472⟩,⟨Z1553,Z6638,Z1553,Z1553⟩,(R u36 Z2669 36),(R Z4439 u109 109)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5607 u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u36 Z1826 36),Z7267,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u121 Z2951 121),Z4959⟩,⟨⟨Z970,(R Z5763 u109 109),Z970,Z970⟩,(R u57 Z2095 57),Z3445,(R Z5087 u127 127)⟩⟩,⟨⟨⟨Z261,(R Z5319 u109 109),Z261,Z261⟩,⟨(R u121 Z1268 121),Z6114,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2454,Z4102⟩,⟨⟨(R Z517 u12 12),Z5437,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1606,Z6757,Z1606,Z1606⟩,(R u36 Z2685 36),(R Z4590 u109 109)⟩,⟨⟨(R u65 Z849 65),(R Z5625 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),Z7598,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3020 57),Z5006⟩,⟨⟨Z986,(R Z5790 u109 109),Z986,Z986⟩,Z2191,Z3611,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5172,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z5822 u109 109) u127 127),Z1077,Z1077⟩,(R u36 Z2244 36),Z3823⟩,⟨⟨(R u7 Z335 7),Z5367,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z6390,Z1378,Z1378⟩,(R (R Z2581 u54 54) u58 58),Z4263⟩,⟨⟨Z620,(R Z5482 u109 109),Z620,Z620⟩,⟨Z1746,(R Z6867 u116 116),Z1746,Z1746⟩,Z2830,Z4906⟩,⟨⟨Z903,Z5710,Z903,Z903⟩,⟨(R u71 Z2007 71),(R Z7780 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5200 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z5852 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u76 Z2281 76),Z3862⟩,⟨⟨(R u1 Z392 1),(R Z5389 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1412 28),(R Z6526 u116 116),(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2635,Z4343⟩,⟨⟨(R u7 Z725 7),(R Z5541 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),Z7206,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2904 u54 54) u64 64),Z4941⟩,⟨⟨Z941,Z5738,Z941,Z941⟩,⟨Z2070,(R Z7844 u116 116),Z2070,Z2070⟩,Z3382,Z5071⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5266,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1224,Z6010,Z1224,Z1224⟩,Z2404,Z4059⟩,⟨⟨(R u76 Z479 76),Z5409,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1566,(R Z6666 u116 116),Z1566,Z1566⟩,Z2673,Z4458⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5611,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u36 Z1830 36),(R Z7285 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u121 Z2956 121),Z4972⟩,⟨⟨Z974,Z5768,Z974,Z974⟩,(R u121 Z2123 121),Z3505,Z5093⟩⟩,⟨⟨⟨Z292,Z5324,Z292,Z292⟩,⟨(R u121 Z1276 121),(R Z6162 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u80 Z2489 80),Z4126⟩,⟨⟨(R u76 Z526 76),(R Z5442 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1689 65),Z6793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u117 Z2766 117) u125 125),(R Z4622 u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z5630 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z7614,Z1924,Z1924⟩,(R u57 Z3030 57),(R Z5011 u127 127)⟩,⟨⟨(R u28 Z990 28),(R (R Z5795 u109 109) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,Z2200,Z3708,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R Z5831 u109 109) u127 127),Z1103,Z1103⟩,(R u36 Z2250 36),Z3827⟩,⟨⟨(R u7 Z344 7),(R Z5374 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1390 u92 92),Z6418,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2596,Z4286⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5487 u109 109) u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1758,(R Z6879 u116 116),Z1758,Z1758⟩,Z2850,Z4912⟩,⟨⟨Z907,Z5715,Z907,Z907⟩,⟨(R u71 Z2016 71),Z7799,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3232 u61 61) u64 64),Z5037⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1195,(R Z5861 u127 127),Z1195,Z1195⟩,(R u62 (R u46 Z2351 46) 62),Z3875⟩,⟨⟨(R u65 Z422 65),(R Z5394 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6602,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2660 u116 116),(R Z4366 u127 127)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5564 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1817,(R Z7225 u116 116),Z1817,Z1817⟩,(R (R Z2926 u116 116) u128 128),Z4946⟩,⟨⟨Z947,(R Z5746 u127 127),Z947,Z947⟩,(R Z2077 u100 100),Z3390,Z5078⟩⟩,⟨⟨⟨Z141,(R Z5285 u109 109),Z141,Z141⟩,⟨Z1228,Z6026,Z1228,Z1228⟩,Z2420,Z4071⟩,⟨⟨Z483,(R Z5417 u127 127),Z483,Z483⟩,⟨Z1582,Z6690,Z1582,Z1582⟩,Z2677,(R Z4523 u109 109)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5616 u127 127),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1834 36),Z7490,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z2963 121),(R Z4983 u109 109)⟩,⟨⟨(R u28 Z978 28),(R Z5773 u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u46 Z2149 46),Z3545,Z5100⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5342,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z1290 28),Z6202,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u57 Z2509 57),Z4139⟩,⟨⟨Z545,Z5462,Z545,Z545⟩,⟨(R u65 Z1698 65),Z6809,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u117 Z2771 117) u125 125),(R Z4643 u109 109)⟩,⟨⟨Z877,Z5635,Z877,Z877⟩,⟨Z1951,(R Z7625 u116 116),Z1951,Z1951⟩,(R u57 Z3034 57),Z5016⟩,⟨⟨Z1008,Z5800,Z1008,Z1008⟩,Z2212,Z3762,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5184,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),Z5838,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u36 Z2259 36),Z3832⟩,⟨⟨(R u71 Z364 71),Z5379,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1396 28),(R Z6442 u116 116),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2611,(R Z4310 u127 127)⟩,⟨⟨(R u80 Z679 80),(R Z5493 u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1762 u100 100),(R Z7020 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u117 Z2863 117),Z4916⟩,⟨⟨Z912,(R Z5725 u109 109),Z912,Z912⟩,⟨(R u71 Z2023 71),Z7812,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3335,Z5042⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5239 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,Z5954,Z1203,Z1203⟩,(R u62 (R u46 Z2360 46) 62),Z3883⟩,⟨⟨Z459,Z5398,Z459,Z459⟩,⟨Z1490,Z6618,Z1490,Z1490⟩,(R Z2664 u116 116),(R Z4418 u127 127)⟩,⟨⟨(R u71 Z749 71),Z5601,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1822 36),Z7258,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2945 57),Z4955⟩,⟨⟨(R Z966 u87 87),Z5756,(R Z966 u87 87),(R Z966 u87 87)⟩,(R Z2082 u100 100),Z3425,Z5082⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5314,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1232 u87 87),Z6082,(R Z1232 u87 87),(R Z1232 u87 87)⟩,(R (R Z2450 u109 109) u127 127),Z4093⟩,⟨⟨Z491,Z5433,Z491,Z491⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6710 u116 116),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,Z2681,Z4566⟩,⟨⟨(R u65 Z840 65),Z5620,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1838 36),(R Z7520 u116 116),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u126 (R u121 Z2997 121) 126),Z4989⟩,⟨⟨Z982,Z5780,Z982,Z982⟩,(R Z2185 u110 110),Z3581,Z5118⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5346,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6226 u116 116),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u121 Z2542 121),Z4162⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5466,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1706,(R Z6854 u116 116),Z1706,Z1706⟩,(R u126 (R u117 Z2807 117) 126),Z4662⟩,⟨⟨Z891,Z5641,Z891,Z891⟩,⟨(R Z1971 u110 110),Z7670,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z3058 121),(R Z5021 u109 109)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5809,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2236,Z3778,Z5154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5169 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1058 117),(R Z5818 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2241,Z3789⟩,⟨⟨(R u71 Z329 71),Z5363,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1346 28),Z6370,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u121 (R u117 Z2551 117) 121),Z4255⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5479,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1729,Z6864,Z1729,Z1729⟩,(R u126 Z2816 126),(R Z4706 u127 127)⟩,⟨⟨Z899,(R Z5651 u127 127),Z899,Z899⟩,⟨(R u7 Z1993 7),Z7727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3092 u58 58) u64 64),(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5195,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z5845,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u76 Z2275 76),Z3859⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5385,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1405 28),Z6514,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2623,(R Z4338 u109 109)⟩,⟨⟨(R u7 Z719 7),Z5506,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,Z7164,Z1803,Z1803⟩,Z2897,Z4930⟩,⟨⟨Z917,Z5733,Z917,Z917⟩,⟨Z2058,(R Z7828 u116 116),Z2058,Z2058⟩,Z3372,Z5060⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5262,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1220,Z5986,Z1220,Z1220⟩,(R u62 (R u46 Z2368 46) 62),Z4050⟩,⟨⟨Z473,Z5405,Z473,Z473⟩,⟨Z1554,Z6642,Z1554,Z1554⟩,Z2670,Z4442⟩,⟨⟨(R u80 Z794 80),Z5608,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1827 36),Z7275,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z2952 121),Z4964⟩,⟨⟨Z971,(R Z5765 u109 109),Z971,Z971⟩,(R u121 Z2112 121),Z3489,Z5089⟩⟩,⟨⟨⟨Z264,Z5320,Z264,Z264⟩,⟨(R u121 Z1270 121),Z6138,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2479 u16 16) u64 64),Z4114⟩,⟨⟨(R Z518 u12 12),Z5438,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1611 28),Z6759,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u36 Z2686 36),Z4594⟩,⟨⟨(R u65 Z851 65),(R Z5626 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),Z7602,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3021 57),Z5007⟩,⟨⟨(R u28 Z987 28),(R Z5791 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2194,Z3613,Z5124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5173,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5825 u109 109),Z1088,Z1088⟩,Z2245,Z3824⟩,⟨⟨(R u7 Z337 7),Z5368,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,(R Z6394 u116 116),Z1381,Z1381⟩,(R (R Z2582 u54 54) u58 58),Z4274⟩,⟨⟨Z621,(R Z5483 u109 109),Z621,Z621⟩,⟨Z1755,Z6874,Z1755,Z1755⟩,Z2843,Z4908⟩,⟨⟨Z904,Z5711,Z904,Z904⟩,⟨(R u71 Z2010 71),Z7788,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3204 126),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5206,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z5854,Z1182,Z1182⟩,(R u76 Z2284 76),Z3863⟩,⟨⟨(R u1 Z398 1),(R Z5390 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6570,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2637,Z4346⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5543 u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1814 u100 100),(R Z7213 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2908,Z4942⟩,⟨⟨Z942,Z5740,Z942,Z942⟩,⟨Z2071,(R Z7846 u116 116),Z2071,Z2071⟩,Z3385,Z5073⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5269 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1225,Z6014,Z1225,Z1225⟩,Z2407,Z4062⟩,⟨⟨(R u76 Z480 76),Z5410,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1574,Z6674,Z1574,Z1574⟩,(R u36 Z2674 36),Z4462⟩,⟨⟨(R u80 Z800 80),Z5612,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1831 36),Z7287,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2957 121),Z4980⟩,⟨⟨(R u28 Z975 28),Z5769,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2125 121),Z3528,Z5095⟩⟩,⟨⟨⟨Z293,Z5325,Z293,Z293⟩,⟨(R u121 Z1277 121),Z6178,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u80 Z2498 80),Z4130⟩,⟨⟨(R u76 Z529 76),Z5454,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1692 65),Z6795,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u117 Z2767 117) u125 125),(R Z4623 u109 109)⟩,⟨⟨Z859,(R (R Z5631 u109 109) u127 127),Z859,Z859⟩,⟨Z1925,Z7615,Z1925,Z1925⟩,(R u57 Z3031 57),(R Z5013 u109 109)⟩,⟨⟨Z997,Z5796,Z997,Z997⟩,Z2204,Z3716,(R Z5140 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5180,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z5835 u109 109),Z1105,Z1105⟩,(R u36 Z2253 36),Z3828⟩,⟨⟨(R u71 Z361 71),Z5375,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1391 u92 92),Z6422,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2607 u116 116),Z4294⟩,⟨⟨Z652,Z5488,Z652,Z652⟩,⟨(R Z1759 u100 100),(R Z6881 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u117 Z2852 117),(R Z4913 u109 109)⟩,⟨⟨Z908,(R Z5716 u127 127),Z908,Z908⟩,⟨(R u71 Z2019 71),(R Z7801 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3233 u61 61) u64 64),Z5039⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5214 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,(R Z5862 u127 127),Z1197,Z1197⟩,(R u62 (R u46 Z2354 46) 62),Z3880⟩,⟨⟨(R u65 Z424 65),(R Z5395 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6606,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2661 u116 116),Z4370⟩,⟨⟨(R u71 Z742 71),(R Z5586 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1819 36),Z7226,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2928 u128 128),Z4947⟩,⟨⟨Z952,Z5750,Z952,Z952⟩,(R Z2078 u100 100),Z3415,Z5079⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5296,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1229 u87 87),Z6046,(R Z1229 u87 87),(R Z1229 u87 87)⟩,Z2432,Z4082⟩,⟨⟨Z484,(R Z5423 u109 109),Z484,Z484⟩,⟨Z1585,(R Z6694 u116 116),Z1585,Z1585⟩,(R u36 Z2678 36),Z4527⟩,⟨⟨(R u80 Z808 80),(R Z5617 u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1835 36),Z7492,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R u121 Z2964 121) u125 125),Z4984⟩,⟨⟨(R u28 Z979 28),Z5774,(R u28 Z979 28),(R u28 Z979 28)⟩,(R Z2160 u58 58),Z3546,(R Z5101 u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5343,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z1302 28),Z6206,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u121 Z2535 121),Z4150⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5463 u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1700 65),Z6815,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u117 Z2800 117) 126),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z879,Z5636,Z879,Z879⟩,⟨Z1954,Z7627,Z1954,Z1954⟩,(R u121 Z3046 121),Z5018⟩,⟨⟨(R Z1017 u92 92),(R Z5801 u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2214,Z3763,(R Z5149 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5185,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1126 u94 94),Z5840,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2269,Z3833⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5380,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u28 Z1398 28),Z6446,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2612 u116 116),Z4318⟩,⟨⟨(R u80 Z689 80),Z5494,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1764 u100 100),Z7028,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2876 u87 87) u127 127),Z4918⟩,⟨⟨Z913,(R Z5727 u109 109),Z913,Z913⟩,⟨Z2030,(R Z7813 u116 116),Z2030,Z2030⟩,Z3351,Z5044⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1204,Z5958,Z1204,Z1204⟩,(R u62 (R u46 Z2362 46) 62),Z3884⟩,⟨⟨(R Z462 u12 12),Z5400,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6622 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2665,Z4430⟩,⟨⟨(R u71 Z751 71),Z5602,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1823 36),Z7262,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u57 Z2946 57),Z4956⟩,⟨⟨Z967,Z5759,Z967,Z967⟩,Z2083,Z3427,Z5083⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5316,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1233 u87 87),Z6086,(R Z1233 u87 87),(R Z1233 u87 87)⟩,(R (R Z2451 u109 109) u127 127),Z4094⟩,⟨⟨Z493,Z5434,Z493,Z493⟩,⟨(R (R Z1603 u87 87) u127 127),Z6751,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R u36 Z2682 36),Z4570⟩,⟨⟨(R u65 Z843 65),Z5622,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1839 36),(R Z7564 u116 116),(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u126 (R u121 Z2998 121) 126),Z5002⟩,⟨⟨Z983,(R Z5782 u127 127),Z983,Z983⟩,(R Z2187 u110 110),Z3585,(R Z5119 u109 109)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5347,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6262,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u121 (R u117 Z2544 117) 121),Z4183⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5471,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1712,Z6856,Z1712,Z1712⟩,(R u126 Z2809 126),Z4666⟩,⟨⟨Z892,(R Z5642 u127 127),Z892,Z892⟩,⟨(R Z1974 u110 110),(R Z7671 u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z3059 121),Z5022⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5810 u127 127),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2237,Z3780,Z5155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5170 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5820 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2242,Z3791⟩,⟨⟨(R u71 Z331 71),(R Z5365 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1347 28),Z6382,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2560,Z4258⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5480 u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1743,Z6865,Z1743,Z1743⟩,(R u126 Z2818 126),(R Z4730 u127 127)⟩,⟨⟨Z901,(R Z5652 u127 127),Z901,Z901⟩,⟨(R u7 Z1996 7),(R Z7728 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5197,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),Z5850,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u76 Z2278 76),Z3860⟩,⟨⟨(R u71 Z370 71),Z5387,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1407 28),Z6518,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2632,(R Z4339 u109 109)⟩,⟨⟨(R u7 Z722 7),(R Z5508 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,Z7181,Z1805,Z1805⟩,(R (R Z2899 u54 54) u64 64),Z4937⟩,⟨⟨Z926,Z5735,Z926,Z926⟩,⟨Z2059,(R Z7830 u116 116),Z2059,Z2059⟩,Z3373,Z5062⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5263,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1221,Z5998,Z1221,Z1221⟩,Z2401,Z4051⟩,⟨⟨Z476,Z5406,Z476,Z476⟩,⟨Z1557,(R Z6646 u116 116),Z1557,Z1557⟩,Z2671,Z4446⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5609 u109 109),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u36 Z1828 36),(R Z7276 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u121 Z2953 121),Z4969⟩,⟨⟨(R u28 Z972 28),(R Z5766 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2117 121),Z3498,Z5091⟩⟩,⟨⟨⟨Z270,Z5321,Z270,Z270⟩,⟨(R u121 Z1271 121),Z6150,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2485,Z4115⟩,⟨⟨(R u76 Z522 76),Z5440,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u80 Z1640 80),Z6761,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u117 Z2758 117),Z4614⟩,⟨⟨(R u65 Z853 65),(R Z5627 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1909 117),(R Z7603 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3022 57),Z5009⟩,⟨⟨(R u28 Z988 28),(R Z5793 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2196,Z3620,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5175,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5826 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u36 Z2247 36),Z3825⟩,⟨⟨(R u7 Z340 7),Z5371,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1388 u92 92),Z6406,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2584 u58 58),Z4278⟩,⟨⟨(R Z646 u69 69),(R Z5485 u109 109),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1756,(R Z6876 u116 116),Z1756,Z1756⟩,(R Z2848 u53 53),Z4910⟩,⟨⟨Z905,Z5712,Z905,Z905⟩,⟨(R u71 Z2012 71),(R Z7792 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5207 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,Z5855,Z1186,Z1186⟩,(R u76 Z2287 76),Z3866⟩,⟨⟨(R u65 Z418 65),(R Z5391 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6586,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2639,Z4362⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5550 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1815 u100 100),Z7220,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2914,(R Z4944 u109 109)⟩,⟨⟨Z943,Z5741,Z943,Z943⟩,⟨Z2072,(R Z7848 u116 116),Z2072,Z2072⟩,Z3386,Z5075⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5282,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1226,Z6018,Z1226,Z1226⟩,Z2413,Z4063⟩,⟨⟨(R u76 Z481 76),Z5415,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1578,(R Z6682 u116 116),Z1578,Z1578⟩,Z2675,Z4463⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5614,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u36 Z1832 36),Z7389,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u121 Z2961 121),Z4981⟩,⟨⟨Z976,Z5771,Z976,Z976⟩,(R Z2131 u109 109),Z3530,Z5096⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5326 u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1279 121),Z6182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2501 u110 110) u128 128),Z4131⟩,⟨⟨Z535,Z5455,Z535,Z535⟩,⟨(R u65 Z1694 65),(R Z6804 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u117 Z2769 117) u125 125),(R Z4630 u109 109)⟩,⟨⟨Z864,Z5632,Z864,Z864⟩,⟨Z1937,(R Z7616 u116 116),Z1937,Z1937⟩,(R u57 Z3032 57),Z5014⟩,⟨⟨Z999,Z5797,Z999,Z999⟩,Z2207,Z3722,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5181,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5836 u109 109) u127 127),Z1114,Z1114⟩,Z2254,Z3829⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5376,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1392 u92 92),Z6430,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2608 u116 116),Z4306⟩,⟨⟨Z657,Z5489,Z657,Z657⟩,⟨(R Z1760 u100 100),Z6910,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u117 Z2854 117),Z4914⟩,⟨⟨Z910,Z5722,Z910,Z910⟩,⟨(R u71 Z2021 71),Z7808,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3234 u61 61) u64 64),Z5040⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1198,Z5866,Z1198,Z1198⟩,(R u62 (R u46 Z2356 46) 62),Z3881⟩,⟨⟨(R u65 Z428 65),(R (R Z5396 u109 109) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6610,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2662 u116 116),Z4394⟩,⟨⟨(R u71 Z745 71),Z5598,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1820 36),Z7241,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2929 u116 116) u128 128),Z4950⟩,⟨⟨Z958,(R Z5751 u127 127),Z958,Z958⟩,(R Z2079 u100 100),Z3422,(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5298,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1230 u87 87),Z6070,(R Z1230 u87 87),(R Z1230 u87 87)⟩,Z2434,Z4086⟩,⟨⟨Z485,Z5429,Z485,Z485⟩,⟨Z1591,Z6698,Z1591,Z1591⟩,Z2679,Z4554⟩,⟨⟨(R u1 Z817 1),Z5618,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1836 36),Z7498,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u126 (R u121 Z2992 121) 126),Z4985⟩,⟨⟨Z980,Z5776,Z980,Z980⟩,Z2164,Z3547,Z5116⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5344 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6214,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 (R u117 Z2538 117) 121),Z4154⟩,⟨⟨(R u76 Z574 76),Z5464,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1701 65),(R Z6816 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u117 Z2803 117) 126),Z4650⟩,⟨⟨Z882,Z5638,Z882,Z882⟩,⟨Z1963,(R Z7630 u116 116),Z1963,Z1963⟩,(R u121 Z3047 121),Z5019⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5804,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2220,Z3775,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5190,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),Z5841,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2271,Z3835⟩,⟨⟨(R u71 Z366 71),(R Z5381 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1399 28),Z6462,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2613,Z4319⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5496,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,Z7031,Z1765,Z1765⟩,Z2878,Z4919⟩,⟨⟨Z914,(R Z5729 u109 109),Z914,Z914⟩,⟨(R u36 Z2041 36),Z7823,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3353,Z5045⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5246 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,Z5962,Z1205,Z1205⟩,(R u62 (R u46 Z2364 46) 62),Z3885⟩,⟨⟨(R u76 Z469 76),Z5401,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6626,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2667,Z4434⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5603,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u36 Z1824 36),(R Z7263 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4957⟩,⟨⟨(R Z968 u87 87),(R Z5761 u109 109),(R Z968 u87 87),(R Z968 u87 87)⟩,(R u57 Z2086 57),Z3428,Z5085⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5317,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),Z6090,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2452 u127 127),Z4095⟩,⟨⟨(R Z514 u12 12),(R Z5435 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6755,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u36 Z2683 36),Z4582⟩,⟨⟨(R u65 Z845 65),Z5623,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1843 36),Z7585,(R u36 Z1843 36),(R u36 Z1843 36)⟩,Z3018,(R Z5004 u109 109)⟩,⟨⟨(R u28 Z984 28),Z5786,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2188 u110 110),Z3591,Z5120⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5349,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1339 u94 94),Z6350,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u121 Z2547 121),Z4210⟩,⟨⟨(R u76 Z581 76),(R Z5472 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u36 Z1723 36),Z6858,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u126 Z2812 126),Z4667⟩,⟨⟨Z894,Z5644,Z894,Z894⟩,⟨(R Z1975 u110 110),Z7682,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z3060 121),Z5023⟩,⟨⟨Z1023,(R Z5815 u127 127),Z1023,Z1023⟩,Z2238,Z3784,Z5162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5171 u109 109) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5821 u109 109),Z1076,Z1076⟩,Z2243,Z3818⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5366,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u28 Z1349 28),Z6386,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2576,Z4262⟩,⟨⟨Z609,(R Z5481 u109 109),Z609,Z609⟩,⟨Z1744,Z6866,Z1744,Z1744⟩,Z2825,Z4905⟩,⟨⟨Z902,(R Z5709 u109 109),Z902,Z902⟩,⟨(R u7 Z1997 7),(R Z7730 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3120 u92 92) u128 128),(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5198,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z5851 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2280,Z3861⟩,⟨⟨(R u1 Z389 1),Z5388,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1409 28),Z6522,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2634,Z4342⟩,⟨⟨(R u7 Z723 7),Z5519,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,Z7202,Z1808,Z1808⟩,(R (R Z2900 u54 54) u64 64),Z4939⟩,⟨⟨Z938,Z5736,Z938,Z938⟩,⟨Z2064,Z7831,Z2064,Z2064⟩,Z3375,(R Z5065 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5265,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1223,Z6002,Z1223,Z1223⟩,Z2402,Z4058⟩,⟨⟨(R u76 Z478 76),(R Z5407 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1560,Z6650,Z1560,Z1560⟩,(R u36 Z2672 36),Z4450⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5610,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u36 Z1829 36),Z7284,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u121 Z2955 121),(R Z4971 u109 109)⟩,⟨⟨Z973,(R (R Z5767 u109 109) u127 127),Z973,Z973⟩,(R u121 Z2119 121),Z3503,Z5092⟩⟩,⟨⟨⟨Z271,Z5322,Z271,Z271⟩,⟨(R u121 Z1274 121),Z6154,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u80 Z2487 80),(R Z4118 u127 127)⟩,⟨⟨(R u76 Z525 76),Z5441,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6762 u116 116),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u117 Z2761 117),(R Z4618 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5629 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u69 69) u109 109),Z7605,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u57 Z3029 57),Z5010⟩,⟨⟨Z989,(R Z5794 u109 109),Z989,Z989⟩,Z2198,Z3658,(R Z5126 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5830 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2248,Z3826⟩,⟨⟨(R u7 Z341 7),Z5373,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1389 u92 92),Z6414,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2586 u54 54) u58 58),(R Z4282 u109 109)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5486 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1757,Z6878,Z1757,Z1757⟩,(R Z2849 u53 53),Z4911⟩,⟨⟨Z906,Z5714,Z906,Z906⟩,⟨(R u71 Z2013 71),Z7798,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3231,Z5036⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5209,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5860,Z1193,Z1193⟩,(R Z2289 u100 100),Z3868⟩,⟨⟨(R u65 Z421 65),(R Z5392 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z6594 u116 116),Z1447,Z1447⟩,Z2658,Z4363⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5559 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1816 u100 100),Z7224,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2925 u116 116) u128 128),Z4945⟩,⟨⟨Z945,Z5744,Z945,Z945⟩,Z2076,Z3388,Z5077⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5283,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1227,(R Z6022 u116 116),Z1227,Z1227⟩,Z2418,Z4070⟩,⟨⟨(R u76 Z482 76),(R Z5416 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1580,Z6686,Z1580,Z1580⟩,(R u36 Z2676 36),(R Z4466 u127 127)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5615,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u36 Z1833 36),Z7392,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z2962 121),Z4982⟩,⟨⟨Z977,Z5772,Z977,Z977⟩,Z2136,Z3534,Z5099⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5341,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1288,Z6198,Z1288,Z1288⟩,Z2507,Z4138⟩,⟨⟨Z538,(R Z5456 u109 109),Z538,Z538⟩,⟨(R u65 Z1695 65),Z6807,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u117 Z2770 117) u125 125),(R Z4642 u109 109)⟩,⟨⟨Z875,Z5633,Z875,Z875⟩,⟨(R u46 Z1942 46),Z7624,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z3033 57),Z5015⟩,⟨⟨Z1002,Z5799,Z1002,Z1002⟩,Z2210,Z3756,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5182 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5837 u109 109) u127 127),Z1115,Z1115⟩,(R u36 Z2256 36),Z3830⟩,⟨⟨(R u71 Z363 71),Z5377,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1395 28),Z6434,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2610 u116 116),Z4307⟩,⟨⟨(R u46 Z659 46),Z5492,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1761 u100 100),Z7018,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2857,Z4915⟩,⟨⟨Z911,(R Z5724 u127 127),Z911,Z911⟩,⟨(R u71 Z2022 71),(R Z7810 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3326,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5237,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R Z5868 u127 127),Z1200,Z1200⟩,(R u62 (R u46 Z2358 46) 62),Z3882⟩,⟨⟨Z440,Z5397,Z440,Z440⟩,⟨Z1484,Z6614,Z1484,Z1484⟩,(R Z2663 u116 116),Z4414⟩,⟨⟨(R u71 Z748 71),(R Z5600 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1821 36),(R Z7246 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2930 u116 116) u128 128),Z4953⟩,⟨⟨(R Z964 u87 87),Z5754,(R Z964 u87 87),(R Z964 u87 87)⟩,(R Z2081 u100 100),Z3424,Z5081⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5301,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1231 u87 87),Z6074,(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R (R Z2448 u109 109) u127 127),(R Z4091 u109 109)⟩,⟨⟨Z486,Z5432,Z486,Z486⟩,⟨(R Z1600 u87 87),(R Z6702 u116 116),(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R u36 Z2680 36),Z4562⟩,⟨⟨(R u1 Z823 1),Z5619,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1837 36),(R Z7499 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u126 (R u121 Z2996 121) 126),Z4988⟩,⟨⟨(R u28 Z981 28),Z5777,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2183 u110 110),Z3564,Z5117⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5345,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1322,Z6218,Z1322,Z1322⟩,(R u121 Z2541 121),(R Z4159 u109 109)⟩,⟨⟨(R u76 Z576 76),(R Z5465 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1704 65),(R Z6837 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u117 Z2806 117) 126),Z4654⟩,⟨⟨Z887,Z5640,Z887,Z887⟩,⟨Z1969,(R Z7632 u116 116),Z1969,Z1969⟩,(R u121 Z3048 121),(R Z5020 u127 127)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5805,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2224,Z3776,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5191 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1128 u94 94),(R Z5842 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u76 Z2272 76),Z3854⟩,⟨⟨(R u71 Z367 71),Z5383,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1401 28),Z6502,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2619,Z4330⟩,⟨⟨Z705,Z5497,Z705,Z705⟩,⟨(R u36 Z1773 36),(R Z7032 u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2885,Z4927⟩,⟨⟨Z915,(R Z5730 u109 109),Z915,Z915⟩,⟨(R u36 Z2042 36),(R Z7825 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3355,Z5049⟩⟩,⟨⟨⟨Z87,Z5258,Z87,Z87⟩,⟨Z1207,Z5974,Z1207,Z1207⟩,(R u62 (R u46 Z2365 46) 62),Z3935⟩,⟨⟨(R u76 Z470 76),(R Z5402 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6634,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2668,(R Z4438 u109 109)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5606,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u36 Z1825 36),Z7264,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2949 121),(R Z4958 u109 109)⟩,⟨⟨(R Z969 u87 87),(R Z5762 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u57 Z2089 57),Z3443,Z5086⟩⟩,⟨⟨⟨Z247,Z5318,Z247,Z247⟩,⟨(R u121 Z1265 121),(R Z6094 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2453 u109 109) u127 127),Z4098⟩,⟨⟨(R Z515 u12 12),Z5436,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6756,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,Z2684,(R Z4586 u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z5624 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z7586 u116 116),Z1898,Z1898⟩,(R u57 Z3019 57),Z5005⟩,⟨⟨(R u28 Z985 28),(R Z5789 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,Z2189,Z3610,Z5121⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6358,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u121 Z2548 121),Z4214⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5473 u109 109),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u36 Z1724 36),Z6859,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u126 Z2813 126),(R Z4670 u127 127)⟩,⟨⟨Z895,Z5645,Z895,Z895⟩,⟨(R Z1976 u110 110),(R Z7703 u116 116),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3071,Z5024⟩,⟨⟨Z1054,(R Z5816 u127 127),Z1054,Z1054⟩,Z2239,Z3786,Z5163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21437 ok21437)
