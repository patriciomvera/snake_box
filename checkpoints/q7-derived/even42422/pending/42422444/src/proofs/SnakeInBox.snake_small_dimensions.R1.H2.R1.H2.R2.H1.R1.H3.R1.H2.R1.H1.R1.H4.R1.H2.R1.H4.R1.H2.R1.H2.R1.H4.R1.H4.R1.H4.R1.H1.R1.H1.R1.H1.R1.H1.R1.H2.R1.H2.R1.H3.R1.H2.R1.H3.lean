import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s19939 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527136373262611120182) (lf 155653) (lf 155653)) (node (lf 9076653868811560468630) (lf 138000521658388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 130307497435301) (lf 981870486713958428)) (node (node (lf 5436088337) (lf 1008908577555513402) (lf 5436088337) (lf 5436088337)) (node (lf 8338874188302428700867) (lf 1130517867088445482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1666396739890462770) (lf 100059182432296)) (node (node (lf 18143888187405) (lf 8633995070778330677320) (lf 18143888187405) (lf 18143888187405)) (node (lf 1679437) (lf 936845489583292438) (lf 1679437) (lf 1679437)) (lf 3285391) (lf 123151745466408)) (node (node (lf 10994736881380117200906) (lf 1008926169741606998) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 16711885001) (lf 3260743) (lf 837769590141796404))) (node (node (node (lf 872488965) (lf 9150485880549023481910) (lf 872488965) (lf 872488965)) (node (lf 9224227824150619963546) (lf 1130522263792844822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1108016365720846534) (lf 7527109337371195686940)) (node (node (lf 10537312403) (lf 9150611983537613340730) (lf 10537312403) (lf 10537312403)) (node (lf 98531217821735768226848774) (lf 138003206242392) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9224480056518695862450) (lf 981884780365135912)) (node (node (lf 4228112407) (lf 8634058121173113978952) (lf 4228112407) (lf 4228112407)) (node (lf 5436465223) (lf 118759605272664) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 1117019159478976552)) (node (node (lf 95119232770189) (lf 8634103167064992415834) (lf 95119232770189) (lf 95119232770189)) (lf 745549) (lf 3539307) (lf 1026926274868150324))) (node (node (node (lf 73735) (lf 8486484158687564480566) (lf 73735) (lf 73735)) (node (lf 106115691405495) (lf 1130496975696117792) (lf 106115691405495) (lf 106115691405495)) (lf 991305) (lf 900805693153017884)) (node (node (lf 10805747849) (lf 8486421113790339317824) (lf 10805747849) (lf 10805747849)) (node (lf 4899512329) (lf 1130514570432561222) (lf 4899512329) (lf 4899512329)) (lf 206716307161176) (lf 900825483422728232)) (node (node (lf 15235113123) (lf 1117004865827668044) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 7969885260326791331908) (lf 1728595) (lf 1728595)) (lf 3260711) (lf 8043645201829859950636)) (node (node (lf 1564839) (lf 1130494775062216712) (lf 1564839) (lf 1564839)) (lf 1827034) (lf 3187075) (lf 5772050484))) (node (node (node (lf 42334217805837) (lf 8412580091001303466042) (lf 42334217805837) (lf 42334217805837)) (node (lf 9445602264933595480224) (lf 1103500666968145956) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906726061) (lf 8265123215508996046876)) (node (node (lf 85232590831888008332066826) (lf 8486484164185122619456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 972891882211803272) (lf 7453367386077380771848) (lf 972891882211803272) (lf 972891882211803272)) (lf 2007277) (lf 1035937872303685672)) (node (node (lf 56628540153895) (lf 126450683002964) (lf 56628540153895) (lf 56628540153895)) (lf 1777753) (lf 3359035) (lf 1053936877918912556)) (node (node (lf 169328347856932) (lf 1130484879725854732) (lf 169328347856932) (lf 169328347856932)) (lf 1153045214564843680) (lf 864776894657396764) (lf 1117015860944044084)))) (node (node (node (node (lf 548875) (lf 8412580088802280210486) (lf 548875) (lf 548875)) (node (lf 16711688377) (lf 1130488178931875862) (lf 16711688377) (lf 16711688377)) (lf 9003074083391570215076) (lf 6863008536317934354460)) (node (node (lf 3422773267) (lf 1116994970223018042) (lf 3422773267) (lf 3422773267)) (node (lf 97926681115941660810297348) (lf 16845832368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2007251) (lf 5637570600)) (node (node (lf 88521223348365) (lf 1008916274136907848) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912724082885) (lf 7674701301061115166742) (lf 114912724082885) (lf 114912724082885)) (lf 3383707) (lf 136347495612456)) (node (node (lf 129205167038635) (lf 1035951066443415638) (lf 129205167038635) (lf 129205167038635)) (lf 6376087627) (lf 3178833) (lf 100061329932340))) (node (node (node (lf 1409392645) (lf 9150503894947532996662) (lf 1409392645) (lf 1409392645)) (node (lf 12685107373) (lf 1130493676758532122) (lf 12685107373) (lf 12685107373)) (lf 1108016365720617126) (lf 8633913981795782049820)) (node (node (lf 10256632915856606773254) (lf 7527172407557188288576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15436669122) (lf 138001461477438) (lf 15436669122) (lf 15436669122)) (lf 991351) (lf 1053942375476805672)) (node (node (lf 10625756950164884652048) (lf 9150593976835685220424) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6375989323) (lf 1071964475265761348) (lf 6375989323) (lf 6375989323)) (lf 3227927) (lf 1116987273641361452)) (node (node (lf 130303739076749) (lf 9150639022727563657306) (lf 130303739076749) (lf 130303739076749)) (lf 794653) (lf 3457393) (lf 918844280247222324))) (node (node (node (lf 1122313) (lf 8634085132875273601078) (lf 1122313) (lf 1122313)) (node (lf 105565935583414) (lf 1130511269347491872) (lf 105565935583414) (lf 105565935583414)) (lf 1925227) (lf 918820091528314908)) (node (node (lf 12416458889) (lf 1008911876090396736) (lf 12416458889) (lf 12416458889)) (node (lf 119310502125765) (lf 1130517869235929162) (lf 119310502125765) (lf 119310502125765)) (lf 9445854497302812229816) (lf 981890277923356712)) (node (node (lf 29140078370853) (lf 9150566957436944203852) (lf 29140078370853) (lf 29140078370853)) (lf 14698569923) (lf 3260715) (lf 900814489246040108)) (node (node (lf 12953460909) (lf 138001058430984) (lf 12953460909) (lf 12953460909)) (lf 6510338081) (lf 3383707) (lf 126450682986548))) (node (node (node (lf 112710479093893) (lf 7527172404258653405242) (lf 112710479093893) (lf 112710479093893)) (node (lf 4765294659) (lf 138000521805862) (lf 4765294659) (lf 4765294659)) (lf 1067481769849749676) (lf 8412724189696705167388)) (node (node (lf 120407060603027) (lf 8486511185782886891584) (lf 120407060603027) (lf 120407060603027)) (node (lf 99739700883462732043010058) (lf 1071953477733564428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449862207) (lf 981896874993221672)) (node (node (lf 10847144912192639614982) (lf 1035947767908483156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 53332287348809) (lf 3522875) (lf 1035922479141011500)) (node (node (lf 1499191) (lf 1130496974353940492) (lf 1499191) (lf 1499191)) (lf 7181492323) (lf 85767678656540) (lf 1117019159478976564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527172402059630149686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1414164371814629418) (lf 1130494776001740822) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7449927719) (lf 819740899725983772)) (node (node (lf 14161191059) (lf 8265123232001670463546) (lf 14161191059) (lf 14161191059)) (node (lf 125907571875973) (lf 138001864065092) (lf 125907571875973) (lf 125907571875973)) (lf 2023635) (lf 126450682724392)) (node (node (lf 846763051944411276) (lf 1117002666804412488) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912724033677) (lf 936845490254381088) (lf 114912724033677) (lf 114912724033677)) (lf 3260681) (lf 1117012562409111592)) (node (node (lf 1417261) (lf 1053967664244621398) (lf 1417261) (lf 1417261)) (lf 122610245066907) (lf 3318163) (lf 1116992771199516724))) (node (node (node (lf 11074084997) (lf 1035927976699134006) (lf 11074084997) (lf 11074084997)) (node (lf 12684992669) (lf 138001058578458) (lf 12684992669) (lf 12684992669)) (lf 991335) (lf 864776896133988380)) (node (node (lf 12215050386) (lf 8412616123096857378880) (lf 12215050386) (lf 12215050386)) (node (lf 40136939708425) (lf 1130512370872401982) (lf 40136939708425) (lf 40136939708425)) (lf 974903) (lf 918836583665713192)) (node (node (lf 123708011454621) (lf 8634112164368642523208) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449862223) (lf 1071967773800644682) (lf 7449862223) (lf 7449862223)) (lf 3195163) (lf 8486322023603420708908)) (node (node (lf 8707709976289488437388) (lf 9150621011627589025888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1826911) (lf 3424627) (lf 1008916274136809524))) (node (node (node (lf 9740205152083120300038) (lf 9150611981338590085174) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 21475368992) (lf 1130525562998865952) (lf 21475368992) (lf 21475368992)) (lf 1630363545428901930) (lf 981870486714220572)) (node (node (lf 828750302433935496) (lf 1116998268757901376) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 119310502125705) (lf 1130534362313244752) (lf 119310502125705) (lf 119310502125705)) (lf 2056411) (lf 1053947873035026472)) (node (node (lf 125905692565667) (lf 9150593979034708475980) (lf 125905692565667) (lf 125905692565667)) (lf 5973385237) (lf 3522861) (lf 918828887621337132)) (node (node (lf 3959857203) (lf 1103490769484300296) (lf 3959857203) (lf 3959857203)) (lf 6510288929) (lf 3539327) (lf 126450683002932))) (node (node (node (lf 112161729912964) (lf 8412616119798322495546) (lf 112161729912964) (lf 112161729912964)) (node (lf 13624713411) (lf 1130525563401519142) (lf 13624713411) (lf 13624713411)) (lf 909415) (lf 9150611967044938924060)) (node (node (lf 981886983818403986) (lf 8634112159970596012096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 129206375243971) (lf 792724803814735892) (lf 129206375243971) (lf 129206375243971)) (lf 210014103650366) (lf 1117004865827602472)) (node (node (lf 22542605918217) (lf 1035951066443415636) (lf 22542605918217) (lf 22542605918217)) (lf 66526963769429) (lf 3440961) (lf 8634058105779951190060)) (node (node (lf 101717107957927) (lf 1130512367516958732) (lf 101717107957927) (lf 101717107957927)) (lf 15369789603) (lf 1035913683047612444) (lf 837769591886659638)))) (node (node (node (node (lf 1335443) (lf 8265042165009354391606) (lf 1335443) (lf 1335443)) (node (lf 105015911276715) (lf 138001058545686) (lf 105015911276715) (lf 105015911276715)) (lf 127008828350631) (lf 8633895967397272535068)) (node (node (lf 14161240211) (lf 8412724206189379584058) (lf 14161240211) (lf 14161240211)) (node (lf 1026932878448541828) (lf 138002266718282) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056371) (lf 864791188308672552)) (node (node (lf 4228128799) (lf 1035937872303800392) (lf 4228128799) (lf 4228128799)) (node (lf 1062963875027697804) (lf 101166882275366) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3244301) (lf 1117015860944044072)) (node (node (lf 164929764360204) (lf 8412724223781565628506) (lf 164929764360204) (lf 164929764360204)) (lf 1126021967331803290) (lf 3359083) (lf 900825483422728244))) (node (node (node (lf 13221601413) (lf 1035927976699150390) (lf 13221601413) (lf 13221601413)) (node (lf 4362592315) (lf 1130525562596212762) (lf 4362592315) (lf 4362592315)) (lf 827465) (lf 8633941003393546321948)) (node (node (lf 10805764233) (lf 918839882737614912) (lf 10805764233) (lf 10805764233)) (node (lf 5973286983) (lf 1130525565012131902) (lf 5973286983) (lf 5973286983)) (lf 16577781943) (lf 1026922976333217832)) (node (node (lf 11208532131) (lf 1008918473160163404) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556937) (lf 972881985465417790) (lf 123709085556937) (lf 123709085556937)) (lf 3277089) (lf 8264979109117012951084)) (node (node (lf 1958065) (lf 9150639029324633423974) (lf 1958065) (lf 1958065)) (lf 6376087639) (lf 3408249) (lf 1117002666804314164))) (node (node (node (lf 221195) (lf 864793388674187322) (lf 221195) (lf 221195)) (node (lf 106115288670369) (lf 138000521789476) (lf 106115288670369) (lf 106115288670369)) (lf 9224444023324234301610) (lf 1053928081825890332)) (node (node (lf 972878685320429704) (lf 1053947873035206720) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 972891882211819716) (lf 7231889363602151653384) (lf 972891882211819716) (lf 972891882211819716)) (lf 2056381) (lf 109956934729768)) (node (node (lf 125355399856260) (lf 9150639015030982262860) (lf 125355399856260) (lf 125355399856260)) (lf 52232775720983) (lf 3473717) (lf 981879282807242796)) (node (node (lf 12282388627) (lf 1103500665089097736) (lf 12282388627) (lf 12282388627)) (lf 141302345490593) (lf 109956934729739) (lf 1053962166686400564))) (node (node (node (lf 2214731789) (lf 8265060181606887161914) (lf 2214731789) (lf 2214731789)) (node (lf 14161600707) (lf 138001058709546) (lf 14161600707) (lf 14161600707)) (lf 909393) (lf 94563637493800)) (node (node (lf 18143888236557) (lf 918844280918343752) (lf 18143888236557) (lf 18143888236557)) (node (lf 128656552321218) (lf 7010456384819777716246) (lf 128656552321218) (lf 128656552321218)) (lf 141303889002688) (lf 125351037141032)) (node (node (lf 1400875) (lf 1117018059967332436) (lf 1400875) (lf 1400875)) (lf 12691900403601495457864) (lf 3195205) (lf 9150593961442522431532)) (node (node (lf 100617327796375) (lf 1130488178797658132) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 8264916049926136627228) (lf 8486340043499488362550))))) (node (node (node (node (node (lf 286725) (lf 864791189650931766) (lf 286725) (lf 286725)) (node (lf 12953526455) (lf 1130507970007253012) (lf 12953526455) (lf 12953526455)) (lf 1099008066820260036) (lf 1008892084880834588)) (node (node (lf 1204243) (lf 1026922976333430842) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 1130525563669954602) (lf 1613893) (lf 1613893)) (lf 2023669) (lf 105557411659816)) (node (node (lf 88521223397517) (lf 9150503904843137646664) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436448843) (lf 972874286602321942) (lf 5436448843) (lf 5436448843)) (lf 3318163) (lf 125351037157416)) (node (node (lf 12550774955) (lf 1035947767908483158) (lf 12550774955) (lf 12550774955)) (lf 136354476007624) (lf 3342663) (lf 864791188308672564))) (node (node (node (lf 1409359877) (lf 918834385179476022) (lf 1409359877) (lf 1409359877)) (node (lf 9224218816401005428890) (lf 1130525562327777302) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1108016365720846502) (lf 837755298235498524)) (node (node (lf 10537312389) (lf 8634112156672061128762) (lf 10537312389) (lf 10537312389)) (node (lf 127007083520195) (lf 138003608895582) (lf 127007083520195) (lf 127007083520195)) (lf 2040053) (lf 1008906378532012072)) (node (node (lf 6375858207) (lf 9150566955237920948296) (lf 6375858207) (lf 6375858207)) (node (lf 6376005711) (lf 130854233178222) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 1117021358502264872)) (node (node (lf 97318390243469) (lf 9150612001129799385178) (lf 97318390243469) (lf 97318390243469)) (lf 745501) (lf 3285391) (lf 1035933474257109044))) (node (node (node (lf 188423) (lf 8634058111277509328950) (lf 188423) (lf 188423)) (node (lf 12953575611) (lf 134701986873376) (lf 12953575611) (lf 12953575611)) (lf 991273) (lf 8412616103305648078876)) (node (node (lf 12416458901) (lf 9150503900445091135552) (lf 12416458901) (lf 12416458901)) (node (lf 5436416009) (lf 1130517868967493702) (lf 5436416009) (lf 5436416009)) (lf 141303956299993) (lf 918839882200645672)) (node (node (lf 8338730055520019054755) (lf 1035940071327055948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 8781541999571487998020) (lf 5839167571) (lf 5839167571)) (lf 3309863) (lf 8265006130714777223212)) (node (node (lf 1958055) (lf 1130496974085505032) (lf 1958055) (lf 1958055)) (lf 1843297) (lf 3219847) (lf 119852807913524))) (node (node (node (lf 80999653353768227677749252) (lf 8486367067296275890234) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9445602264933327044768) (lf 1130534359360454692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15906676941) (lf 8412697168098940895260)) (node (node (lf 85232590957989897477251082) (lf 8634058116775067467840) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1663051) (lf 7969876220142187741192) (lf 1663051) (lf 1663051)) (lf 2007229) (lf 1117002666804314152)) (node (node (lf 10846928731713944436742) (lf 136347495612500) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 53332287348821) (lf 3391803) (lf 1116987273641623596)) (node (node (lf 169328347856916) (lf 1130488178260787212) (lf 169328347856916) (lf 169328347856916)) (lf 1153045214162190496) (lf 900805692213231644) (lf 1035953265466703924)))) (node (node (node (node (lf 286739) (lf 8486367065097252634678) (lf 286739) (lf 286739)) (node (lf 136352328261814) (lf 1130491477466808342) (lf 136352328261814) (lf 136352328261814)) (lf 1099008066820014244) (lf 7084369465202851627036)) (node (node (lf 10134659219) (lf 1008908577555529786) (lf 10134659219) (lf 10134659219)) (node (lf 125907571876035) (lf 134702926528574) (lf 125907571876035) (lf 125907571876035)) (lf 2007219) (lf 119852807651368)) (node (node (lf 720662262378037388) (lf 1026930672914825288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912724082829) (lf 7969849206241004863510) (lf 114912724082829) (lf 114912724082829)) (lf 3178761) (lf 1008926169741606952)) (node (node (lf 15772115115) (lf 1053965465221333078) (lf 15772115115) (lf 15772115115)) (lf 6376087579) (lf 3359063) (lf 1008906378532012084))) (node (node (node (lf 4630683653) (lf 981884780365381686) (lf 4630683653) (lf 4630683653)) (node (lf 12685107357) (lf 1130494776270176282) (lf 12685107357) (lf 12685107357)) (lf 9076870067985174806694) (lf 9150422815860589019164)) (node (node (lf 10256777031044682629126) (lf 900825484228100160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1646665) (lf 138002266783818) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 1116992771199516712)) (node (node (lf 10625756967207516225564) (lf 8486529204579442917448) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7449731147) (lf 936857585956028486) (lf 7449731147) (lf 7449731147)) (lf 3277079) (lf 819749695819005996)) (node (node (lf 8707709976289488486564) (lf 8634103170363527299168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 696397) (lf 3482023) (lf 109956800512052))) (node (node (node (lf 9740061023700435124228) (lf 9150593966940080570422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1581121) (lf 1130512368859136032) (lf 1581121) (lf 1581121)) (lf 61030076604459) (lf 8043699236229295472668)) (node (node (lf 14563942537) (lf 1026926274868314176) (lf 14563942537) (lf 14563942537)) (node (lf 110514274869385) (lf 1130525565817438282) (lf 110514274869385) (lf 110514274869385)) (lf 1121531563521802424) (lf 1008911876090232872)) (node (node (lf 55528357437477) (lf 8412724216084984234060) (lf 55528357437477) (lf 55528357437477)) (lf 14698569875) (lf 3391789) (lf 8265042159511796252716)) (node (node (lf 12886352044) (lf 1130507969201946632) (lf 12886352044) (lf 12886352044)) (lf 53332690018337) (lf 3408255) (lf 128649974677556))) (node (node (node (lf 112711552966797) (lf 900822185693216826) (lf 112711552966797) (lf 112711552966797)) (node (lf 5033730115) (lf 138001058676774) (lf 5033730115) (lf 5033730115)) (lf 1957999) (lf 8486511165991677591580)) (node (node (lf 120409073885339) (lf 8634085138372831739968) (lf 120409073885339) (lf 120409073885339)) (node (lf 99740291233317385855918090) (lf 1071957875780075532) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 210014640652382) (lf 1008918473160097832)) (node (node (lf 127005875298467) (lf 1053962166686400596) (lf 127005875298467) (lf 127005875298467)) (lf 66526963769431) (lf 3350935) (lf 1116987273641639980)) (node (node (lf 34638307581975) (lf 134701986709516) (lf 34638307581975) (lf 34638307581975)) (lf 15504023779) (lf 981870486713860124) (lf 1117021358502264884)))) (node (node (node (node (lf 1204357) (lf 900819986669961270) (lf 1204357) (lf 1204357)) (node (lf 1414164371814629402) (lf 1130496975025029142) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6912794663) (lf 8043600157037493141532)) (node (node (lf 10403111059) (lf 8486484160886587736122) (lf 10403111059) (lf 10403111059)) (node (lf 125907840311429) (lf 134703463399494) (lf 125907840311429) (lf 125907840311429)) (lf 2023603) (lf 128649974415400)) (node (node (lf 846764701413179532) (lf 981894675970048072) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 130306155323533) (lf 1071953479075741728) (lf 130306155323533) (lf 130306155323533)) (lf 3293449) (lf 1026943867054456872)) (node (node (lf 24741897609229) (lf 1117018059967332438) (lf 24741897609229) (lf 24741897609229)) (lf 122610245001371) (lf 3375461) (lf 102260219002932))) (node (node (node (lf 13221568645) (lf 1053942375477051446) (lf 13221568645) (lf 13221568645)) (node (lf 864795044787617948) (lf 1130507970409906202) (lf 864795044787617948) (lf 864795044787617948)) (lf 843849) (lf 8043645193033766928412)) (node (node (lf 10805764245) (lf 8486403099391829803072) (lf 10805764245) (lf 10805764245)) (node (lf 48933703852103) (lf 1130514569895690302) (lf 48933703852103) (lf 48933703852103)) (lf 7986667575) (lf 102260219002920)) (node (node (lf 15101075617) (lf 9150620998433449492552) (lf 15101075617) (lf 15101075617)) (node (lf 1712209) (lf 972891880533196880) (lf 1712209) (lf 1712209)) (lf 3277083) (lf 8633895976193365557292)) (node (node (lf 1450155) (lf 9150639026026098540640) (lf 1450155) (lf 1450155)) (lf 53332690034775) (lf 3473779) (lf 1026930672914726964))) (node (node (node (lf 13490004101) (lf 9150620988537844842550) (lf 13490004101) (lf 13490004101)) (node (lf 106115691389105) (lf 1130534359092019232) (lf 106115691389105) (lf 106115691389105)) (lf 131407411962027) (lf 1008892084881096732)) (node (node (lf 972865490509791368) (lf 1008911876090413120) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 114912455598217) (lf 1130525566756962392) (lf 114912455598217) (lf 114912455598217)) (lf 2056379) (lf 1116998268757737512)) (node (node (lf 125905692565637) (lf 9150611993433217990732) (lf 125905692565637) (lf 125905692565637)) (lf 48933972254741) (lf 3375413) (lf 8265060173910305767468)) (node (node (lf 3959873587) (lf 1130512367248523272) (lf 3959873587) (lf 3959873587)) (lf 123710025179345) (lf 1053942375476805639) (lf 128649974693940))) (node (node (node (lf 112161730035853) (lf 8633977048683239768122) (lf 112161730035853) (lf 112161730035853)) (node (lf 14161584323) (lf 1130534359494672422) (lf 14161584323) (lf 14161584323)) (lf 7449960551) (lf 8634112140179386712092)) (node (node (lf 119859250946194) (lf 9150620994035402981440) (lf 119859250946194) (lf 119859250946194)) (node (lf 129207314784459) (lf 936845489449074708) (lf 129207314784459) (lf 129207314784459)) (lf 17249018081) (lf 5772050472)) (node (node (lf 2751782949) (lf 1053965465221333076) (lf 2751782949) (lf 2751782949)) (lf 66526426865737) (lf 3473729) (lf 9150566939844758159404)) (node (node (lf 101717107957911) (lf 1130514566540247052) (lf 101717107957911) (lf 101717107957911)) (lf 15772475619) (lf 1116978477548240924) (lf 8043618185729653817398)))) (node (node (node (node (lf 1597587) (lf 8412616117599299239990) (lf 1597587) (lf 1597587)) (node (lf 102816351084699) (lf 1130507970141470742) (lf 102816351084699) (lf 102816351084699)) (lf 135805726941383) (lf 9150404801462079504412)) (node (node (lf 7748434236364146507923) (lf 8486511182484352008250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 134704134488144) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 900819985864507432)) (node (node (lf 2080595991) (lf 1053952271081717832) (lf 2080595991) (lf 2080595991)) (node (lf 1062962225558880396) (lf 972874287676063782) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3260685) (lf 1035953265466703912)) (node (node (lf 97318390292645) (lf 8486511200076538052698) (lf 97318390292645) (lf 97318390292645)) (lf 1126020317460381850) (lf 3391851) (lf 105558753935412))) (node (node (node (lf 11074183301) (lf 1053942375477067830) (lf 11074183301) (lf 11074183301)) (node (lf 4362592311) (lf 1130534358689366042) (lf 4362592311) (lf 4362592311)) (lf 827433) (lf 9150449837458353291292)) (node (node (lf 12416458903) (lf 918839882871832640) (lf 12416458903) (lf 12416458903)) (node (lf 4899528713) (lf 1130534361105285182) (lf 4899528713) (lf 4899528713)) (lf 136356019617974) (lf 1035930175722176552)) (node (node (lf 11476967587) (lf 1026932871938080844) (lf 11476967587) (lf 11476967587)) (node (lf 14027423944) (lf 7969885257028256448574) (lf 14027423944) (lf 14027423944)) (lf 3162407) (lf 9150422824656682041388)) (node (node (lf 1400999) (lf 1130485978969063432) (lf 1400999) (lf 1400999)) (lf 15034212570) (lf 3424633) (lf 112155823800372))) (node (node (node (lf 352267) (lf 864793388808405050) (lf 352267) (lf 352267)) (node (lf 7121298999747529801888) (lf 1103489671851704356) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9224435015574619766954) (lf 1116978477548601372)) (node (node (lf 972878685320413320) (lf 1116998268757917760) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 936859236700815496) (lf 972874285662797832) (lf 936859236700815496) (lf 936859236700815496)) (lf 2105589) (lf 981894675969933352)) (node (node (lf 125355869642884) (lf 119852807929940) (lf 125355869642884) (lf 125355869642884)) (lf 48934106488855) (lf 3522869) (lf 1008900880974118956)) (node (node (lf 12550824099) (lf 1130522262853320712) (lf 12550824099) (lf 12550824099)) (lf 1153045214564909264) (lf 126450683002891) (lf 1117012562409111604))) (node (node (node (lf 5435957261) (lf 9150503897146556252218) (lf 5435957261) (lf 5435957261)) (node (lf 15235342531) (lf 1130507971483648042) (lf 15235342531) (lf 15235342531)) (lf 24696963152) (lf 1008900880973791272)) (node (node (lf 2214830107) (lf 8043699260418551283784) (lf 2214830107) (lf 2214830107)) (node (lf 128657491853515) (lf 7010483406417541988374) (lf 128657491853515) (lf 128657491853515)) (lf 3187075) (lf 126450682986536)) (node (node (lf 58827831877675) (lf 1053968763756265556) (lf 58827831877675) (lf 58827831877675)) (lf 136904298930377) (lf 3162439) (lf 9150611975841031946284)) (node (node (lf 9076653869361651925158) (lf 1130491477332590612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6778560549) (lf 900805692213329948) (lf 8633913996089433210934))))) (node (node (node (node (node (lf 548869) (lf 8043645207327418089526) (lf 548869) (lf 548869)) (node (lf 136902151184567) (lf 1130525562193559572) (lf 136902151184567) (lf 136902151184567)) (lf 1099008066820260004) (lf 1053928081825628188)) (node (node (lf 1543675923) (lf 1035930175722389562) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 1130534359763107882) (lf 46734412161093) (lf 46734412161093)) (lf 2056437) (lf 109955995041832)) (node (node (lf 103914654638235) (lf 109956934828104) (lf 103914654638235) (lf 103914654638235)) (node (lf 44535388921869) (lf 1071953478404653078) (lf 44535388921869) (lf 44535388921869)) (lf 3449251) (lf 126450683002920)) (node (node (lf 15772000427) (lf 1117012562409111638) (lf 15772000427) (lf 15772000427)) (lf 1794139) (lf 3195211) (lf 900819985864507444))) (node (node (node (lf 2483101701) (lf 8265060179407863906358) (lf 2483101701) (lf 2483101701)) (node (lf 9224227823600260169882) (lf 1130534358420930582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1071983720075411622) (lf 8043618171436002656284)) (node (node (lf 85771907383428) (lf 9150620990736868098106) (lf 85771907383428) (lf 85771907383428)) (node (lf 13423403202) (lf 134706147754094) (lf 13423403202) (lf 13423403202)) (lf 2007269) (lf 1026920777309929512)) (node (node (lf 1318945) (lf 8412724213885960978504) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 936853187909517374) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 94563637559340)) (node (node (lf 130304007577741) (lf 8634112174264247173210) (lf 130304007577741) (lf 130304007577741)) (lf 794709) (lf 3375473) (lf 1053947873035026484))) (node (node (node (lf 319495) (lf 9150566945342316298294) (lf 319495) (lf 319495)) (node (lf 12953575607) (lf 138000521756704) (lf 12953575607) (lf 12953575607)) (lf 598057) (lf 8486403079600620503068)) (node (node (lf 12416360585) (lf 105558888316992) (lf 12416360585) (lf 12416360585)) (node (lf 5973286921) (lf 1130525565549002822) (lf 5973286921) (lf 5973286921)) (lf 1153058410315284696) (lf 105558753935400)) (node (node (lf 1351717) (lf 1117004865827684428) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 8781587035567761784900) (lf 6107603027) (lf 6107603027)) (lf 3195179) (lf 9150449846254446313516)) (node (node (lf 1958079) (lf 134701986676744) (lf 1958079) (lf 1958079)) (lf 6510338137) (lf 3416479) (lf 123151745450036))) (node (node (node (lf 81000833945388945089052676) (lf 8633941019886220738618) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9445602263833815416992) (lf 1130496976098770982) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15906676909) (lf 8634058096983858167836)) (node (node (lf 85232590957989897410068490) (lf 9150566950839874437184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979623499) (lf 8781532959386884407304) (lf 58829979623499) (lf 58829979623499)) (lf 1941693) (lf 112155823800360)) (node (node (lf 10847144904496058220550) (lf 1008926169741606996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 48934106603593) (lf 3440955) (lf 981879282807259180)) (node (node (lf 1387137825643986964) (lf 1130491476795719692) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1859683) (lf 918820090991149084) (lf 1117018059967332404)))) (node (node (node (node (lf 548883) (lf 8633941017687197483062) (lf 548883) (lf 548883)) (node (lf 1531963) (lf 1103472078725873686) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 7379517370382741323804)) (node (node (lf 10403094675) (lf 1035930175722405946) (lf 10403094675) (lf 10403094675)) (node (lf 125907840311491) (lf 138001461411902) (lf 125907840311491) (lf 125907840311491)) (lf 2056439) (lf 123151745187880)) (node (node (lf 846764701413228692) (lf 1035937872303784008) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 112713566560397) (lf 8191210135125922136086) (lf 112713566560397) (lf 112713566560397)) (lf 3211529) (lf 1026940568519524392)) (node (node (lf 129205167022243) (lf 1117015860944044118) (lf 129205167022243) (lf 129205167022243)) (lf 6107521051) (lf 3178841) (lf 1035927976698888244))) (node (node (node (lf 9463472261) (lf 1008906378532257846) (lf 9463472261) (lf 9463472261)) (node (lf 12953559213) (lf 1130496975293464602) (lf 12953559213) (lf 12953559213)) (lf 843877) (lf 7527136358968959959068)) (node (node (lf 84023517546408279781031942) (lf 900825484362317888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535120453701) (lf 138004682702958) (lf 44535120453701) (lf 44535120453701)) (lf 974951) (lf 864793387331960872)) (node (node (lf 12953329821) (lf 8634103157169387765832) (lf 12953329821) (lf 12953329821)) (node (lf 6375989319) (lf 1071965574777389126) (lf 6375989319) (lf 6375989319)) (lf 3293463) (lf 8043600165833586163756)) (node (node (lf 8707709976289488486540) (lf 9150612004428334268512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 696349) (lf 3359091) (lf 109956934729780))) (node (node (node (lf 9740205138888510980100) (lf 8486529194683838267446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 21475369022) (lf 1130514567882424352) (lf 21475369022) (lf 21475369022)) (lf 1630363545429098570) (lf 8265060165114212745244)) (node (node (lf 14564139169) (lf 1035933474257272896) (lf 14564139169) (lf 14564139169)) (node (lf 119311039013063) (lf 1130534361910591562) (lf 119311039013063) (lf 119311039013063)) (lf 1153058410180837560) (lf 1026926274868150312)) (node (node (lf 55528894308389) (lf 8486511192379956658252) (lf 55528894308389) (lf 55528894308389)) (lf 119860928987282) (lf 3440941) (lf 8412616112101741101100)) (node (node (lf 1466419) (lf 1103489669972656136) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 3441023) (lf 136347495596084))) (node (node (node (lf 94568470126724) (lf 900822185827434554) (lf 94568470126724) (lf 94568470126724)) (node (lf 5033746499) (lf 1130507971215212582) (lf 5033746499) (lf 5033746499)) (lf 7449960551) (lf 8634085118581622439964)) (node (node (lf 102265051635858) (lf 8486529200181396406336) (lf 102265051635858) (lf 102265051635858)) (node (lf 99740291233317385788735498) (lf 7674701295563557027852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 210014640652350) (lf 1026932871938015272)) (node (node (lf 15503646887) (lf 1117012562409111636) (lf 15503646887) (lf 15503646887)) (lf 66526426882121) (lf 3375425) (lf 8265123224305089069100)) (node (node (lf 11437512784544503578662) (lf 138000521592844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772459235) (lf 1008892084880736284) (lf 7379535399074901999670)))) (node (node (node (node (lf 1335429) (lf 900819986804178998) (lf 1335429) (lf 1335429)) (node (lf 1414164371814563866) (lf 134701986791446) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 61029808136231) (lf 8264961085922410414108)) (node (node (lf 14161207443) (lf 8634058113476532584506) (lf 14161207443) (lf 14161207443)) (node (lf 918844288368394372) (lf 138001998282822) (lf 918844288368394372) (lf 918844288368394372)) (lf 2056419) (lf 136347495333928)) (node (node (lf 2214846491) (lf 1008916274136924232) (lf 2214846491) (lf 2214846491)) (node (lf 1062963875027697860) (lf 101166882258980) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3178765) (lf 1035951066443415592)) (node (node (lf 164929764409380) (lf 1117019159478976598) (lf 164929764409380) (lf 164929764409380)) (lf 1126021967331868874) (lf 3391845) (lf 1008908577555300404))) (node (node (node (lf 10000375941) (lf 1116992771199762486) (lf 10000375941) (lf 10000375941)) (node (lf 1564735) (lf 1130512368456482842) (lf 1564735) (lf 1564735)) (lf 843817) (lf 8265006121918684200988)) (node (node (lf 10134659209) (lf 8633977051981774651456) (lf 10134659209) (lf 10134659209)) (node (lf 5436416071) (lf 1130517868430622782) (lf 5436416071) (lf 5436416071)) (lf 16712130791) (lf 981886979388424232)) (node (node (lf 123158188531868) (lf 9150639012831959007304) (lf 123158188531868) (lf 123158188531868)) (node (lf 6510223437) (lf 1071971072335528016) (lf 6510223437) (lf 6510223437)) (lf 3326235) (lf 9150404810258172526636)) (node (node (lf 1450151) (lf 9150621013826612281444) (lf 1450151) (lf 1450151)) (lf 6510338139) (lf 3252619) (lf 1035937872303685684))) (node (node (node (lf 13422895236) (lf 9150639002936354357302) (lf 13422895236) (lf 13422895236)) (node (lf 106115691389089) (lf 1130496975964553252) (lf 106115691389089) (lf 106115691389089)) (lf 9224444023324234498250) (lf 1026906483659014172)) (node (node (lf 972878685320429716) (lf 1026926274868330560) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 119310502109321) (lf 1130534363252768862) (lf 119310502109321) (lf 119310502109321)) (lf 2105595) (lf 918844280247222312)) (node (node (lf 94569074278532) (lf 8634112166567665778764) (lf 94569074278532) (lf 94569074278532)) (lf 5704818709) (lf 3391797) (lf 9150503889449974857772)) (node (node (lf 12550856883) (lf 1130514566271811592) (lf 12550856883) (lf 12550856883)) (lf 141302345490641) (lf 1053942375476805643) (lf 136347495612468))) (node (node (node (lf 9961593097067841011718) (lf 9150485882748046737466) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 15235326147) (lf 134701986955306) (lf 15235326147) (lf 15235326147)) (lf 16040943847) (lf 9150620974244193681436)) (node (node (lf 1286173) (lf 9150639008433912496192) (lf 1286173) (lf 1286173)) (node (lf 129207314768067) (lf 1071953478270435348) (lf 129207314768067) (lf 129207314768067)) (lf 17249018049) (lf 119852807913512)) (node (node (lf 2751782921) (lf 1117015860944044116) (lf 2751782921) (lf 2751782921)) (lf 66526963769417) (lf 3522881) (lf 8412724198492798189612)) (node (node (lf 101717107859607) (lf 1130525561656688652) (lf 101717107859607) (lf 101717107859607)) (lf 15772442819) (lf 774704903452196892) (lf 8264979114614571089974)))) (node (node (node (node (lf 1597603) (lf 8486403093894271664182) (lf 1597603) (lf 1597603)) (node (lf 9224227824150620029098) (lf 1103489670912180246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131407143297191) (lf 7084387479601361141788)) (node (node (lf 1220629) (lf 8634085135074296856634) (lf 1220629) (lf 1220629)) (node (lf 98530627489893313900199942) (lf 138002669371472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859763) (lf 918834384642424872)) (node (node (lf 4228112411) (lf 1117002666804428872) (lf 4228112411) (lf 4228112411)) (node (lf 1062963875027648652) (lf 1071953479746830378) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3162383) (lf 1117018059967332392)) (node (node (lf 130304007577771) (lf 8634085152666482901082) (lf 130304007577771) (lf 130304007577771)) (lf 794715) (lf 3441003) (lf 105558888153140))) (node (node (node (lf 13221666949) (lf 1116992771199778870) (lf 13221666949) (lf 13221666949)) (node (lf 4228341815) (lf 1103472079396962336) (lf 4228341815) (lf 4228341815)) (lf 8121000009) (lf 7527172387765978988572)) (node (node (lf 12416376969) (lf 8043699256020504772672) (lf 12416376969) (lf 12416376969)) (node (lf 5973286981) (lf 1103490773510832196) (lf 5973286981) (lf 5973286981)) (lf 2039929) (lf 1053944574500093992)) (node (node (lf 12013838499) (lf 1035940071327039564) (lf 12013838499) (lf 12013838499)) (node (lf 15034097868) (lf 8191246185913173721150) (lf 15034097868) (lf 15034097868)) (lf 3211559) (lf 864785692092792876)) (node (node (lf 1564843) (lf 1130488177992351752) (lf 1564843) (lf 1564843)) (lf 15034212570) (lf 3449251) (lf 1008918473160097844))) (node (node (node (lf 614411) (lf 8043645209526441345082) (lf 614411) (lf 614411)) (node (lf 9445602264933595545776) (lf 1103490771363348516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906726117) (lf 1035913683047989276)) (node (node (lf 1269787) (lf 8265123235300205346880) (lf 1269787) (lf 1269787)) (node (lf 972888033719779464) (lf 1071957875511640072) (lf 972888033719779464) (lf 972888033719779464)) (lf 2105581) (lf 1008916274136809512)) (node (node (lf 1368103) (lf 123151745466452) (lf 1368103) (lf 1368103)) (lf 52232641372183) (lf 3359031) (lf 1026915279752036396)) (node (node (lf 12550824083) (lf 1130525561388253192) (lf 12550824083) (lf 12550824083)) (lf 1013431976446263456) (lf 85765396955164) (lf 1026943867054456884))) (node (node (node (lf 2214731785) (lf 102260353433658) (lf 2214731785) (lf 2214731785)) (node (lf 14161633475) (lf 1130512369530224682) (lf 14161633475) (lf 14161633475)) (lf 974947) (lf 1035922479140667432)) (node (node (lf 15944730714125) (lf 8265060189303468556360) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053962173263995074) (lf 882802294054748182) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3195139) (lf 128649974677544)) (node (node (lf 10994520700901422022666) (lf 1117019159478976596) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 15101272265) (lf 3211591) (lf 9150620983040286703660)) (node (node (lf 9076653869361651925142) (lf 1130493676355878932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1603336999258325028) (lf 918820090991247388) (lf 9150422830154240180278))))) (node (node (node (node (node (lf 155659) (lf 8265006136212335362102) (lf 155659) (lf 155659)) (node (lf 16711622839) (lf 1130534358286712852) (lf 16711622839) (lf 16711622839)) (lf 1099004218327990436) (lf 1116978477548339228)) (node (node (lf 1812111379) (lf 1053944574500307002) (lf 1812111379) (lf 1812111379)) (node (lf 55531042054213) (lf 16443179184) (lf 55531042054213) (lf 55531042054213)) (lf 2007267) (lf 112155286732840)) (node (node (lf 86322065875085) (lf 981894675970031688) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436448781) (lf 7305766419586253045782) (lf 5436448781) (lf 5436448781)) (lf 3482023) (lf 128649974693928)) (node (node (lf 102815948431523) (lf 1026943867054456918) (lf 102815948431523) (lf 102815948431523)) (lf 6376087635) (lf 3342667) (lf 100061195714612))) (node (node (node (lf 4630585349) (lf 8486421108292781178934) (lf 4630585349) (lf 4630585349)) (node (lf 12953559227) (lf 1130491477735243802) (lf 12953559227) (lf 12953559227)) (lf 1108012517094375590) (lf 8264979100320919928860)) (node (node (lf 1237015) (lf 9150639005135377612858) (lf 1237015) (lf 1237015)) (node (lf 126457260597442) (lf 138004682637422) (lf 126457260597442) (lf 126457260597442)) (lf 2023543) (lf 1035927976698888232)) (node (node (lf 53330676293661) (lf 8634085142770878251080) (lf 53330676293661) (lf 53330676293661)) (node (lf 5302214727) (lf 1071961176730878014) (lf 5302214727) (lf 5302214727)) (lf 3162391) (lf 1008900880973856812)) (node (node (lf 103915460010125) (lf 9150621008329054142554) (lf 103915460010125) (lf 103915460010125)) (lf 794701) (lf 3408241) (lf 1116998268757737524))) (node (node (node (lf 581639) (lf 8412724203990356328502) (lf 581639) (lf 581639)) (node (lf 12819325111) (lf 1130507970812559392) (lf 12819325111) (lf 12819325111)) (lf 8120770601) (lf 9150485866255372320796)) (node (node (lf 14564139157) (lf 981890277923520576) (lf 14564139157) (lf 14564139157)) (node (lf 114912455614661) (lf 1130534361642156102) (lf 114912455614661) (lf 114912455614661)) (lf 1153058410315284664) (lf 105558888153128)) (node (node (lf 29139809902627) (lf 8265123241897275113548) (lf 29139809902627) (lf 29139809902627)) (node (lf 6107619411) (lf 8781560015069509140550) (lf 6107619411) (lf 6107619411)) (lf 3244331) (lf 900814489111822380)) (node (node (lf 1071961176731369638) (lf 138000521560072) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 6510338129) (lf 3359103) (lf 125351037141044))) (node (node (node (lf 95118293049477) (lf 9150449853951027707962) (lf 95118293049477) (lf 95118293049477)) (node (lf 1597507) (lf 134701986922534) (lf 1597507) (lf 1597507)) (lf 15906480301) (lf 9150566931048665137180)) (node (node (lf 102814874558611) (lf 8412724209487914467392) (lf 102814874558611) (lf 102814874558611)) (node (lf 58829979607107) (lf 7969885227341442498568) (lf 58829979607107) (lf 58829979607107)) (lf 1153058959936815292) (lf 112155958018088)) (node (node (lf 10847144912192706764806) (lf 1026940568519524436) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 66526426882133) (lf 3473723) (lf 1008900880974135340)) (node (node (lf 169328347742228) (lf 1103472078054785036) (lf 169328347742228) (lf 169328347742228)) (lf 7181475939) (lf 85767544438812) (lf 1053968763756265524)))) (node (node (node (node (lf 548899) (lf 9150449851752004452406) (lf 548899) (lf 548899)) (node (lf 34638576050203) (lf 1130493676490096662) (lf 34638576050203) (lf 34638576050203)) (lf 7449927751) (lf 7527091322972686172188)) (node (node (lf 12013707411) (lf 1053944574500323386) (lf 12013707411) (lf 12013707411)) (node (lf 125907840344261) (lf 134703329181764) (lf 125907840344261) (lf 125907840344261)) (lf 2023651) (lf 125351036878888)) (node (node (lf 846764701413228684) (lf 1053952271081701448) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 130305886871693) (lf 7010483408616565243930) (lf 130305886871693) (lf 130305886871693)) (lf 3227913) (lf 1053962166686400552)) (node (node (lf 1053944578930204834) (lf 1035953265466703958) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 52232909840411) (lf 3342681) (lf 1053942375476805684))) (node (node (node (lf 10000343173) (lf 1026920777310175286) (lf 10000343173) (lf 10000343173)) (node (lf 12953559197) (lf 138000521707546) (lf 12953559197) (lf 12953559197)) (lf 6913040425) (lf 864776895999770652)) (node (node (lf 12282159251) (lf 8043681241621995257920) (lf 12282159251) (lf 12282159251)) (node (lf 4899528773) (lf 1130511271360757822) (lf 4899528773) (lf 4899528773)) (lf 974935) (lf 900822184887795752)) (node (node (lf 15100813469) (lf 9150611991234194735176) (lf 15100813469) (lf 15100813469)) (node (lf 7449731143) (lf 936859784979284042) (lf 7449731143) (lf 7449731143)) (lf 3326231) (lf 8264961094718503436332)) (node (node (lf 8707709974640019669132) (lf 8634112177562782056544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 630813) (lf 3391859) (lf 981894675969933364))) (node (node (node (lf 79791760605864921497911300) (lf 8634103147273783115830) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 175926223028256) (lf 1130522264463933472) (lf 175926223028256) (lf 175926223028256)) (lf 1630363545429098538) (lf 9150503880653881835548)) (node (node (lf 14564139145) (lf 1053947873035190336) (lf 14564139145) (lf 14564139145)) (node (lf 114912455614601) (lf 1130525566220091472) (lf 114912455614601) (lf 114912455614601)) (lf 2056427) (lf 1035933474257109032)) (node (node (lf 55528894341157) (lf 8634085144969901506636) (lf 55528894341157) (lf 55528894341157)) (lf 5704933445) (lf 3457325) (lf 9150485875051465343020)) (node (node (lf 3691421747) (lf 1130511267736879112) (lf 3691421747) (lf 3691421747)) (lf 6510288977) (lf 3473791) (lf 123151745466420))) (node (node (node (lf 112160656171140) (lf 8265042167208377647162) (lf 112160656171140) (lf 112160656171140)) (node (lf 13356277955) (lf 1130514568285077542) (lf 13356277955) (lf 13356277955)) (lf 909419) (lf 9150593952646429409308)) (node (node (lf 119859250954395) (lf 9150611986836148224064) (lf 119859250954395) (lf 119859250954395)) (node (lf 120410282221763) (lf 792716007721582612) (lf 120410282221763) (lf 120410282221763)) (lf 210014640521278) (lf 1035940071326973992)) (node (node (lf 126456052375714) (lf 1026943867054456916) (lf 126456052375714) (lf 126456052375714)) (lf 53332287332425) (lf 3408193) (lf 8486484153190006341676)) (node (node (lf 11437512784544503578646) (lf 1130507969470382092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789635) (lf 1026906483658653724) (lf 7527109351664846848054)))) (node (node (node (node (lf 1597573) (lf 8043681236124437119030) (lf 1597573) (lf 1597573)) (node (lf 1414162721943142426) (lf 138000521674774) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407143526599) (lf 8486322014807327686684)) (node (node (lf 12013756563) (lf 9150566947541339553850) (lf 12013756563) (lf 12013756563)) (node (lf 1026930679425286276) (lf 134703731834954) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056403) (lf 837769590141796392)) (node (node (lf 2214846487) (lf 1026930672914841672) (lf 2214846487) (lf 2214846487)) (node (lf 936861435992506508) (lf 1071953479344177188) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195149) (lf 1053965465221333032)) (node (node (lf 164929764409356) (lf 1117021358502264918) (lf 164929764409356) (lf 164929764409356)) (lf 1126021967331868826) (lf 3457381) (lf 1116994970222805044))) (node (node (node (lf 11074117765) (lf 1008906378532274230) (lf 11074117765) (lf 11074117765)) (node (lf 35738356244535) (lf 1130514567479771162) (lf 35738356244535) (lf 35738356244535)) (lf 991333) (lf 8486367050803601473564)) (node (node (lf 12416376981) (lf 9150485886046581620800) (lf 12416376981) (lf 12416376981)) (node (lf 44535120453641) (lf 1130522266477199422) (lf 44535120453641) (lf 44535120453641)) (lf 16712130743) (lf 1008908577555300392)) (node (node (lf 2886000675) (lf 981896874993287244) (lf 2886000675) (lf 2886000675)) (node (lf 101553310987325458780586000) (lf 1071975470382039128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178785) (lf 837764094328520748)) (node (node (lf 1564849) (lf 9150639028225121796196) (lf 1564849) (lf 1564849)) (lf 6510338135) (lf 3375481) (lf 1053952271081603124))) (node (node (node (lf 106507) (lf 7379562422871689527354) (lf 106507) (lf 106507)) (node (lf 141300197744825) (lf 134701986906148) (lf 141300197744825) (lf 141300197744825)) (lf 9224444023324234498218) (lf 1035913683047972892)) (node (node (lf 972878684649324680) (lf 1035933474257289280) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 119311039013001) (lf 792714907404632072) (lf 119311039013001) (lf 119311039013001)) (lf 2056429) (lf 109956800512040)) (node (node (lf 125355869642914) (lf 9150621000632472748108) (lf 125355869642914) (lf 125355869642914)) (lf 52232775721031) (lf 3424565) (lf 94563772039212)) (node (node (lf 12282388643) (lf 1130517864806744072) (lf 12282388643) (lf 12282388643)) (lf 123710025113761) (lf 109956934729735) (lf 1008926169741606964))) (node (node (node (lf 1140957193) (lf 918836584202731578) (lf 1140957193) (lf 1140957193)) (node (lf 13624729795) (lf 138000521838634) (lf 13624729795) (lf 13624729795)) (lf 16040935654) (lf 9150638988642703196188)) (node (node (lf 18143888236565) (lf 918844280784126024) (lf 18143888236565) (lf 18143888236565)) (node (lf 119860459299010) (lf 5903651740395191353366) (lf 119860459299010) (lf 119860459299010)) (lf 17248821441) (lf 123151745450024)) (node (node (lf 2751766537) (lf 1053967664244621396) (lf 2751766537) (lf 2751766537)) (lf 12691792317210438565960) (lf 3547567) (lf 8486511174787770613804)) (node (node (lf 135802102669479) (lf 1130534357749841932) (lf 135802102669479) (lf 135802102669479)) (lf 15772442787) (lf 8043555121041219354652) (lf 8412553067204515938358)))) (node (node (node (node (lf 106663500726404) (lf 8633977046484216512566) (lf 106663500726404) (lf 106663500726404)) (node (lf 9224227824150620029082) (lf 1130514567211335702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 135805189808295) (lf 7379535384781250838556)) (node (node (lf 46732801187861) (lf 9150593969139103825978) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217785703672605851654) (lf 134704671359064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1728691) (lf 100061195714600)) (node (node (lf 6375596059) (lf 8412697192288196706376) (lf 6375596059) (lf 6375596059)) (node (lf 5436465227) (lf 114361558761552) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 1053968763756265512)) (node (node (lf 103915460059301) (lf 9150593986731289870426) (lf 103915460059301) (lf 103915460059301)) (lf 745557) (lf 3457387) (lf 1008911876090232884))) (node (node (node (lf 13221798021) (lf 8265123229802647207990) (lf 13221798021) (lf 13221798021)) (node (lf 4228341791) (lf 1130493677161185312) (lf 4228341791) (lf 4228341791)) (lf 8120999977) (lf 900805693018800156)) (node (node (lf 14564139159) (lf 8265060184905422045248) (lf 14564139159) (lf 14564139159)) (node (lf 48933166948361) (lf 1130525565414785092) (lf 48933166948361) (lf 48933166948361)) (lf 8121147481) (lf 1116994970222805032)) (node (node (lf 12013854883) (lf 1053954470104957004) (lf 12013854883) (lf 12013854883)) (node (lf 15034097864) (lf 8191327250706466537534) (lf 15034097864) (lf 15034097864)) (lf 3227943) (lf 864785692227010604)) (node (node (lf 1958059) (lf 1130491476527284232) (lf 1958059) (lf 1958059)) (lf 1835231) (lf 3539321) (lf 1117004865827602484))) (node (node (node (lf 1155085) (lf 8265006138411358617658) (lf 1155085) (lf 1155085)) (node (lf 9445602264933595545760) (lf 1130514568150859812) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15906726093) (lf 1116978477548617756)) (node (node (lf 50031738724379) (lf 8412697187890150195264) (lf 50031738724379) (lf 50031738724379)) (node (lf 972891882211819656) (lf 7305793433487435923464) (lf 972891882211819656) (lf 972891882211819656)) (lf 2105533) (lf 1026930672914726952)) (node (node (lf 30239321546787) (lf 125351037157460) (lf 30239321546787) (lf 30239321546787)) (lf 103367511405016791359471638) (lf 3424567) (lf 1035922479140995116)) (node (node (lf 837769598262853778) (lf 1130534357481406472) (lf 837769598262853778) (lf 837769598262853778)) (lf 1153045214564909216) (lf 819740897712603164) (lf 1053965465221333044))) (node (node (node (lf 5435957257) (lf 981886979388637242) (lf 5435957257) (lf 5435957257)) (node (lf 15235375299) (lf 1130514568553513002) (lf 15235375299) (lf 15235375299)) (lf 974899) (lf 1116987273641295912)) (node (node (lf 1946378253) (lf 8412634141893413404744) (lf 1946378253) (lf 1946378253)) (node (lf 128657491845314) (lf 891809493309505558) (lf 128657491845314) (lf 128657491845314)) (lf 3252619) (lf 136347495596072)) (node (node (lf 10994736873683535806474) (lf 1117021358502264916) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 16711950553) (lf 3227975) (lf 9150638997438796218412)) (node (node (lf 9076626847213796245654) (lf 134701986775060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125909316706469) (lf 85767544537116) (lf 7379562420672666271798))))))
set_option maxRecDepth 524288 in
private def p19939 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168c0e884a9098215242dc85c50aaa158c0f08217028e05240bf457b93c215ea2b0c9dd101a2ffc11a84e90ac2277a368c4cf047a20ea35ec4d1099e210c419885510760ee41b38ad28af7057c4068bff046a136426a857b04ba030c130457b82be08d44068bff0af626f43548175036a28aa2bdc4d909aa0304062825e8167136426a80b70166097a2b0c4d909aa06e4130454785a60f8a12cc4cf09a6134412ac895073e221a0afc6a902be095450d8a3309a2134c26780a713c2280c079801301de135412c8ab7110e0d4c5578547113a04bc0698b5d07c5151e26784d306c6223a12cc4d109a6133c44a8259113a0ed41dd8ab884b3133c269837f06fa229c223887284ab134c0af84cf0ff61aa40db81c5038212542468a6902c2108c451415f899e057c3c784cf02be1aa4242849509ae074410985610b92154c0f08145029a1014427415f8d7a133c0e986d1028a057c5ef87a482bf1b440af8aa9175228c40db8b83175e0064009857b02a9057e36886a904b2095412981bd03820714534815f145e2e6c5c180190026020c0aa8191148a29a402285a90a8e2f1c5e08a77177a271c0bf807d1759151e534804509a2033c50b8bc7178229dc550817f0a8e16d429480ab06b20f0455142598da228cc54682590e0f134426980f301de136400c8013011a1c1c0aa47d387960d641d883df13151c1e0d181128da3074c35486d1042615842b485c90aee154c2e881e1029a2e1c242849509ae101426884cf13420ee44c846d18e0e2e1c36885ca8e0f134426787d907721f4a368c5c50ac628da35ec6bd03a62fe235ec4cf0f1e07445fc46a989a6133c38386bd0d521b4411c8125049e2fdc2b746a98e0e1aa45048a3304aa28c2504c70709a2133c38784d314591aa650480a7099e134c35e8499091a08d411e86a9180b080c0fe4a2d81de04c41ce8716944316f42dd4a1b94662e6c50d4a098e0e28b405d84d3145a1c1c2688a0901de133c26986bd019a04b40978a210da21c5c37e823906e2286c5f687228e0f133c26986bd09b213543838235047208f436886a91807080c12f4a2d94322e6c5184707899e134c35e84d10e1e1c1c25783b909de172c2e2856314592fde2e2856317ed30060e881e297ef133c2698a2d0d79203612584cf09a620345fb4bff899e134c406886497fb28ac5198499091a133c2698a09040207ac40687fa97f7094c518480d847a133c11c880c97f3084c5c4c24d171215825fbc23b0ff52fd60e881e097e72acc1958aba97e3133c269818f17df00645c14b5f811a03ca083c4d109a6023408380f0946f074c11e8212945b084c0e8869293cb28b42258a3693c72d7c4de49e1811a2e0a07ec13902a903de07e89e513c203dc4f149e5820203e44fc40fd93f6289c07e89e497db134c104820704912fae5268117143d2fa60e88bde975b01d45d6854493e30cbc195832513e22f4c4f98ac9059e2f9e016805494fb13442678a7f16e629f2287c5b50a1d2f9626884cf13aa2dcc4e94be3808601d45d980ac97c313441ae83c114e12f7e0f085c704252b0e2e4856093e313442678b7305f627c41858ac2979715540f04ac194de105456045178b86145a5cbc03700d914f602d8045026e2f2c0bf853d0b86151229fcb970a7d2f76098826497b701145e54bd989a6133c23788a297af136405c80b5816a04325eac4d9005a00bc0884bd386560cbc56044ff89fe2f462908074979f01d414f8521179b16d42bf4bcb826e05925d0c4d1099e2e825e4c4d107812f1e02d8bc5837a29da5e1cbaf14892f0608a8117145e2efe5cd8a16977b1344267832b065e2eee54c8b7315292ee65b98ac4976f012c00080a8976b2ecc03a45018a0201d25d9c529172f16d429045018a02148a084c109172d2ec62e085268a67168c29945018a0214ac0544baf82062eaa29dc5c10a7516260db857b89b2135c0de81ac89f717042bd43b38642011c08f80750a3a148427d84ff0b1215fc19b83b305392eb62e1851e9757134c26880ee9753136426a84d304922e9e0db8264974b02a402585270b82142a5d1c08115a12e8618582fa8b37172c292c5c50b35140e2a180750a0614925cdc4d309a22e6a0abc157002a056a5cfc13702c52e761e08ad49737024c0794b9981ea03dc07c8a0713ee2e5e01a806c972b1344267832d06522e4e5638b73159916a60db8aa68a0f141c2d44b91802e00740aa4b8f80662d725c1c4d309a203ca2e3cb830ac1142628485c6971b12a42774b8b8b8a1552282c5bb0a0a15c412645098a1216dc2604b898a1215b25c3c4b109dd15762b685c90ab9155e2ab824f0a0a15c25c2c5c7170717242a94b818eea0e943ae45b18b6212025bfc13107c5162e2e4858a96fb16f42ab4b7b892a121c5a94b79896208ec0f64b77827a04ec5b84b75843e06f45b84b7384ee0bfa266c4f30999088e269822904452dc6269822296df128420c82a896db08b42734b6b8b022da62d1852a96cf133c17f4b65896a132a5b1c01b01492d862e0858887ab0f542734b5f93aa0e3c4ee4b5984e22d625aec2d300a92d6e1eb83bc96b30c2417b4b5788ce125c2448b558462139a5a9c22f09cd16562e2859496a313b42db8b4f8b92171a5a6c1c308412d2e25584c09693074c11b82109033206440a8375106d20661b5836d1031) (ReplayFast.packedGroup 6 0x2fcc00785888097002c268804b07822ae2025c00b0336016402084d1099e047c0dc83b300ea147c2e185310b0a003c5588b73156606cc53d844b05da0bac00683af01c1003e1d98a6d09a2125424684cf05362192005c4d100160f0426884cf03720cc456a832f065616ec447400b979206e40058a7109d229ca005c11d00b201040dc80750336134426784d300160a6c5b9800f10e6083c0b18894801f047402c804100ea147c2e185850a8a14c40cd804b0c3e083c09b800f05d2038c0be830100c203d40c8807313ed002e0cd84d1092a1234267842b111e217428f85c30a8a14c408e819b00b2012c107813701c603940be800b010e064450380ff021227da45ac4d1099e0c8c18f854280030004072488f958a13a4563487389d206cc54148658856217620a846f1349213e0d98a7a903f07141d9480d80ea2ecc05547a589a22d9a3c7c47117b115fe2688a4516b62a721c6c4d107162d6c0d98a40871706cc54042e783662a12158c4d1099e0bfc13883bd05f6083c0dc8a9d17422d6c19c84d901ba043c2698a9113da291415882e684cf0104206817502c9066e5e48266809714742e0850b150a06ec539804b0335000e0f5800284cf099c1c5838d0afe2ae40db8aa28aff1e3c02c811d0afd1e3e03b807f0f4915fe55184cf09a22dcc4068ad5158a0cbc02080750a3a170428585210b6a15fc0da8ad5158a0cbc0208a71082a1e3c14f480d899e13445b98ac505620adc55f8b59159d13fe5388ad5092a123426784d3158a10ac20a88a2871b0e2c1c68aca876716a455d426784ce06e45514267876606e41c7811f00b21344267880d16e60bec5d0830905fe099c41d84cf08ee103454a8041065a13fc40f483b80ee27b240fc0410afe0a7c1588a90901b06e454c43b383720e3c26884cf15322dcc17d82ff0602099c54e83b3152920160db8a988003000402643b380b201fc15b83b28fa72b541ae8a248f4b27d45d08ace8f1f0014026416389d2058a005ca5315762e64107819101ca002c0be46bd94f61aa654184e915091a5e511838f143d18e656a838f0c3f13442678b928c3313442678ab115722dcc1c78ab28c0b01242d7c9e514750bb622582ec85cf03e430f4181889616ba007c20f001a003c07282e7030116ee5b98aca8b5f0e3444a459197a62b1c1938acc8b132dcc558454397722b2a281c44b1129059628181648a7f17142d784808a5b08e434b4513847616220b8c4d109a6201411e885c809701040b880250095066e542819b14c5058e2258aca8007010428985910a86058c00580031749144e02085130a5a2eda198c3311729059e29f81668b13134426982390fe5160e54681eb142d158e4068864833704ec0cd4555827606b2293c56b0b05146601b81a10a1f04ec0aa433780ea0cdc5b0851c888f29dc1078a8c8337133c269819b031d095601d80fc81a3010403b8063009a143c28c40498d5203bc30280b30d7a149c5f785890ac6012406882030c72056424284d7092a100c2548b9b099e134c223825509820d84069808d003e0a2c43988b50a8e1eda12ac5b90b7617142de85550ae2186412684d1099e134c11c82548c33133c269886517ea1e922c4cb9b09b2126424684d7175e162430c45278d7a02cc2938baf0ba5149e30280b31736283c35e80ef03d21aa402084d90932123426b8563147e01f408b878f040206ec0d7810713fa008c04280a90a4e1704285844700991e3e26c84d7037a06dc0d547338b8a2f2a368cb83011a044a35ec0b31736181435e80ef093212343688201036a2962368c1b714b11af6059863917de055231cc4d109a6004c0794619840206ec0da81ac8c0b05dc35445d5847209322e9c4d909ae15ee0d881b3035d158e05980ef0092133c2b180d1040e1faa2b1c0ef0166012406882070406133c26988f50a8e229a068cb9b13c203422b0c5cb0a6f17142b140b3816628ba12cc4d5099e1f4a059c53717f614dc0778499091a301429b8259016627e229bc1b70a6d152613782a48a6f09644fc80ef093212340da81fb016e2ff212cc0ef1462080c29b80bb04b22ff40da8a2e8a6f28bc26c809d021a28c407782030a9203dc29b8a2904b206d40778a3104061aa45158bfd02e202f44de4549899e134c30286390c52151e0e8823917f114de0d18b9684b306dc517417f825a04320afc13307c5051e5108570825708e45f440ef84b2057c11e84d902fe04942bd80ef021a27e426785470c3103be0a38b830106134426980ef01ea1aa40af825902fe1524267823d0ba6203408c80a90a4e170429b812b07860eea0a3c6a902be09642bd817f0a9208f45cd84d9101a2ffc26a8235024a097c2ea8a05028e158410480cf0d79175626884cf10860ee43684549847a04942a484d509b220345ff8235024a1c1c1304549899e2e6c26a84d9101a2ffc11a8261141e1e3c0a481c90e6505fe0bf8259047a057a0bfc17f099e15ec0af880d17fe1344269812d0c3203bc4fc85478f1e027c419417f8af6057c4068bff046a136426a825f144e27ec5cd8a0b028e05fc4df423f802600b4078c11301e105fe4fd84d5099e08240678855149e20cc1a9837106e629244248547103d051e04284d902be20345ff84d5046a097c12c84cf047e17542e9857b0d520124054820901a614ac3c7885506c2)) (q (ReplayFast.packedGroup 6 0x225407f844b03d629ca05ac08709a20f041c7869703d629c2043c20f09a2133c26987f30ff60e3c2258b9c80e7002c0dc80b300e62acc1d9844b010e0e3c5e48ab880e712340dc84950856002c0598499001e0804269820f00e629bc50f8acd158207ac3fc4073801606e403980b28093182411d861c801f002c0dc80b3009202e400581b90166003c5e4829b0092134426780b51566291c30c83b30896037c1678bd717ce199407c89ee81bf2ae452384d109aa133c1f08ab5079a267205acbc9053602cc05a80df09d2111a06fc20f09a2133c2698180816b083c5e4829b09a2134c529863900ee0b3c5eb8be70c4a03e44fb407795aa135403b400f809202e424684950856012426c84cf09a604245598a6d15620ecc00784150896228c06f80b50ce50426268807300232b34274801080e713441e0820f00e6112c27484fe80e7123424a842b158e2b541c7807280ef0f8403b8ad0816716bc059407789a2134c10784e911220f34529407389a2134c10784e91126104c53940498002134426784d3139627544ef820f089622545e489e280472b240408a4c801706e426883c10d79000600084d1099e134c0728072800300040248023001606f40e280e280e701dc011c1b7001701cc54680730046002a072c0f300360bfa011c0010f4a006c5c18a2e80230f04565400b8022002c0dd80730002038c024400b80021344005807300460bac008807300ee059c02e84d109a603cc04181631736010403a85210b6a14a40208a1701ca29a2011c01100e6000402480230376038a07fc1091449038e54c8a7708962a9a011c17d09a20f04008807300ee2e6c0b184d109a603cc041829b0b22010407f80750a4216d42948023002201cc03b8b9b09a2134c079808302c60a6c2c880e281ff123414d8495085601745668a1f15962b041ae85da81c72a642c18a1701c601745f14011838605f426883c100e629a4039801100ee058c26884d301e606fc00d807315322a5402e82a914ee03fc09b82668023070c0b0817d00e6058c0df8011153105f600084d100170f04005416380fa2f0c41d401184da0c9c02e84d109a603cc0418b9b008201d428f85210b8616d427e852914ee0044011ca1117c202aa008c4d109a603cc0468083008204dc0088023140105860398077800228ba039c0010092134426784d3037201cc51983b301e6006c03b844b05fe2aca03bc84f00e706d400084d1099e134c0b1807316e60bfc51a801b01e501ce0b181b909a205f41e081b309a2134c0798083173600040248041001601cc03b8a7d14de287c09b81eb015214ac2d1854108da05a203bc4d109a603cc0418b9b00020124020805d0656112c5328a1303d602a429585a30a4601d403e807714822ebc4f440738002002c26884d301e6020c5cd8041150a2b540b0805b066214ac2d1852300e601d20b1c4d1078206e400084d1099e058c17f801b170628ec2748a3882c706e414d8001009216440be81b30d52016c0b184d109a603cc0418b9b0002002c51287d314e607ac5f1807380fa01dc039417d836600043024161808228940728a728213112c50940e583d602a2039ca53175e27da030c4fb0a15002e090812314462e6c51c400189a2133c0cd800100fe002c030883b153a2e8440281c50b5207042818a6880c306dc005c00100fe01f40308073036a04240cd800100ee01fc03080e509a2133c00589ef076629b45d0817d1565021e53683b309a2125424684cf08562ac420a89a4801704240bc819b000201fc03080e500fa134426784d3041e22540b0829b16e6002c274844b010e2d6c526400b89a2134c0cd8109041e01840058a72856315dc2ba825082c3134c268819b0212083c0308495091a10ac44986b500c213440cd84cf09a622542398a73000201f45298499091a058455687f301760802084c00100fe018403e810900e715fc0394109909e000403e807f071a018443982e681cb134424a848d099e134c54e8ab515a20e2c1078895089611cc564889316e606d421540618336134426981b901ca2a3410781c314d2002e0ba86b48003002c084816700c2000207fca9906522a8a000c1090016059c0058a8d01fe042400082eb06520bb20b8c51302e10006084800100160c9c1968a9905622a8a07fc109001603fc0b3444789a2133c2a14167977a2a9a084c0010016066c26884cf153a04240b38aa7038229a422382eb0a0706f40be8a76888f07045348aa709b2134424a848d09ae133c269829b082a10ac4d28893178a05e4225817b15321dbc5d081ac80c308d4235881e8003018400042eb89a2133c5dd40018002002c0b38109038216a454a82eb14d10bb65e48aa285d72f1426784d116e62a640cd817d889605d43874109801604240b3c1c5001601642678a8d023a06fc0e18a7714d204dc13384768003002c0cd84d1092a1234267829b0002059c0e085a908562174534416780160004084c4d1078201ce5468aa709d22a8a000c1c509a201cc15b80ff00b2010400580750a3e170c298851d0b82142c0bc819b088e000207fc00b01cb06fc53b40e395460d7450b400b836a002a039c3c100e5021e26884cf09a62b145418ad516e6083c2818aca80e7047408f8ab880c30c845e488b4801706dc005404b82ce01d2005c19b09a2133c005804b0372) (q (ReplayFast.packedGroup 6 0x15c06840e189a62dd2008c1170021013e01d815480830104027404d80820132028c04100a1016602c80e0853f011c14f406380ae018a14ec047053905a602382a0808b01140b440ad808602b2055c04301550ba602e82e880cb015c03244058b7a16c2201c5bd0abd0f362e2854a877715dc2ba43b38aee15a21cdc5770ab50e662bb8550872f16ac2cf43958b56165a175c5c905d50e362e48598871715ac2c743318b4614e2195c5c30af10bb62d9848085d716b424042e789461332172c4a316c90b5e252840485a3133c22b421f89a6087a15ac4a309890a06268839684d7133c22d426389a20e6212ec4d10735096e268839484b31294201423f894a102a112c4a5080d08862528408843b133c22c419b899e11520c9c4a3098d05f625184ca82e3128c264416789a608920b2c4d304410586269821c80470b8c011400180022f920adc2770549042600089de820f00044ed40ff8002275a07bc00113a903be00089d281c700044e740df8002270a065c001138102e600089ba816b00044de40b38002272a054c46309cd021e1fa801e80ef13e427340758ab2012e2d5854e8067098c26f825a804706dc005400f8ad6161a005c0751556002c03a8aa88017002c5cd807501ba126424681fd01de003c0dd81c30045003e00580dd093212345cd807503fa03bc26a800f09b2097401980f909a22eac5d7848509ae02cc05c831906362d6c06582d3099204bc50c8aa315420d6440c883c806701d4554800b001e01d4078807701ba12642468b9b03fa03bc26a84d904ba00cc5c1804b173612542468019011a05bc06a81c302ce015203bc00b009601d45cd84d109ae134c079808d01aa015416b82d5062901d6007817d001e2a340078a99001e01d407c80cf0016003c07c80a90242010c02584d109a603cc04180550556021c05a80df015614ac2d185230b0201dc5ae82cf1492292c135829c81bf293c1ac8bc914a1021e0e18087059e164205ac0a9001e06ec55081c301c6096417640a9801e2efc00540758016003c5cd8499091a080426a84d904c203e4067848500e901de02e810880230214054400f836a06cc005800f173612642468201000202d426884d301e6020c009801917562ebc06e80ef1736121424a848d09ae037c0788055025a02cc0dc807716b62d7416784030636108c35481590022174c52f8acd13e62b040c9873080ef01dc26b8319002229fc5668a1f159227cc02d812101520c9403d8bb4817302e40b840b381662862078c0011391037e064800113aa270c22581b913bd003e005800f156606cc06e8b9b0932123410080ef14f6112c0dc83b28067037c0b8402394f2112c556400f8366002c5cd8499091a0804019804b00aa06e406e80ef09b2125426a84970046097c0788143001e2d7416782d701aa0a04046801e809700bc025400f9736136426b81cb035e041c00740f189a2134c5af81648097136426884d3047d008e01984950932012c0788143018a2e6c03b80dd01de125c011802d00aa2d741678281003e020c07b8a6f143e07ac0ad40f780ee03fc07b815b824202a429585a30a8211bc5398a8514c605cc5cf40f180660314242849509ae00c45ae840301e100460b880ff05ca03dc00840f189b21344269815902b600640d180f0809700cc06280dd01de1c1c025802280eb1314105404b818a2e6c007402389b20582007c07700be012c5378beb14fe008c5668a5f026e016c4f88411001d012e03b805d01fe021c090804b0896281c15a808500e9012e0908a6514822a145408a5503d6020420881730095059626c81cb034605860898baa80eb01dc02e80ff010e01d429085b50a5202a407bc1eb14ca112c53940df85ca2864059801081730b9400840b383d629aa008c011100101de0218045142100ce06e80ef000227540dc89df089606cc4e1400b8066002c0dd81c3016500ce03b8aa900ee066c01940b581be272a03bc0770066002c24c848d01ee058406480b903fa070c05a8aac82c300cc07b816102c9059e168842081ef058407c40b5816a2aaa03bc00b006600040dd89c3019229e2019c161151a058454c8161001603e403b80f7041e00cc0b3800b02c20b9c17580f6865304e40ac42eb841e125424684210f1e2a9a07bc1bb14ed021e18f832b15a101de005816101f206ec1738a77041e00cc0dd84d500ee134402a808709a20df41dd407794ee01dc551403389a2135c26784d3005e00b45ea803301ee0c6c312862905ca1882173c1c300150ad65d18a5284cf0ad45e74161836a002e0b0800b145d066e00080c9139505860b0800b15190606018805482c3002c0b0817d1511004611c8010816b133c269820f016905f600080c9138d058600581611531059e167805482cb136426a80c904b9058626883c109aa1364005826101f212642468aa3071e05840b88163817a08020b0c4d90932123426a81fb04ba05c2084ca9d063e01d40408a4481f300044e340df81922aa205ac44b0ac501de1c784e900ed021e1f183ba80e70df41f1401189a2133c26987fb0fe60b943f7400f82e60592005c1b30002134400781b90166002c039801113962acc1d9844b155203241e0800113960a6c26884cf0c32037c1678055005e00b45ea80f70cc900462688011041e1264246820109a2133c2698087016a) (ReplayFast.packedGroup 6 0x51c1e883c5049e1c1c5c3414784762d2c0a385b707922d3c5c3447388e617042cd8590945b128c26981d5096e1282515c82b073a20b2514c759073a1d6a513c3470ead194e513839d0746194a513c96507521942262c4a912ca25a450d85c1078a1312512c14f144708ec2234a1f868e258a50dc5c10b362862330c3ad0cc126761cf83a5133919861cf83a50cc11a5e2698696943311cc25684ea928f0e7c1d583a5128d285e241848708410e361c681e09427052437c4a1182f215aa507c1d50ad6090425b8205037607ea30ac3a50c29140e11f82d70526140a4afc95f12dd282e38789de941308ac075898b0502127c0de821e940f1274070439586ce0dcc48a434f87ce073c2588a030ab2154c1ca82eb069e0ff23c7c78f169528160a78a03839e07824c5c22b131519ce13e86729263137c498498786ce0dc44c3464d844e0754120821e8c9319345018649074e194a501c3a9075e24e2326c3ab074a0eb43264a018cb60ebc4a049fd91720ebc31749fb839e27da4fcc3670f9d27de0a281e093eb09dc17c49f3847620aa3c7c1cf0f1d27c621b8439126927be116854e828f08ec0a344c781ba131a4f6c4430ded27a646888c713c227961ce88c893c7049412749e1894613cc273495f86d6257a4efc4b1047613b24eec09d01ba04420a0c14102760b5a493c37106e6249a4edcb8509d9275e14785c287b70ce41ed497b87d625ea3b7c4ad0edd25ee25a842091e311c4478495b88e225ea1dac3b5076e256a4eac36b06ea24124e9c3b90e61273e00b81588117022c06c454f8946153a2e3c4c70b8e2fd24e5c2391141272619c837b07b5271e01f831c8b0316045a54397872e173c2764147828e2d2a4e1c29302a608824e0c4710b2126fe149831c86df0dbc1b883631239223e2b084ec90330e5c2e0455186e20d8c3ea453188c22062162c2bb0589018e0978550805300a40314057845614c2010c02100ad04fe09f888e857b00a415e49bd84762e1a290c45d0a4126964d2807093770bec17c801d04fa144c0c749a5802e0be24c8c0eb04c5262e07589318502127c5b848b582620f82451c1d503f5225625784ea912700640098158911f07c40b74873827205ba262c4c5098104de1f6845d05ad03f601880fc8117022c06d4045826e0112325c39f075a0eac325481f8872207a432c47108de24c242ec4b907d61082370c43108861b82427c81f125e20ee22186de903f1114220871c877b0e4c1de419b88be0fd4178819a903306240d5406f820601ba284c50909d520360aa82208007048400142c185822af215ec10100f2019215cc2b9057a2b7a162c2c1058a2d02402c02301ed200607581d5043d16062dc8b8b0b55001e2c08bcd16d22f4400380aa88530fac16b44258852123c21247fb895213aa3f9c2f303351fbe233806b06391f4e11c8b8c8f1f1ccc2dc46bd84561af22d8c4b7040a16c2223c1cf088d09465c5856f04a116b62d681e0899b134c266476f88e213aa398c23b170e1c3e1268707877617422b4c2310ad11af6075810c8d6b2b5c0ba8af08d530fac21341438936127c0a146978456139a339c27f094118e606e82e304c50e361c685528ad7089c2b546298266034a310c4d3044e139a30fc4f716d90b7615482dc8c3b07142d4461989ca043c302c10d0bb700d403845d387da0e2c2e4c1bf03351716179831a8b870fac12c454185ae096401f85408b8311b41f4844c8b7b08c4233806b035916ee1458291003d16d611d824e8b6712d42d8c4f5032505c61bf81708737078c1cd85bf098116be252846509cd16b61ca85588b57073c0f14567872e159a030c32700c1168e283847a8b4304b412f459f825e043a2cec4050b99166601c80708b2f01c4118806e8b2312b427643fd87ce0ff22c7c45f05a1162604b80f28b0f010c4064585807e007a207c4b909410a7e197840f053d160e04980b08aff113c2bcc23502f205822bbc47d09d515d65be85708ad709040ea81608ad301ac089456387be0f841be833a8abf157c34a843b0fc9157e22184370d1d156e1bf82e68aa30dfc1ef454f89ea139a2a5c46f09d90e662d08399032d151610481708a8716841cc81948a8309c414a4539824a0f7a10ac239042914c603580eb022114ae23584ea83df073c11d81ee84e7126c16b8259007e09cc14a45298312088a291c46f08a114861f6819a8a3f04c412f451d846a087a28ac2f304b5144e07582808a070fc400f44ff8952130227ec4a5015113a61f883ef003d133611484e6828f051c12744cb832e012c2b344c983120b42263c1d1042d1316510859c8933004c0aa42c984de0b24152448580760562030c26d05760a7c0308040802300a4021807900c600445d8851480c704040314481894a056222bc3f30335106e016806e882f119c18d440b86fa0f721c5c45d08ad0de608b808506b602ac1bc838b0a5d021e1fb808684f7105c20d84a084f309ec13c84a0834b09d414a40a5834a102a027c03b014a013a22dc45f04d511662ae824c87af0fb412c413587ae04d2045c08b0161115e1f6826a88ab0744108444783c210565c581a98ade09320d3c1a9034e139a209cb7702a91046175855288170c4c038440988be139a203c28f08c62dec12c40a580320292150c31100e109d613a82730941034601e8b6280af)))) (q (q (ReplayFast.packedGroup 6 0x29c607580e0943311bc50c4a2181ba043250dc1cf0b3a0f3a50cc9e90b3613c22bbc577089d0c5e02f828305c60c5a504c39d074a1d62503c9bd170a280a3c4c4af09621e221cbc46f072e27a61f3844e937703ac4dd826293ab127c0704679874a19e249cc3a50f8d028e0518069022124a60758a7692130c3c0874907874a0e744b34333887210ec36b431786660c5a399c57503c519b61d287ca8b4f09e4154410384ae040a2d2cb510981168e221869a8aff110c36441038206148e29183a5073a1f0a291c7c5073e1f5a17eca81028300e40884103820608ac0a080eb0a46038424985a68283050417e8946898b231c23784c4828305044a345798b7609622a0c46f13bd05064ae84630282150414789d48a830e741d28907086625a217ec103096a0fac115846312ba0b5c12c828d14e224a409c82b1838a108a0c9c22b01d605fa0a0c10302820ac427a89ed0afe283c4a38a0907620bf425a820903250bf64a382fd075625c441684ad07d2286450d81cf0b960b8c29f834104b90bf63a9894d104a1bac50c81cf02921cca158c57902820bf41158103128e28241d885a3075622fc2a084dd0c320494158894d096a1692158ca19056217422d1c3b10456251c49c85a312e212d42d3c54109ba18642d2c193019a0ad22a0ca07151215022d1c46f1432286c2e783030b4515fe33689728af30504291c463045627a41498a7885fb08ac0a0897311d6267450483b102fe1cc4424417f83aa03820a0c10301d6050427a89ed128d05060758947020608ac23180eb12ba05fc1cf88dd14f6096416b828d028a050417e8a6b02c220fc11a844685fb03ac4ae8a7b01d6118c0738a2d04b20a341a6417f845603ac4b988c905fa11bc29185a5169e277c51581d502fe15e2291c4630a4515e62d385a50a4a2d3c27584f108fa15fa0bfc1d512e608ac231846f01d625941c4817f0a4711ec1998315051e242422286f682ff169c2d28525169e148c2bc8a4c82072884081817f151b0e941d387ba9443040c0bf87bd8f8a0eac3de417f820605fc3fdca9915210f3e23784b109d505fe54683cf14120ec408187fb045603ac32683a5074e24fc4118a59039e172c5c581e3013a05fa3fdca95151a03ac1e7864d02060eac4a78825039e12ac50483b108de1fec2e585cd171628840f1835109812a5654680eb079e1934081822b140e25cc41681cf14120ec423787fb0b962e2c0f181e1013a05142208a81044a0a4453e43cf879e2a540818a99874a0e9c4a04a95879e040c548c975075625421e7ca8d020628241d88a91074a0e9c49f84a908de1fec2e685cf1442141c26083cf08f52a4611580eb152a0eac4a788bf08de1fec39885d11522209254ac22b12e6232423787fb0e6217444168a918776075428e824c8a831504139825c951b040c4a34a8981c227a40ed81dd0b752a160a487109507137411f4a5387d608924a3c94714a52a06038811094ff005400e829494a7294c1d3839d126d103e25283eb081d29f647b83a7121129ee1f883ef14e129e61158a0708c6096416b828d16ee29c24eac259047e0fc40aa49bf88c601a44df499f896213b24aec463002e01a41498a689253143c0aa81db02c10ef60e784ab03d90bf61de82fc872b0e944ae436f874a0e7c46e41038206095e1df8a088207040c147838313da24a41ca824104ae0dba1cac293051a118c115814110190dbe0968293051e0a34231822b028229ac5388b710032160c281818101b10da61ca836f13aa0da24aec39f133d05060a08a70901b29ac0b0439592ba0e544064a6d873a25b24aec95d12ea0db44844a63854a1092494c4f913d9203649483651319040e4f68a7909f2118c4068a6913ae040c25d846314d229b40348a6314e10da64b18369122129b6115849f14da0d3253cc46314f2203600e801707de203253cc46305fe0cfc18a446d87d211b42274a7784560382342c44108861a123d8c4410f61040e101810294e729ac10f4a71845629ac537c01f14db039c0704a6b83b6077400f4a6985fe0c6a532c27105f1298e25284d303b60fc42504a5988de1fea528c8a3046a291638784ec93e705240f04895877222524f4ca0704b1040e326856b0482040c0d98032876b0a9421342fd941229144f482fd073a11bc1da84c5118e13d44f683a7126d131641589f314150ed65b982e3096e29444b483b514350bf652289e905c60e744b684c507d6110448389d705fa007400b827102aa08924ebc46313ad27b625284630d2d27a611584d308de294c23189ed0a9e12f44f48a59105a297e4ef823b0e1d29665b984b714b225c4528c3eb14a129661718473046a228a529c965074224e24f6c9ed12e91cce39985ca94a325ec0e18426914712dc0ea822b1145293e23784af09d92936237844d149711f42764a49832a012c2b9824c85cb0e041724a478292280a336c3ab129d0bf617e89bb1315196632c866c948b29145238659874a0ea432c4a47948a19b64b983ad0cd929165048a40914705840dd88a2948328ec51fc3a5073a25aa51dc99d12e528e613882fc934310dc220892c8ee3238c3b889a1108628d60a784469147081c4514a33829e053433d4a318ee628144224a2f829e053433f45c1839e0e6a2d5c49d02c1164604e85aa87a3052438943c583aa091c0b041478476) (ReplayFast.packedGroup 6 0x8020f7c4b103dd265e11c824e932b09342ba8bf4930b0bbc18a4981855e2b9a4b2c34b01d20be412e492989220ed2469c4b911c6128240bc81711a51ab611c87ec8a5b1ab4296869890d70dd4435492182922fd23a5c8d1047222223a3c74b06e21d1a484c3ed04d6143c16b48e383ae238a150c03905410bde17b82d091c7076400f46ad847608f435645a589521692284c4a90a11234e433823d101d22be09783dc9027277c40984ec908708e4108483f90b208f440148178476204e11c87fc8fb308e4108856109e11f5e20185cc811f023c04884a08f9f12a44574765840e07ea17bc4610eca054c0a882f707da118413581b90f9e0bd400f80e906960efc14047cf8b7a251a3b8c23913810bde1f6846104d608c425284cf09ce1d940a881530b5a0964138877105ed1f2e1a582808ee3007c074834b05020f643b3c0a102191d9611881b903551d8611b84468eaf20a41d588348e831a1c1d586888e5b1b0c1d586c48d3b1a7c2cfc3ab0d39151611883ed08c2062416885450b3e0fb4230818905a216b60dc85bc8b3f06241f6846104d60bdc13882588a8b03ac0e281648a871184267861e898b090c0b0440b825e0ce4205436d91560db446244b381d60972208c4ad13290e5e3be814f0fd10d3e1f3844c868f040c199c4f7026208ac1208c02814710dc05143178972108a12bc23b049907960a5819481470c5c199848b0456134c051846909ce2254081849f045603ac289825d07b20be4087801700e1028e0ea848b039a127c081822b09a60d1c09884f709ce0d3c05182570b5a22bc1cf8773130a053c0f24257845603ac484825c8147258c4bf80a312da095c1dc8542869f13dc098843900e61ee21a3c1d5039a0e5c1a380a3069e0f9c4cb89a910aa274c47a40a3893e028a1a3c76312fe20d4468834707ce1d9a1cbc7a70f9a1fac3ea879107ce11bc1a184af10250d3e1cf8985068620fa1a3c9630ec625fc41a896d068e1042199c7d70206124c2a2833303aa0e5c1a78741073e238c421823b0ee10d3e24f834f014703ac0514397919e1d843e58a2510650d3e1cf87d88667040c2498545020607540e684b30b3e0e7c1f384c513020ccc3b2872d072e0d0c4904333829e0ccc0a7834f102d13164c084390f5d12ce1f3810303aa124c0e68741098a234c25987cf0e7a1d5c395892194ee11bc2e689de89670f9c26288d309e60ad41bd84390965234e3e0879b0f0e1e242378347102716744ef44b387ce241425988128e83040c2cfc22b09a6278424f80eb04ba0c3c2cf4397873e1d02199c28707f90c5e18b87d7112a0ccc1cb83ab12b10e5e11580eb16e205e410f823513760ec450c4333912a25fc4b184af045603ac10f8b71046a05e41cb431786660c5a2d6c39f1351150e25783e70f9a11bc27585cb0b9a149453b89e9142220d218bc31712fe0e7c49489a8862f16b4494839f04561dcc4c284af08de1f6c0a7831709da08d40b081790a8627a2457c4af096220f22d6c9630ec612bc494896d077216b40a586fe8667040c19988d312c90cce457810312520e7c4c08332915f040c49488af130210e449048af9252040c4c0846f087222bc48984af14be294440b498d8e0e13b24c0c4f3078227224bbc4b51291259627983c100c52526279837b05691516279837f0a89234e11580eb0486087a44ac895073e228e1d08940912b25b41d5894888230f9c208483f908a29ec5184837825e0f8a3ebc22b0206134c23489e080e70ce403947cf868a289a12bc345143d040e12b810314f225bc1d5839f1296266407587cf093e028e051825c8f9f095c53c810312de0e7c49489988edb0e944bb45ad88de0c5c275459b874a1bd212bc43704ad0ff62d683fc8823053c0e784108b2710fc36343cf88761c4212bc2570206173c12b83cf0b2626cc3bc87e10b36053c0ea884b039e12c40f2898c8b37095c1e78929072910160e784b10809164e1d283cf84ae25d43b683cf106a164c32643cf92fe29b41f3822b01d6090c10f8165093e05e428983b108de0f3c2cd844e8edb095c4ba8a6d04ae1f34468897f07ce1d8c11580eb0ece05fc41a4767829e28140e784b1140e154c17583b10682144a2e7c9ad074a25e22cac39f107d164e0758a6c86ab05e40ca425786aa29e4081896f04ae0d5453c8103071b0e7c4cc4389847611bc505435594f20d5412b8a3a86ab29e41aa843b0e010d5653c82570712283c1f38355095e0d1c1dc838d08de13ac2e68a7708761a8a1c6ca7907190d563eb876d130220fc0a784af039e25940f2c3e706860bac2c9855307fa0d540f2438d88761a321c4c257128e29e412b8595114608d43e785cf0ece0e2421d867a8713053c237831709e213b41c4847f071a29323b3c70f0ecd1f3e21d86ca8ecf293c3e745cf8fae1db4548814f08de0c5a2cac3e711a61654393876d0ece1cbc237834713be29dc2e64595943611bc51a814f062e277c44a8836862f0f9c2e585cf0b2a0f34292850707fa0664226831708f528d63c589d30f9d286e3eb883f151228d2469c8dd11a61e7c40384af068e0ee450d4a91949e2602544c23b107d12ce0a781cf068e1046259841114052a061cf876c94f712cc0e78410814703ac11582ef014629aa53cc10314f2095c4834a7984ae0e741d2843b0de929de0e784b30809)) (q (ReplayFast.packedGroup 6 0x28e1fc80a280830b0c0204a9989ee2b420bec20702f929b62678a9887af11741eb4a11899e123424a8477084e13445b981c5001524a65c1801b036e26ea3f5c22b14211f9e1a489288da313643684041804a05dc020429f855e0a7a18ac46306720a3c18a46978206119c34b47df83861aa2349c04b033119b6349866d0fbd0cb6117832c8f6f0fac5a686a88d271a4c53687eb16ba1f9c4bb84450f6d2a56097837f15292d7621a869296b712bc11c85d50e0e13ba5aac17101612b4e27b822f174e147a510c09d14410f6e1be83da9523119c2664a6d88861a4a532c3e3171e034a52ec46f08e226e218dc46305de0a3418d4a0d8b9209aa4e5c03d052d26b65c589978ade17524bac2090b6515762ae81ec8b4308ec387453f88be1a5a27dc3a90be910660e9853e87970acc24d8a88801f003c21141a181d60f02094c117025101b61f682b308c6106403c8037034201b211fc28f047d09e613c82a486ef13dc310432d8406168214ec32d07960d5c14e84fb06ed00d608780350219159e01d8037022111b60bd846c889f113c2b382108fe709641eb83ef14d1066e22f87f2831f00740c781bf033521862748224870311840c48229035d05f61c084b702f92096118810c90170ce418e470b844e097a28fc4f7045e147a29ac467067514ce03a81e08a5f1194110452788d629da28dc13715210e5637b839f0e150e3e0bd85da860b02842b442e9904a0eac41642b385e6116a032c997075a0ea44ba4059872a29b44ba400f893a123c0fd400d845e0982002c32300f60c141c780590a6a14cc007851b05d20014032400988be115a003c321022e0acc1ad800700120032003c2b3022e0d6c003441f83ea036a20cc3ed04410e161c983c084eb025c04c8274864f0e141e042758832107c25040ad815a2dac193404d80fa0132003c007053905a6297852702d102560fc84a104ea02541a6458584ea1612020c07f00810c261848a648aeb09342ba89f2901308e435947f9939623ba3fbc7f7101208f443047f7847608e43fb4775901608ec11c87f886532984506877514b90a7e134829e80b71294194404380b6010a3bac35b15950c3601f8298807300e425282710619161e25187750b0e0d8c1b587cc8b0f1dd4251858715a51dd625284a30eea2b4c1b389ad029a1c623bac4a509460d8c1b5877496a31be438e8b4186ce1c0a58cc367122d161e1b387e0801b161c003800d05392be61bf82b495e30e941d485e68d5b08ec35645b58b6a26f2573c46716a91cce0e8873284cf1294232861e808f011c03d826695c7089c0b2450388c6140a0efc01d0036077a51ac46304b1189e1f58a348c472b8c31383a50c452b8e1d483ad11012b7e46483a90c5d265e32d83a50cdd19561d483a50ca9189631283a3073e188a312c625075a21fa4c6c239131a265a51dca3b132d2b5e0e282d095ab01fc54d4a33836a108a3bac979029a1bfa2c6c68d0fba052c39343d194660f443ba44fb89f61632569c4a512de1bdc0a687c48c9b03ac3264ad182620f7a186c30d05312b3e21b890a959712942518acb0e122b3621b87029597129425184430876264a564c12f07bd2b1e25c8200842f07440bd8216958b1184560c3f305a12afe11b824c8447061c1114abb88ca0b5a4c8c2f313212ae6272810e802b007400a822b1019121609c8484956f00b40384ab5806e01c2431c9bb04e2002a2edc23d03a6084211fc463047d0c2e18585da9017218c11e880a810b0d6c0424ab3969208dc5c44ab1962a05cc58c45b58e0e16d2554caab15521c742168720955f1c7434a814f0cfd2ab60a4814b0fc92aae221843708621c6a554c43b086a26d2553c22f021d046608c8af88427074c1094aa3971e0f8a550c03102b2055454ec46504b12a66118846113c12a5627983e2855309dc154470f8e1e2702548ca7b04ba29941124a7788ba29da544c2f304b929f60b5815494f7126c12e827f05f116762ce84ee94f3133c22f854e8b4f062c0c1810282df04fc15485a7003a07dc0b74327864e09b414e4a7787da0b4251dca3b0add29461f984c8949f08ac10f4a3b8a6e28660e88212938714dc10848b583a608dc0f645ab899206242d544c988c2132220bc06b082d198627b88b48ca7198432945c588ce270a298c2290a6101e622f85c480c713cc031402980f200a2493c465143105c625b84f3040e05c22d4c4d1099e2b1c2d48b730015140613c8b6e8087010c28040078086001a042c1170109243e0c181648e671ccc4cb4375924e243c1ba8972946b06ec2154a31847229124c0c2c513022b8a505c4910926026a45eca0b117a0eac4634a27893a123c0fe44118952104250fc22f0262044a47eca7d074a0eac47e4a1b8972109a50cc3f102a20b5a508c01f01ce29ca4edc23913b62fd210ac17b0429283e0bd81948a730ec429c824e86db0db41b383731159282e1cf83a111711d0e0e88742932b05244ca468787561a1a4e9ca850fb51d0e11c82128d631ac41d586b28e7b1cf41d287428f9703a43e549c98da2139a484c1b303720b42437c3ed05ae242401f82588b8f04ec0c7449982f6171a00cc01909311b46368810e90d709c400f40ab815621bc1b9888081570dc44354085810a02aa4ddc7a500150bde1f682f68aaf155c0f04411895e10424ccc1fb017e) (q (ReplayFast.packedGroup 6 0x1066035810e868713dc098800c820b041443a8821047a12c44978911062e248c20c83b306850c5e1cf8910820b2b3c21b8317103608f4218892b053e2c642d2846b08de0eac29381048833174427689c10a960eac2358933126a2d9c4814343847a12c451b85db01ba05e41d589030796247449a83430a960f9c20c85ca86bb0eb41ae432b8656242a29fc3ad0c1914a65a585bf07761752293c3f3033623fa28ac5cb0a9514060988ad286bb0d7431f44c98d5a1ffc356823d10ad106e0bd866c87a305240a587b284bf06dc12f437981e62a9a0d7c231035d0c5e18b887483bf077c13c436d8936127c5b2435d8c8e0d9c3204359952214fc051432f873e0eac47d432b875a190a14ec3ad05390c961d68646815702ac43a4321845e29e218fc46713dd0c761cf86da862f10dc43841af88ce01ac0d742d588fe084214fc39f123d0a761d5863c827f08a409f4297845603ac0b2428982f2149a138c46109cd09b6231831c84d305ac18b41fd89ee08bc5ee41f9845620020fbc10d0b2e042a021c0431619068e118806b08ce06c20b7c23108ca27820b4c19b093614520acc043161505060c68b70807b00f40a0413f831214a40b2849d038a1322095c15b0a410486541811d856a123c112411b87e204e416b402f805e015208ac3d10b1904164d089f1136d03f607e8437109d03f640f884f08761b8a04dc297052a118c21440078062001c02a40958756240a037c3ab11f101761b688db06ca2342015c1f9015a0252003c05d018a00ac0538007027201bc43981c101f9017601580a7000e04e403788730382017406780fc80ef08a40b0405d822a017409c806f038606ec439803102b229dc0e0802b014e001c0a2807702fa03f409f8aa1093613a404d80dd0209045608a805d027201bc0e18873006205640e081b50056029c00382ab00b601dc07e80c9027e2a8424d849509d205bc04d80dd15ea2c4c5948b2d06a609a41ad887d06f20a743e087d31189045602e813900de070c0dd88730062056453b81c1036a00ac0538007028a01dc0be80fd027e2a8424d84e9013603740828b3680bb04e40378873038200ac0538007040603f2021c04306ba0d6459d4043967a0d6c59f402b800e04e4015805d027200c443980af02b213a4550402b800e04e40378873038200ac06280fc805706d4577800700de04e40da8873006205640e080fd019e2a8424d81c3027e12540fb83f900b60aac5818afd06a600ac2808aff008609a42be832b0511041652e847108861b3c35d812b0d2103f65138aa0815b134425080838696020a042c12f1049020e1a4801e80df001c09c805d806205641f58aa080872c1457f829f15f90046233880a800f0b2c0188139010a001c0da8873037607040e181e902fa2aa4138828b051e16ec471808300ba032406081fd0022282c18f806f08f22ba458e8b05164e01ec0214077827207040dd80310236055202ec139000e21cc0be8b8f038606d455485bb010600c40e081bb04e207a404282d505960aac02e811500ee2ccc5958b2f015a2c0203bcb8f05aa0b2c0d1405d811a05a2023c36706e21c02003c139023a0b2c04282d50272070c0e081b5037600c402d83ff0b76108407e800708f22cda003c2cb04e20c7c1ff842114ee25ec147840105162e3c43182d5081a001c02e841b08f22cc4593804715d10176050896514160f044578adf020a04b403b4047965a2c1402e826d0242011a003c2cb000d0c7e1908325063e2d1a0d1cadf08f2001c59b40fd810a004406280fc80230044505400788f22c140038b2c810b2e3c05e81b503862c7c23c8b2280232e3c00881b515e500460088b8f010a032407ecb8f036a2c7a042c1b503862b7a008c0fd024a0cbc16a8031010a004411a816980b604e40ac80d507fe10041478ad10b7607dc04c84a1099e134451c800a802302140f4832f171e07040c88b09164a00440d18aec810b0cbc16a82cb171e0aac0da8873038610345808b3316562cd4042835b02d10cbe09c80310126181a138c271051e18720b4c32f02d1187653b82f88087048402140918122103c0ac46078b76056208ec03102b102b61ad80ac823704e40188229101a056400d83ef08ca15e402a41198c3a002a08bc03702b1045608a811b022e048458741158232045408e8afa8233046457b459d875e0eac31f44df94020eb41d5864e87d3137441b435786ae0d6458343e59706006c3d243db80d6119c53442ed873e199a036c23100da191c22285f280db08c45b4864f0cbe196c1a18607045218ac0e88065073e199c25783db0ce20a3c4eb83e9062a01b433a82ed05c6206433b43db89be08b4118865f045218ac32d8b690c9e12bc1a1860703a218ec1ed83b1047216741f283e70cee061415943e984622da432789d70cea0a3c27184d909be13941f283e90a5e19dc0d3806d1016199c1ce866e96d308c41d5865a96cf0bcc0044b6584f210aa5b1c0dd14752d862ae824e96bf0a3c1eb4b5d841603525a6c70f0f912c460a284288f0302ec1ef445788ea115a2bcc9270af118263c08609013e1fc2024c049047208f430547d38fa615843a14213846e084a301c3a50c052b7e5888479162517c61d685f08c6b2b7c1d683a50c692b4624e81d90af11a5e11c870e810314fc34b40078102001a3f3c49b0fcd) (ReplayFast.packedGroup 6 0x9541b984bd06b9095612a81d707d61294220827b05c209a4200839f0f5e134406d83a50f6109a651a826885c30514007878f0b4509ee00781450d0a1e3c29f425583ae10a4231844104aa09a61d587a884ab075c214846308820a7400783ab11fa0cbc4808811026211bc25481cf0b4a0e6c11e809d0d7a21a2112c6890f1e1a7a0fdc3ad074a17b20f9c3ad0c29075e25e80fc82db09243fb8b3882d704c40814167846216ba0b1ca09150228a20b0c28d146904d635d86f7074e1b92085c3eb0d5209bc1da41078b3a17fc1d487c481db05ec10b863908a1036e27b8b5280a7020c12d403b8db625341d58970801f110c007402b851e0ce418a83d716e60b62007c03b001e023c015835f06fa03b406d848f07de0fb41ff805305ba001c083816281b7003c1af810b08c6036a085c00f011e0d7c12c828f01b503b6007808f06be08fc06dc4310df602461d586ee80a710c437d83670e0900ee007808f00560d7c24e81d703b22b442dd8465044a2a845c8837d05b9003e1b4835f012211945c884e509ba0cf44eb814507d600ac1be8ab5001e238c287815502d609a42c5846b038a080c5638161016e02ec3a0872d07be044c1d88509097e059a007c33d00560d7c1b480910802014c1be82e108ca00645c8845d09ae275c0a2803b001e080c06d810b081e0d340b6812f017604d407682470d5905b61b4835f012211945c8802b067a006426b814513ae0df420080530076003c10180db0216103c1a684bf156a139426e83eb09720f7c08982550722108c07087410e5a11ac0b3c41f13b61aca085c203039a07540f980d30e821cb4092812f0215036e1b4835f0122100419e805300560df423284dd13ae1b541af83eb097200ac1ef82550762108c2358508801f0da401d835f0122100419e805300560df44eb814507d612e406d8125025e04cc0b6800f08460be40e281fb039a2c843a0872d0217107c404855681230cf41af85c305160da401f88e309720fac01584a50122042c49380ad02ce1f7c42e416789720b1c1e0816d07ba108a085c369067a0244101802b06be170c145803f11c6275c1f584b9094a00642878155023609a4354846b14220b1c13d834d07ba0ec41c88509038a16645638167016e02ec396810b083e1bcc5ad86b2883f0d9c1d685e887bb0df41ee80bb038a0802048c02b06fa0d7c2e1828b007e238c1f5841f124e02442bc441f8b860a2c01f88e307d6162c0aa434189a216ba18ec31d0dad0cf61af834106be0fac12c833d06be0a3420f436986be10a423184b900560da41be85b70dab04bc32f466986ce0eac373465f8cbe1b941d785e68cbf0eb41d585e48b6f10a426e8a5307c60b1c3db458b897205ac13481c503f50da61af84290683118c19ec44105471b5c1d586d483e311042c5402b80560362083c235020d050e21886fa820f169423784310e3d036622180d1886202be38a83a50df5023e22086e080570d7c01580d9011e0a4414588e313ae0fac25c84a5015e0b2c06886a881b3110c023c0470cbd02be1af83eb09720364211847506be0cf4015808f05220a2c47180d9020e129425c86a907d6108c508827b08d6275c0e2866903f62b1c0418203016e02ec0a886490b32040c08580dd015d041e25284b90d520fac2118a1104f606fc0e28143015a19a206cc35f0056023c148828b11c6275c1f584b9094a03460b580ad128d023e015835f011e014e1f582250972014c00386a908460a8c0e288e302c5023e1af83eb07ae0cf401589d709720b8416d89f502da108c0e283bf1332127c12d8946805712f41c1836906820d7c1f58abb02a6119412c892709721294047828d04de03443548231000e041c0d2802b03e2036409684f90b5d023e25e838306d20d7c1f5834108ca096455d8153124e12e425283b5003e0a544718007015a023c083820311a613e45ab86528b17110c360434186820d7c231844111f9107e1f584b902da0ed21a0c35f08520fac12c803f097205545c88340867b0d7c19f89d70679095612a841f01a50d0608d83b483ff0964170805309d102be25484ff0b4a16e42db85370b160d04057823910fa0e9444540af91b21e7442d82170e7d024605784b903fe001c06b80f10121023e05781ff000e041c04780d68bc7178c1d686d684e7060406b40d1807e0fac25c84a514fe0a54139838306d209bc3548007020e103c068802b03e2035a375c39d074a25a236dc3a5074e24f206ac3ab12dd00be06a802f01b11aee1d283ab0dd51ab60b68ac68cdf201407c416382c607ea334c4b913320b7c08382a30972080413d80af0699197e379836b0ded0be60ea824703f503b61a4834b05f203b413141178356045c0d6464f8db20d9c36b4603873e0e94448459d875a180a1afc43706bd1416120870a86bf14142ce434189720d0424d849f1436080414d80a706bd003e25c81b70372003a30ec9ad17e91416282861d0c7f080c280450588861c0c36684430df2110c1b3863f0a0a1ae411a81f9073e1c3231fc2390a09187631f861c8c8308d40fc463f888618f61d286f88c770e9c1d2893a8a0b141427f459d8b3a16aa315c655075a19a230ec4430e25181e22185ee8b57110c37c459d8886165e1d685ee8b1b08a42d5429d853a167447b44c58312089c24584c48afb11d452845278462))))) (q (q (q (ReplayFast.packedGroup 6 0xce12280328d97134418f46bb875625f204ac09512210dd617983748c57118c1f6862a8d5b0eb44bc41f183e213b2354c4cf08ba036a0cdc3ed03351a8e23189c88d3b0a3414988e28d2710ec2f9468592fa027c33a468192fe0e944d9459b8e320e9437f4395872a0e742cd41a38366068a2fcc8cd074a23a227dc4fb0eb60eb42fc414b87f204541d2868502961a02342c595029a1602340c14f0d11099626e84e504c919ee1cf89a68cb71f841d287cc8aa31f842a887cc89f70e9427d436f86de196a33cc8cf074a23aa2c7c4750b1d19ae237866c84e3133c1384631971614dc318406980d2271a334c0e716e1196e4f288c68caf039c3b344b385e612ca32ac3bf1321193e22f862a8c7b07242de81bd068518ee0e483428c7324241a14633803a273a318cc01144228620c6c18d0fd5187e0ab86308bcf277c2f389bc831b0634406445785e6115a262c4cf08ce131430f41e582f207922b5c46b1589090622e85d280bb0aac02e419d848206742b5450584061412318c615086e110c37683ab0df10036096800c8c5f00d4535434184620d022c5c46f12a9014e435805286f3091419641438262050c1bc42f7830a0bda1d3c58b074d18163028ab88c5b1a4c2ac462b85e628322e0c4f70b81185609b806e8c2705d458d461193460e844a944e989d202b2307c0c9154506760ce83428c1b10ec3bd43a78eb60e9c3a8460188761bc22ffc43b0e4517f637f843b12f116de35f843b11410d8e2db83a3075a1bd2023c0470e321c241b186fe81a702c406943a98cee0ea44d945f792fe0eb433b45f58bea0eb41d187588427084c2f48b488beb17d41cf85f68bf70e9444c45ef90be0e9442c45ed875622022f5c6eb13360e7c4b845e982f203741e545e7876211ac0b445e587e6163c0dd84228bbb25141d5896286cb0d9432d45ab81d60d2417a825c85e30fd41d2846f05e10fd6237895a858b0fd40c782c485db0bb44b683a30cb50a0e14185aa8b9320fc11c823b0fe1116e22f85c908b5102626784088b83134427342f188e226ba162c2f108b50ae64c082c505710ab604382d081ff2b64572844b15c103be07f80e3055a03ba176c3ad05d916fe2df8601073e17fa2dfc3ad07461f0a2dbc5eb073e179a2d5c62f0746231a2d2c0e9003d142639583a50e5d100620083ab0a11168e11e89c08b3b0eec55f459797ce06c2284c3a5129d0a0e1d6850880230a0c008438d871a22e41d388c8871b0e941d588be844b0894483838c8b2b19e433d458b874a0eac3a945818e4a0e943934541874e21da1b5cb4f0a810d761ae87c106d61f122bcc9390fb914fe3c983a50f2914261cf86328a0722ec1d588c489af118c146898489831a7c1d685de897f1a8c1d2869e8953201c1d2880288a31b2c1d286c4883f068c0d981ae881f17741d68688880324fc1d3897287d3134420443dd82c2140a1e0c4f716fd0e6e00d896482c30fbc0b0439189e62be208fc4630fe5001608f800486eb117443742f788c20bda1b6c49106d90dce1b983ad073e184a1b9c82b07461842197c82f074a211a0ffc16303fe26740bd860283ff07fc0bd826d90fe0e74440426994560e942ca4225920e25ba0ffca3f12e505b646283ad0c61050e0988a1f011a2a9a048c7d70a9501be007843108860244353800f012201bc221814313ae1a720a1c091088610dc00786a48123024421b85ab02860d9c04884431599050e0488443086e03641978091088610dc037812f06fa003c25e85ab0abe0e7c1d585810e1a1bb404e86bd0266082c0b640d98c7a1c4a048c44300de024406c89d70269036606c809180de02444eb832f08860df40a1874103fe154c5a786690dfa11bc52c89df07622a6439641ff839e0fac0f18a03013a05145298429157609a20a1c00f065e01bc1be809113ae0fac2218143028a294c2148abb04d202742c0874082871e3c343822481230cbc221843100de050c048837d06720a3c11f846304da01ac00c81fe82bf0df40af432f865e110c0a18443086217c2197c06f06e6275c197415f89ee057a1b9c443086e165c37c413389ee04cc039437186e20e941d6866a86e325c41d4865686d30da42f283a10bd50da61d783a30dd10d7e1af85ff075617f21afc3ad075e1eea1aec37113f10cf62f783af0dd90cbe221865e862b08ec34042fd91ce0e9446542f9930e257a06ac63b01aa252a174ca8d0f790a8615082e885c321241d2883285430e9c1d28822853b27f41d683ab0c5907ce0f9882d0752184213dc27b10460ebc308427b875a0eac30741fb8caa18ac4b7408f83f62bc437b406f80de023a0f8c9c30b9502ae25484ec80df075c1f5806f0d0a110455d8145001e110c34d864f0f1d01be037844108861b5a037c44101560d9c3d680ab06ce01bc220800f06a220540e781e3171615bc12b81f084d3139409783e90542044a055c68503ae01bc22080ab075609ec255878f0b8213040a2809d0b7e294c21483bb09ca118c17e832f115203ac55f8868815712f4007835d015609561d685fa81570eb414e860d08c62c443c7406f84aa0dcc0eb83eb04d209ec055868513f601ba055c37306ce0d842a98ac3075602ac27b8b7f11f204c42528463146a0c4436880da815712f41ba874702060e3c055427b801e168a037c36706e610a4231806e84d3) (ReplayFast.packedGroup 6 0x24e02a84d1099e0bfc337408d894a08c403580930d46024c2b482310832023404b81af02c212ca04bc09709aa024c2b482310832023403584a5034612cc146831b082e19cc10d8588812f025c0d180930ad208c420c808d00d612cc18d80f30306025e24980930ad208c420c808d00d606bc2de84b306361b54079409385ee01ac1188465012626fc3f78319051a025c088841f02a212cc07380ca812f024c3f7828d0142038a049c16107ba0584060806b0462119425280a10222024c04c80e9012e15ec0d683db16b2002c14783ff0152128407284c304e503060b0806b0462039406b80c1022201ac20f8b8f096603a408f40e5825e01ac11880c30222107c25980e907b60a3c19f40d782c204bc035823107ba028408880e901260f6c06b828f0705008656e802115d5038e259841e8197039418d85a4817304b4182406d81c6042405c82350196229403688f303f208ec429410980da23cc06588a5049a15b45a786bb12ae25f41cf89a707aa26e4208854a81f703ec04e8415180103ee03582310ad204440928b6281971fa403688f30472093430e856f0a6e115450c80dd02f2051406581eb035e1df40bd89b9079602e2065c06d11e608e43f486750d0a30043998553158603ec50c40b5847201ac2ea856f171614dc60089dd143101b64be806d016a1194252822d073e269c2e08166817305644d340b5821226d2039ca47029218b2036c0e30fd2048c098822f0efa07ac0658553158602d4039810d01ba01b205ac12309ee1df44dc80b9016a2292065c0cb136a0694502885283d725f41d589568367129435441a5834a13dc091c123136106961bc80e282cf0e944d84159873e25f2091c3a512f9042621d872081c719d41d6897c81971fa427b822f094a10244dc89ed114a074405a856516fa27cc39040b583a205ec10b821101ba08d405a4073826213dc11784cf08be13f45bd87e9136a01cc03584c5154e229406e8721029a2fa411a863880e713dc0988073045e13dc26784fd136a0e5c06582c512fa102449989cb050e055c52d40cb92fa0f5433d406d8fd204c427b822f022615a402f877d0196133c27e89b5072e06642a68b7d14062fd403685051149032e3be89b9017222940bd84cb042d02e64f680a3136902d61a1851f026208bc08680c5013a043c02f803509ee02e43be8071016a26d40a7862d03cd02d64f684fd114a02d40d9820f01bd02e6098822f021e13dc0358aa9094a059c1a0854305f6002a021c04302b1008e37887bf02921d5200dcaaf00362ab45178728803b08441d985d11496113a00dc71d155a1dea000c0b9002e015400d801d01962014011886b00020abc07140cb802e015407c40b9802e015409180f109b21354269801b019604240e281bf0166037c5c184c9016a06e4130820f01761fb40f580b88213125424684cf0212219421582770cdd048e0da80f882170f54051409b876e01ea048c149144501ee03d8919086a1b6203dc6d9040a1eb403d84b907d61294048874908ca2aec4938259028a054c04d88f90d3a24140568274813701ec180810b123a16c4456809b0c3a21b204dc4b9094a134c04d410b801e01ea04dc1d50349024603d819103da12e41f58161146a0a4c1da8a7d013501ee048846b0bb2175c40a810b0e921b643d68149148e15642a9804b0a0e2d3c0cc84b109da13ac23d812306460c1c1e3807b066d09e623d83030899042e36c846507d6024412c8443123a12d40e1810a8123024448e84430db109d61cf89128123024436c812b040b10ec48b41ed91f20eac48240918db209e4456891b0f5a01bc21d891d122e128c27a85b3040a12d41f5897b056a2054211829b039e05740dd846f0b52024411a823d10da089c5718275054a0b242d7801717222182048c4b1012207b213cc91b0f5a01bc48e84b50876245c1f5842302ba135c13c886d0c3a01d40a28abb0e91135e3d688150722073c258823b0e6224541e48b6084f3246c237806f123a10ec48b897b053616a425a84a303aa09e203ac149141e01d4490412b825625ea259c15302a2007a22dc3b716b50ae63c583a50f0d0a9e3ae8a130f8d083615382b881db040c2e3406d841a18f427b822f09a213f442880ed00da083636b884481db1cd4051820d0ff901b626b861b069e0f54179845f099e01b440780db090e116a036c24b102e1ff43c8875700da0ec4076884b076e20f2036c6db0f22074407a87d909e205e42e585d10a6e0eec3a180dd0796083439a806b00da278c08743d585e612cc24d845a841b08341a7c84b074a20d2106c83510aa11bc106819107560eb41cf88290c3621143c883d501db03b41a7880e89af0eb441a43d588921cd436e85cb09a220d41d588290dca1ff4051822b10a2129423183d514e2135c4df8a6a8dcb149429b81d102f6210c4f4880f10a208bc370c4f709f91b761d887cf09d5077e0ef82a4869f134411784f70cc20ce441084fd08722142076c7fd0db603b42e586dc81db07443e585370a4a1d0c42180dd02f20a0413183cb0912124424d849f05c621541a780ed10a21cd42e281af02a213a236ec7cf10251b6e235846f08e221545b388528daf0e7c41a43578dba0e9436b404386ae010a36ac1b700ed06b60de81b703590c160b0830507b91b46232857a87bb249c00f815307b9)) (q (ReplayFast.packedGroup 6 0x10ec30e8578822b008411c89950cd9042601080f982f611bc11c801d08fe2912076c02101da035403a80aa81db0084019806903220dd421d82fc81ab00cc33c40d180ea0082065c06500d200840c885eb007603b2055c033019501a6010813500d20524174406985d20084019838d128e019403482a1010618740b040838456075407581f916e208d40bc8a4880d30084019838d026a251c0328a470ec2111c2ac8161046a012c11580eb06aa0592019c03300d2020a054c0210322052c08a83a5054d00ce041800f006602a405584dd08ae01bc04140ab810610dc05480650066134411784fd065e02ac2358b6708de03e2054c0a901a2020a05cc17b003902ae03280330042064401d80d7047a020c055808f0b9603e429b838e8153110c041c0a90cb602a41748065045e00cc268854f08c602a404183a502a1020e04187c6815300cc2688065045e00840c880b9094a035408484f50a9e02a422e810302c10426010819100ca1fec01d80e881ab00cc05c80d50ff6042431586808213008405c80d500ea166a06ac06500661344252822f004213d42a780a908ba100403a8134817302e406a85ce803b11bc00e40d580ca035419080f9006600840c8803b01ae01d406c40f98eda26aa05cc065045e00cc26880b90a9e03e205cc159004200cc0c880650076117c08480b90876046e38b83a50df9042621d80e281db22141d2889a81c71adc1d286b281730744010814f0a66283a05ac065004206440818887074a227203cc7f1074a1fd2019c03300f20e52019c3950066110c02c40338042064405a8157128e019411783210a9e00cc08180ed03fe257402a80de816b148c0108149128e01941178191016a0164190854f020607fc52a818f037a26ea05ac13b0c2a089203cc94708c6014e21d8224806713d4203402180ca008405a8053040604b40e4803280a7038c05a846700ca046c05c82f300a6121c506405385e60424035807900a613442338a0d093a123c1fb84530b0a06ba084c2f308ce061410e40b9821202e421b834f09621a040a980e9047a051c06e8a37076617442a5415380ca03ac0a3c06501c602d4010822f025a106205cc02100ca038c05a80b9021201bc2e740d78bf6220a05ac10901c601940b180b50076035c0a38509086e2e04037819b08d6023a0a3c109001e02d2084c10901c6008427a84a300ca08bc0b184d101522e0421d85948213019407180210d9602e408440e380420e9c4a384d100ca08bc07184f50b5e056406a40e38ff601a62218134804300840718068822304440bc84c6827b03ac09f413b887e0e52091c2f90b9d038e03280e30ff602342e780e301f310ec2cd40e991120e9444f40e380ca038c1c6808d086e0bf2071c06501c6251c04684370449038e037800f00ca038c15080e901aa18542a282e9028a1d840b040e981c610fc09a40e380de003c032808d086e019432a832f028e179c44c85cb0a6e084a05ac763074a1de2056c5cb024a18c2010c02100d31cf408d858100ca0e9c01d80d700d205140a58b8108c610a434b80e280d301941d3803b0c3a035a029c0e906962a2201dc65502050086032811b007601ac20f808d112618cc056801f007e01e407c846700d20cfc155803100a6008417882e5040e11bc170402180ca03d405a8207004102b6032803b011a107c029813b027204f42de81b7015a02d6197843b097d02b625b876480a7019401d806b08ce08c42bd8065015a014c0a28123011a054c05a82fc82a71d840a8c68d08761f72091c53f144617ba056c08d046203ac20f80e10c66159c5354053874a014c056853f0bde1acc0a68a22815b0e9402980ad016b10ec22840ad874a014c0f485c900ca03ec041c43b0d11014e032808d04620bf444180b50f8d00ee09a815901aa119402985c3086a00ea029c0830542056406a892700ca048c2dd80ad002e0efc029412380ca1f2c1d88122815b02b414a408382b2035403284a3096e059c0b08083093a07640568a9d05d2249c00f805304de0ec455d814517ea154c5a7876f0f6e00ea056c23100ce054c3684083894612dc4938231010603a4056818709d102b60a8815309d1020e25b82310946020c0a88567015a0fb453d40838346249c041851a834708c40c3c0670da1059e11880eb03aa15145b8839b14f6061c2748153007a14ba0b0c1610bda21e20b0c3a50a81056621d813482471cc41c6411f837e108a08dc16300ca251c0468109844a10ec1ca40f9837e16b2079c60304d9038e3bb83a50ebd035e39b83a50e71019603280f8811f12c411e84ed0b9614dc2ed85e9146d019607181f30962194c2688649094a118c079810900ca0c7c27a84fb0c42188c11e808f09da172c29b85db146e0e3c0bc80dd07961962047c0f30c92118c252810900ca13d431086230ca613442a780d7063e13ec07181f308d6066c32c838f0aca2df4523808e8213110c0474107828a1852079c63501c607cc083823b0c92118c511870f028a10a41b840e381c603cc07cc08f087607ea079c08f0ca61924072843506e1039623184b7094613442e189d707d60a4c34e84a1015a046c3f340e3801e019206bc22f020d032e3cd83a50f3d03060b1822506de148c5128268814312d415a4099875a2442049c4950b8a11940b08259051e024a04bcbe701f1) (q (ReplayFast.packedGroup 6 0x2aa203dc4a3155100be03d8111005d02b61d68160805f00bc002816300f500be017800500f602b40b8881c815b00bc459890d015a03cc322809f0113073c0f18b8b011102b63d580e5015a1e143cc825501e701ec002805380a6018a072c02f0f6a25d403d409988e212b404c402f886a00ba056c0a900f5026611c80ad0ee101ee079844300f502560d9800480f71ee404a80990c8e04ec43a80e5116e05041ea807b126a12bc1c4846f0256208209dc0990c8e039445b823901f604ec3a74141862e248a072c0e5000a05040bec1b301f905063dc814110ea13dc49a817d0e9e03f41a0809312460e84481417d80ea03ca0adc4b1047a18c428a4141848600bc488834306662084098822f0f7205040e4874e828301cc02f839f021e03ac491413b932a03ca093c60b013e1e0a08ac15b0c4d02460ed814080f304540ca898f00f202340c6865c80f3063c46b8769024e01e40b888390e0a02443e8412780f226243b481270cba05f441c818f11ae1c143e88149039e111c3b0813b073a08d44468179052e260a0bec17d0e09049e3828127107205f60be844500f5049e0c788d71312049c0c387d0832b10ec382418f822201e603c806c831b0eb44b0418784a2291a03cc961001e20e41d6839f075619744c18943016601bc03c888c82c3058446684350d89059e115818c82c305844558167088223420b3c00502c712d41c8416182c22344362800512ee10d4466416188861b120acc61315b5054e237896a8127024c1334151829212620a5cac100d9051e4b383ad0cc504d609a8666827714cc0ca4135875a25b2096c27704fe10aa060c09d018104ae3208a4481cf152c056c0ad1319021e03380e70a62021c484411b8aaa06c2078c01f14d6088a02ac05501e104461048110822b250c1d589608223156c002410b846209c2083cb7d020e280a084c23d133d022e244808a81670f54037409b8456195a013c2bf004d022e24b836c80770824280402f800a178c097809b0d5e178c079817100c60dfc34d83b1047a00bc01d822f0e621b0201dca9506fe05c4087803b17ce27840458bed016500be34d809b0d5e03cc06e8583146e00bc1d982090ba226f4360409b81e6128c2f1835709e60a8c11584d306b213f404d40f3854603cc084808d0bc50426371806f01fa0dd418e4105820e288a079c09b07f203f2076c22b14dd026e04d881b107624bc054c1710009026e48580a90762075c49783ad0c86026c031892481530cac054892501e608d407640f581d62a9a076c0ed1162075c49782090a3d03ce48580a9124a03b44588131045e1ecc5c385cb171618c443885910d7a0a7a076c0f310361ecc07685a1125503b6079881b039e08ec07686df0aea0e243a6857d125903ce19580ed12160e7c0c9891e81db21c407980ed065503ce43880f3124a116c03d40f390e2041411c8391096a1c3c49540ed81da003c49740ed81da24b40028a6d0e9a1b7c1e8861d0f6503b605a807a81d308f405c40e5864a2442071c4d30456278408140d992ee001206bc60903cd03560cf850e81a31cec11c87448077043c01a803a8197089c0c1824302c90306118806b022206ba05ac23908de02be2578a44815708ec52240a987860012041c08301fa003c10581cb086e110c06c8157162a0df45908b41054d020e041860d0cfd020e0e5815700362c5410580830abd023e34986708107023c47786ad0ce2187445080830bf9023e21d86d30c3a1afc04785f30bfa0e7c1d5871102161bc2047c3ad0dfd020e1cf8083134501a627284dd04be0992032c47108de1c7a02cc4350dfd01360dc8a3280770c4c29a807080670e4c17d4027804e0132010c37d000900761ae8550800b01940108191003a040c01d853f004201940c8801d020600ec00281cf006627cc0714033800a0084019806503220074081803b0bde02d41b58552807700cc00e805901aa00ec068845080b300ec010801d000a08dc559899502f6046a01dc0ab000a0074010841b15650076034845f000a00cc010819100ca007401d836f047612c402c82250b42093452285eb0ade11ac1f98395079a07941684059800a019403480210322007401d84b100660dbc11d89ed09f216845af8a450bd611ac095401d80d2001400e807900b2007600e800500660dbc0798225046e12c4559828914890076019800503d200840c883f9003a0302044c56f04ad01e6179845f047a023c2358169043a0ec40bc8b870ac2176a00ec01d00b3001403480330bde095c38385e6803b0014034808f08d611c40b48b67003a014e1d88730800b001415c800500ca01a4010819104d200ec03c8053097e08e44ca4053800a00cc254401d806617e2002c005003a003c02c401d872a00840c880330396007404480f300a6081c1f68a2d072a0084291814903222c545c8801906990226019836f004208e44ca8522803b00840c880650206290407980d10a45001603280690042064401d800501c60074315843b01ad0076010806500d2064401d806f01d210ec06b80e5086a032a002c06500d2008401980f50152114411c824d0ade15cc2b683cd0a6e14942838b4f0ee202bc25c80ed023605ec2378215149a00740cb857708f6022400240ed847217941f9846b056629140bc82d4815303b40848115004201a40c883750152) (ReplayFast.packedGroup 6 0x1f4066c0cd114101f627b819d00f9033601c89b7045e04c43f2815b10a2080c0e481fc818f11bc1268a450ade15cc23e85250a0e09e2059c0b30496020c06380c98d5a19c2063c13d132626dc257838908de04ac42840b384961fe4059824b0ff20932059c56d169e02cc4db8993095e13bc27683b108d605a409d40b38ada2d3c2a584af1325017605988d500a61b1c059800500ba25dc06340b38a061e7405986c702da118c46c805d011a038c39f807510b502ce28183ed02c20e7c327801c80bb05b43ce88db00ba16e45c5850301922354046873f02c20e7c00e80b310b6248436340c991b6032421e802e80bb032401788db00ba13fa060cbf51802051406040c991b6140c2c988d513ae10c403c40c780f210bc46a40038006042a061c00303bd02fe00186a2817b000c2e040bb8006102205bc00301b502c600183e88103000c040408f80060dda03fc00315cd01f600184cc80f7000c0d340618006139a02dcc010ab2012c0a78a0e80a31104017404d873e007201cc0030a8500ae27b8004803b014400e8039005600bc02688dd09e60dfc050843311c10136028804c80a710e40174051822200e2026c01d00a100ae01c8111000a007401c804d06f600ac45e404d803a00e4026800512ee044421688e080a30e940b0404d803a00e408888de8083074c074401d8082001401c8053003901060208039000a13cc1bf80a10d4210d44204047886600ba022c1cf0476155a020c00502e200e60238039009a011402086a10d9204143454045807210dc022404d801e00e2023c039086e0074022809500de00e2022c70d0083110c01cc895079e268c01c828f008a00ba01cc039135200741e789a312ba02343b98463008212741f783f107d629a4076806d00be225c236817b073101061e78a35134500e61e789a307ae000c267801d079e268c046877308c6010444b800501b61f6c54280390fb501162228710808300741e789a305260a340b38243079e268c00e808d0ee6274c3ed801d079e268c4728293051a059c5118247108900e630e88e4804b11ac238814a803b0074176800502e200941b940298476154c5c58b4f0ade14e44de4025805208ec2df81cf088e09342b8840316f205cc1b1401d801e00742bf80250b7e04141b94029803a0a0a013c0031521007600e8027001e0bb2013c00502e200760888135004e009400280930039009e0018025000a17d42df8373003a073c231810706ee15942e6862501d2176c084817908d629dc0a983ad0cc9009621b8146803b192c49b83af0ca1006e03784ab0e6202ac235801d086e0ec422183af0035007621b860680370e8c37681690e1900362218431156614f422c83bc800f10cc220806c8007000c0c380c9004e0d8426d800707c6129425180470876048a003c141000e000c25284a3059e285c55440078006061c00680c5017a03240038483091607141008028801b061c00180cf009a2a7c0068039003600940c38003003a0b4c05e8acb0652010455e835b14390076006801b030e0b6400184db0c1e007405e8328801b00e400d802500060b2c0068045009a010452b4045809a2a3a020c4a509460d4c1fd89788073061c001804d018a27fa00dc003009a138c27080390b2e006a01cc1810005006e0018be70006061c06280cf007200bc01284e30946044c058801b147a279c530810106ca2b2a00dc025094a128c00d4039830e03240014025830e000c06480248053000c0c380bd019e013427184db094600a2013c187000601340678a9e804b061c01280270006013427184db094602f40078029838a09845ae4027830e033c0014025818a000e0128003009a12942518045081a009c01489c514ea299c56a8bdb0a76142c40f805080530134012807d14cd009e0228025090e120c08f4025894a128c554804d138a000c54d82c3005e103423c8aa5083a2a4c16d82df030e01fc026802714ae05dc020850d0a2e00a44f5802500c200e2014c5110662013406380cd017e27fc5218a15057a040419a8128804f00fc02d4003809a271401480270006013454f8a57151e05dc1fd84a509462d42013c141058e01ec013403980722a5a03dc4870906070c21080448053129425180fd059a12942438483094600a42108aa880530b340e18027894a121c24184a301e500360268a9e8007046c014807b046a000c0a68187009a1294243848309b6128c554842708460b34013820b001a11d403785fd075a023a013c4a3094a2aa420684830916003c10085fd004e27341a989d88053013425284e309c204e4014815680f7013403d81c1151501f60268175138901ee0268a8b090e120c1588044800712942518aa9030e0134243848300f6108c05880b70186271450a8a4314ce01f40ba8003038a2a2a058c04d13fd01ee02684a5090a27fa022c4a500f500a60dd8116804f1294449804d01622a3c0268a9f03ea07a405d84a502ae06440268a4314ce009c285850d0a76145c022802914ea14644f5414d805e053425286330549046e01f804d094a138c27081570c66120414c83110235061e0268a86829b053416089d0829b0abc15d89cc8283129425180fc803b1294251801d008e161c0a682f9132504ee4a983ab12f103ce2138aa8811f1294251808e81cb11bc453404d894a121c24184a3009a)))) (q (q (ReplayFast.packedGroup 6 0x8bc000810d000e0f8400b8ba11706002c0098071067206dc04b4017800e027450f8a9906fa13dc09883e1016e0c4c19d4007813a04c4117810d005a287c00380a506fa0f4c06e8001045e04c427b8be701be02dc0348253037a05f400b830f0065005e000803717ce07140be8057015a03f423180710b32005c1528b170186008c01d802f01fd02b602b82430cd602b407281510181037e2678bf107ca046406f80f70896015a052c02d07a62a5201bc157006e118c0384007813a00b41e98a95026208bc04e810d005a000409884f7045e098449481b9036a0f4c0af832d0342001c05284ba81a7008c1d580c2805f2d140178b42818704cc085814900e502962128a630a922e4452980fc800f06e40da80c3031a10ac003402d826208bc0868a1f09ee0f040698261125202dc052802d0c5218fc2c140d3943e0f040988001048a063c19c8ab700e2004c069418f943e0f04098822f021a2f9c19d862906262e6c05b406980d201820c6c04701fa0fac036418b9552252425b8187830e1a9c21d884c830f10d421686a4830b011c06486a682830e741d08140819f19ac067417788d619ac238806d02d7051c004402f856e00ba00ec2630039057612e801c828f0bcc00e413d85ea0072095c2ef003903ae075801c82530d2400e408b8456022a091c22901c102be0b58239015d041e2af8107022b05341d58132820f023402c40cf80ae04e409981070276033c21d83ab00fa053423180bd80b200141cf822f0179041e518823908fe02e205ec0bd0039030606784f700b2015c06b8343046a030407480b301da074405c40c1875601ca02cc0c1087601f40bb8059020b275c064c445005d030609e83ad00e5001e003802e80b301b402c8435075a04f2058c1d1039e03d2007c2dd001d02ae0a6814f02a5022e0ee866880bf2e2c29b80c080af02c40c281290192048c02b8105000a0eac0a384b100be04ac11d801d049a02ac398856f0ae211ac1d88537080628dc45a80dd02ba0a04205808b02e9015e06481230962017c0958057030a007409480eb0756051c05980a300fa1684055873100da11ac1d889d70a26098c49884910229032602b8107030a007402f812b0326041411c805f025619b44ca80c880af04a402b866d00be04ac082823901f60eac0a34057830e048c02f8185003a19b4094812b01120eac04e8057028d061e0c28193003906161cf8128801b0034451407d801a01f2012c00d0049039600680e480b3003402c40d1801a0342036c00d00d9008e0068022830300342db417b801a17720bbc00d09bd05d60068a5c82e3003440b416d801a1d2a0b5c00d0fa905a6006886682cf00344a0415b801a20a20a9c00d0ea9053600687be829700344a24147801a25620a1c00d118505060068950827b00342f9413b801a1e9a09cc00d0f2d04d60068790826700343e6412b801a23d2094c00d12fd048e0068854823f0034407411b801a20d208bc00d0e31042e0068762821300343a24107801a1dfa082c00d114d0406006887a81eb00343fe40f3801a2222077c00d0e6903b600686be81d3003437840e3801a1daa06dc00d0e51035e006867e819f003434a40cd801a1b4a05fc00d0d5501ce00686fe80bf00342fb8039001a017c03e800d0bfd017e0068005016204c427b822f00e6229c33681d10efe1c8c0a489f30ab2012c0cc805f017e25641d5897e816300342fb4073801a02c44d9822709a61dfc33680c9019a1b844ac83af0cee05ac1a3885500e60e8402f80f50039033600685f7001a02c44d984f709a602dc05984688193003439140b3801a028c4f6807c816300341e18103075102b6006846f0efd024e140801c80df1f2c00e405d94062fd406b405587e6062c2c7405187e606142c7400f841a00ba006c443001e0032026c22b0ace104a006c00d00aa0134006800500a204cc32f4055801a0174002806f00a204cc02a406f845a119404980bd06d1017601c800c80ab10dc19e404d800a013402881330c3d01360d9806e803702c4084400d809a006c00684c1020a103a026c01b015a178200dc00d00361a0c34c81610c2a05143c7836700b9006e006801b0d3e10c4353805113ae167a00dc105009a1a22006c06f086e12f434786a50106073c21b86cd003611240c8823104762aac20a800d07e6078435c8145031202ca026c055009902ce23089090355023e11780ba80cf096c00e405580de08ec02a806701ba02c45c683b10502126c047846b156605e416884dd047602c45c683b1000a14a41b08ac8816316742e8408f895628c202ac06f00aa12ac055846b0e620ec40b484430d61019e51b8537132d015611580eb0b5601541d885b514e2049431740558316262a01dc285005d00e60028001800200e401d80fc800300e401784f708ca099c0468341011e050c0338be700aa000414a833b054a03ba02ac20300a900e61be8a99016200ec099803900de17f403e83ab0c0102c65e4826680fb033c064807d016623ba03ec5cf019a1dec117824b00fa13dc09888510fca04ec0e780b1136e03a445080eb154e1c7402f8072819b03342e740cf803a0e7c4bc40cd819a090c31d407d91de01f447784f7045e033c326813b016226dc450877b0e3a01d43f240cf91de1dec27b822f0fca184405d89b7068e228403a871c80fb) (q (ReplayFast.packedGroup 6 0x2c0b081630b421bea00bc00100261a7c0b184351061004e0548000802312b42578078801b011c064869080170444000400981d6293a003c4b1039e08ec022817316c1000e154806680030164000800701b600240678133000608bc00283ab09ee02ec0a64009800204cc00b800d00b1001e083800180b2000401c800280030004004800700ae002c001807301ae03b401a80bd00b6118c03e400b8006002c03a843b021601f41d580bd08c6004a005c00301e6008c05e84630301001e00180070009002600180090056023a004c003012a01f421d80348007016400480030066002401680110046006c02b81070462002c04c806d0472041c4cb853708aa05e423a8ac48007006c02b800b001200b4008814d0202054c11c8231000613e400e81250c6206a200ec2390049006e0058009005a004400d814d0202054c11c8231000a0074012ca3b0e66037404e8084803b08e409286310b9600742a5401b875611bc0058009005a004409980f3021605b4118817b095e039a004c00900170584008806080130044004801b0016008c11c89950069002e115800b03aa015c01b817b08de059c257839f148a03ac28e402381e60eac080401b8022045200bc3ab0299004600b8011027604cc1cf8177015d004600d8011002e00340e880250046042c08480d1073e051c1c5852101c605e423584af111e210a011c0250022005c0178bf50ab22e2c025856f00460e7c0a38355071500be008802507da117c0a282d6804b006c0414023802e17540b0401b8022023403e842d00a201b2008c01700ae006c083823108ce023403581d100fa001400881450af500461fe801100a5006e02b8017001a006c0118109016a038a011c05700ea033a00dc0cd01f2035a00bc00d002e006c036800d0045006e07681050105005e046807d001a10ec076400d805e0032004c0090016015c00b800d005e002c02b801b07120eac0ad401b801a00bc030401782c20e2408d4009803600f400481610236005c1c48ab30b42297c02b81790ad601b200bc0c31445002600d80b1007a05c402a8009002e03bc2ba80be802f02c40b88009007612c41d58153002e01045598a3100fa015c0bc845d004900ee058817100120e7c01d4009823e042425880b900ae0eac0a1845f073e00240a3806d085a174c03e405582e200f400d80b100aa047c02f80618756050a02fc4b100be172c2d1854b00da015c1cf800880ab05c401e801b00aa0eac07d815a80ab001402a809d010a03742a3405598022e2c2b78abe807b03cc0b480f5073e0eac080803b8712168452f805700da11ac0b5401b803604e4006802f0229002622f814707e60024135846b02f207c201ac073075603a200dc13b026604d41cf83ab029a05dc00d4023886a03b2005c00b08ba003200ec4af0295004e0a980e9029a01d40804001801a00bc009822b02fe0034000804d003a072c017820b01a62c5200ec22b0002002c006845d020600bc0988605001a00bc009400d80460e7c006400b800a00040058082802f050c0a680ab1446056a005c017005e002c00e84dd0262007c01a83270cc100d61e981310ac5007e19383de802f134c05b8016803b08ac07580e1045603ac048801d0002077400f80350262020a005c001001611a4011402f89ba000401d402d800200b40a9802f0046137401dc45f016500be000839f021500b600080d7005e072c01d820b005a08ac0268ab1037607040b2403b83aa00040178109010600dc02b845d0742008a01bc22b018e08d41d080eb043d00be000800509a602dc017845f02a600ce1d5810a805f000400284f70166054c26980b702621864016c3a101d50036039800d086a01b2006c0730192008c006800113ae01f402a80a2804703ac269822b00c2008c01689d504560074048809307b200d404d801e805b08ac01689d502b900b601184d304560184000802d01260f640878035005e2dc4535812b00e100be11589a5025606f4539402d84562752011c001020608ac2d38b7102ca127456b401d825204f40ae40178002020a009c00b01d500060098001037a03ac00e807d036e16f41d0843b01d10006000818300ed000600980eb004600040ea8017068a058408d83870e61005e011801d020e004c10d81d5039a03ac000807d002e173401680570b1a11ac1cf816113be046a016c5cd00020f9c1d0802d035e05140f08553073e0bac258811a805b11bc0a189df02b5005e00e81070026086c0ea81cd01d601f45be801700ae0f9c0f083a1028a06bc202815a802f2df408381cd002627dc23080870701004e0118013001608ac4878017027e06f40194017802e008e011802f010200b427c402f804603ac115802f043e127c1df8092805f00bc01180eb006608640914033846a015c075822b16e2127c249849d02ba0b8c4fa81c508e60704215806c805f008c075822b0312000c0b2824309f1008e1ce8117003a10ec03e401d803a0234005401d8046151411584d301d600742d784f907b200d40c183c501162dc40b280f1093e124c0e281b703820574096817504162c8a011c023005b03ac0654023800202340a0401d81d608ac00e806f0126126c13e846501e212cc01e8220803b03ac00e401781d6004e097852680170e841cf8166800f001c0888058800f027427b8a1f0262) (ReplayFast.packedGroup 5 0x1c00b83ad0076288c2ef4017800e0004027802d0026022c02b887300b605641a886b4801b004c002808b00ae003400b843501490046018803f001d0036002808b00ae0034019842d08761a42006c013000a022c02b80110f1200343358a44801b00140458057001a004601a8435006d0036002808b00261e24000848d001a11ac522400d87ae00fc02c8a7701aa16bc2874009811612340414001800210ec029842d07f2001402c806f031600a437d83ab0045000600080090136007409b800d019208fc0088a450132024a006c1370002019401280210036003411f8686804b004c0c2869f047e167a010c08913be02742e685d108060eec00281ef049e016402d80a7024a2994043401d8136002400080130066061c25881cf082a078400e85a10e35007612681730ab9002604d8009005e0142004c04b0012032421a823f075600f2004c04b0056011c11f83ab0081000600982350002012c012809b008a002403e809f008e0eb4010808105220a2c01d8a6b0039002602582350026032421a8021010208fc148828b00e600f453583ad0742002402a4045814200be21a802e804b000421d8053085a00940154001802608ec00083f90136061a000c23b00260004050804500c20012022c013014601f411d823500420204148828b14d60e7c1d680090bbd000611d8013019210d4010808d0002061c418823f008902963c6823b006d028e025823b0d3d0286028823b0d49027e353823b0055026e02b808b000902661d583f480671f8c3878032808b0eac41340298d2200ac33e814f140a011450383c900521c52033c60f00cd025e3c08066812b0314033406d80da288c1af400f80b6003a030c06700c2061402b808a8053016c014409388e2162a033c06700b60012048c78d013e185a033c0670009023e1d68048811b0164002400b8016049a000c0a10001022e1c88000810f04740004085952a0002041c16f00010206090800080fb002c29640498016012203bcb55000101d600587f680e7002c3ba407180161722037c977000101b6005829c80d727840004069801623c2031c0630001019e173800080c3081c000405f801608ca02dc37f00010166279800080af12d40004055801618da028c00b0d99012e00581608083002c361403d8016230201dc00b0bc100e60058248806f002c3d1403580161a0a019c00b0f4100be00588ec805b002c0e5402b80161b3a012c0d90001008e377841f0be10076527839f01d5006e0058b4d02c1005e00583150d05001e00280070d1200040038163086a1f22003c0170036002c00081610e620ec4279837f07be0494003401b8002))) (q (ReplayFast.packedGroup 3 0x1c02f805d00d611741d68049002d0046009800b00720034000808b00ae2e44008850f0032055c0168873094e123c2488063003600541c2824108ee071a00ac06300ee0ec409780850022051400a815d013a025418581e7001e2ae42a98309169e14ac156401b825e016c02c801e802b04bc02d805903ee299451a400b80b601640008015001604bc026801f01d5002e00081570116015c5c880110a1e004c0e28a77046a00340a28007002e280c0f3800b0e1e024200bc4a700ae154c5c58b4f0ade13b42a5824d00d10056000808b00ae2e44008850f02aa055c247805b00b200340a28013101a0054272825900ce) (q (ReplayFast.packedGroup 2 0x24001802700da09ea001c08b094e015c248805b002600e400580028013022c246805900f6015c004812f00fe08c43198113061a0254007400380b201742a98b4f09de27041d88079012e010c1dc80028017004c038808f0116015c0098073001210b403a4007811612340068001028a004c0ab800b0022) (ReplayFast.packedGroup 0 0x2800700b2003400081450026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19939 : (runProg 6 (evenMask 217) (s19939,get4 s19939 0) p19939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h84 h87 h90 h106 h107 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s19939 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1393,(R Z6128 u24 24),Z1393,Z1393⟩,Z2605,(R Z4944 u90 90)⟩,⟨⟨(R u7 Z343 7),(R Z5544 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1706,Z6476,Z1706,Z1706⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z663,Z5659,Z663,Z663⟩,⟨Z1924,(R Z7243 u24 24),Z1924,Z1924⟩,Z3324,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R Z1049 u23 23),(R Z5789 u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u76 Z2288 76),Z3647,(R Z5313 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1497,Z6220,Z1497,Z1497⟩,(R Z2660 u116 116),Z4968⟩,⟨⟨(R u76 Z467 76),Z5575,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1790,(R Z6520 u24 24),Z1790,Z1790⟩,(R u121 Z2964 121),(R Z5094 u84 84)⟩,⟨⟨(R u7 Z722 7),Z5683,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1984 7),(R (R Z7693 u24 24) u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,(R Z5185 u84 84)⟩,⟨⟨Z1108,Z5824,Z1108,Z1108⟩,(R u62 (R u46 Z2356 46) 62),Z3809,(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5483,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1580,Z6304,Z1580,Z1580⟩,(R u56 (R u52 Z2683 52) 56),(R Z4993 u107 107)⟩,⟨⟨(R u76 Z583 76),Z5603,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u52 Z1834 52),Z6632,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5115 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5715 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,Z7799,Z2083,Z2083⟩,Z3503,Z5239⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5980,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3866,(R (R (R Z5373 u90 90) u106 106) u107 107)⟩⟩,⟨⟨⟨Z267,Z5515,Z267,Z267⟩,⟨Z1656,Z6386,Z1656,Z1656⟩,(R u126 Z2807 126),Z5029⟩,⟨⟨Z621,Z5627,Z621,Z621⟩,⟨(R Z1870 u116 116),Z6857,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u126 Z3204 126),(R Z5133 u84 84)⟩,⟨⟨Z926,(R (R Z5756 u106 106) u107 107),Z926,Z926⟩,Z2242,Z3589,(R Z5273 u106 106)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6032,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2504 u110 110),(R Z4908 u84 84),(R Z5401 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5437,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z1439 76),Z6172,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2611,Z4952⟩,⟨⟨(R u1 Z404 1),(R Z5549 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1736,(R (R Z6496 u24 24) u28 28),Z1736,Z1736⟩,(R u121 Z2952 121),(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨Z689,(R Z5665 u106 106),Z689,Z689⟩,⟨Z1951,Z7260,Z1951,Z1951⟩,Z3341,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨Z1058,(R Z5797 u107 107),Z1058,Z1058⟩,(R u46 Z2297 46),Z3689,(R (R Z5318 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u126 Z1535 126),Z6240,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2664 u116 116),Z4975⟩,⟨⟨(R Z514 u12 12),Z5587,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6536 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u63 (R u57 Z3019 57) 63),(R Z5098 u84 84)⟩,⟨⟨(R Z780 u12 12),Z5691,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1992 7),(R Z7711 u24 24),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3425,(R Z5206 u90 90)⟩,⟨⟨Z1121,Z5833,Z1121,Z1121⟩,(R u62 (R u46 Z2364 46) 62),Z3829,(R Z5352 u90 90)⟩⟩,⟨⟨⟨Z141,Z5490,Z141,Z141⟩,⟨(R (R Z1602 u79 79) u127 127),Z6320,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z2719,(R Z5002 u106 106)⟩,⟨⟨(R u76 Z589 76),(R Z5610 u106 106),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1846,Z6656,Z1846,Z1846⟩,Z3120,(R Z5119 u84 84)⟩,⟨⟨Z875,Z5730,Z875,Z875⟩,(R u121 Z2126 121),Z3522,(R Z5249 u107 107)⟩,⟨⟨(R u87 Z1210 87),(R Z5992 u28 28),(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R u46 Z2458 46),Z3881,(R (R Z5377 u90 90) u106 106)⟩⟩,⟨⟨⟨Z291,Z5521,Z291,Z291⟩,⟨(R u1 Z1663 1),(R Z6408 u24 24),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2821 u120 120),Z5036⟩,⟨⟨Z632,Z5633,Z632,Z632⟩,⟨Z1893,(R Z6991 u24 24),Z1893,Z1893⟩,(R u63 Z3231 63),(R Z5140 u84 84)⟩,⟨⟨(R Z943 u23 23),(R Z5763 u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,Z2247,Z3596,(R Z5280 u107 107)⟩,⟨⟨Z1341,Z6056,Z1341,Z1341⟩,(R u57 Z2518 57),(R (R Z4912 u84 84) u107 107),(R Z5410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6184,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u52 Z2620 52),(R Z4956 u106 106)⟩,⟨⟨(R u65 Z422 65),Z5559,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1754,(R Z6504 u24 24),Z1754,Z1754⟩,(R u121 Z2956 121),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R Z703 u110 110),(R Z5670 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1963,(R Z7439 u24 24),Z1963,Z1963⟩,Z3355,(R Z5170 u84 84)⟩,⟨⟨Z1076,(R Z5803 u107 107),Z1076,Z1076⟩,Z2334,Z3756,(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5468 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u126 Z1546 126),(R Z6256 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u56 (R u52 Z2671 52) 56),(R Z4982 u107 107)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5592,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1822,Z6576,Z1822,Z1822⟩,(R u63 (R u57 Z3031 57) 63),(R Z5104 u84 84)⟩,⟨⟨Z800,Z5698,Z800,Z800⟩,⟨(R u7 Z1997 7),(R Z7722 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443,Z5217⟩,⟨⟨Z1128,Z5845,Z1128,Z1128⟩,Z2401,Z3837,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5497,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6340,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R (R Z2743 u54 54) u61 61),(R Z5013 u106 106)⟩,⟨⟨(R u76 Z593 76),(R Z5615 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1853,Z6688,Z1853,Z1853⟩,(R u126 (R u121 Z3156 121) 126),(R Z5123 u84 84)⟩,⟨⟨Z897,Z5736,Z897,Z897⟩,(R u46 Z2149 46),Z3534,(R Z5258 u106 106)⟩,⟨⟨(R u57 Z1242 57),Z6002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u46 Z2467 46),Z3886,(R (R Z5385 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5526,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u65 Z1692 65),Z6440,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 (R u56 Z2830 56) 63),Z5045⟩,⟨⟨(R Z650 u69 69),Z5643,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1903,(R Z7096 u24 24),Z1903,Z1903⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5146 u84 84)⟩,⟨⟨Z973,(R Z5769 u106 106),Z973,Z973⟩,Z2254,Z3616,Z5288⟩,⟨⟨Z1369,Z6076,Z1369,Z1369⟩,(R u121 Z2542 121),(R Z4916 u84 84),(R Z5421 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1484,(R Z6196 u28 28),Z1484,Z1484⟩,Z2655,Z4962⟩,⟨⟨(R u65 Z431 65),Z5566,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1763 u106 106),(R Z6512 u24 24),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2960 121),(R Z5089 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5675 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1974 u110 110),(R (R Z7578 u24 24) u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3375,(R Z5176 u84 84)⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5817,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,(R Z2345 u110 110),Z3801,(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5476 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u63 Z1557 63),Z6284,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u56 (R u52 Z2678 52) 56),Z4987⟩,⟨⟨(R u76 Z577 76),(R Z5598 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u52 Z1826 52),Z6592,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u121 Z3059 121),(R Z5109 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5710 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2067,(R Z7737 u28 28),Z2067,Z2067⟩,Z3472,Z5228⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5864,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R u63 Z2413 63),Z3859,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5511 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1649,(R Z6360 u24 24),Z1649,Z1649⟩,Z2769,(R Z5017 u106 106)⟩,⟨⟨(R u76 Z597 76),(R Z5621 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1865 u116 116),Z6821,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u126 Z3199 126),(R (R Z5129 u84 84) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5748,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2196,Z3568,(R Z5269 u106 106)⟩,⟨⟨(R u121 Z1277 121),Z6014,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2490,(R Z4479 u107 107),(R Z5393 u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5535,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1700 65),(R Z6456 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u56 (R u52 Z2884 52) 56),(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z654,(R Z5654 u107 107),Z654,Z654⟩,⟨(R (R Z1920 u69 69) u103 103),Z7179,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R Z3315 u120 120) u127 127),(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z1023,(R Z5777 u106 106),Z1023,Z1023⟩,(R Z2266 u12 12),Z3633,Z5296⟩,⟨⟨Z1381,Z6108,Z1381,Z1381⟩,Z2560,Z4930,Z5426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5433 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z1426 76),Z6136,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2607 u116 116),(R Z4945 u90 90)⟩,⟨⟨Z387,(R Z5545 u106 106),Z387,Z387⟩,⟨Z1712,Z6484,Z1712,Z1712⟩,(R u121 Z2949 121),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z680,Z5661,Z680,Z680⟩,⟨(R u46 Z1926 46),(R Z7244 u24 24),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3326,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u87 Z1051 87),(R Z5791 u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R (R Z2289 u106 106) u107 107),Z3651,(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5454 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1498,Z6224,Z1498,Z1498⟩,(R Z2661 u116 116),(R Z4969 u106 106)⟩,⟨⟨(R u76 Z477 76),Z5577,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1794,(R Z6524 u24 24),Z1794,Z1794⟩,(R u126 (R u121 Z2992 121) 126),(R Z5095 u84 84)⟩,⟨⟨(R u7 Z725 7),Z5685,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1986 7),(R (R Z7696 u24 24) u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R Z5188 u84 84)⟩,⟨⟨Z1114,Z5826,Z1114,Z1114⟩,(R u62 (R u46 Z2358 46) 62),Z3823,(R Z5347 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5484,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1581 87),(R Z6306 u24 24),(R u87 Z1581 87),(R u87 Z1581 87)⟩,(R u56 (R u52 Z2684 52) 56),Z4996⟩,⟨⟨(R u76 Z584 76),Z5606,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u52 Z1837 52),Z6636,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3103,(R Z5116 u84 84)⟩,⟨⟨Z859,(R Z5720 u107 107),Z859,Z859⟩,⟨(R u57 Z2086 57),Z7802,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505,Z5240⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5984,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,Z2454,Z3868,(R (R Z5374 u90 90) u106 106)⟩⟩,⟨⟨⟨Z268,Z5516,Z268,Z268⟩,⟨Z1657,Z6400,Z1657,Z1657⟩,(R u126 Z2815 126),Z5030⟩,⟨⟨Z623,Z5628,Z623,Z623⟩,⟨Z1871,Z6859,Z1871,Z1871⟩,(R u126 Z3206 126),(R Z5136 u84 84)⟩,⟨⟨(R Z938 u23 23),(R (R Z5759 u106 106) u107 107),(R Z938 u23 23),(R Z938 u23 23)⟩,Z2243,Z3591,(R Z5275 u106 106)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6040,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2506 u110 110),(R Z4909 u84 84),(R Z5403 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5438,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6176,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2612 u116 116),Z4953⟩,⟨⟨(R u65 Z415 65),(R Z5552 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1741,(R Z6498 u24 24),Z1741,Z1741⟩,(R u121 Z2953 121),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z5666 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1954,Z7261,Z1954,Z1954⟩,Z3351,(R Z5165 u84 84)⟩,⟨⟨(R u87 Z1064 87),(R Z5798 u107 107),(R u87 Z1064 87),(R u87 Z1064 87)⟩,(R u46 Z2299 46),Z3716,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5465 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 Z1536 126),Z6244,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2665,Z4977⟩,⟨⟨(R Z515 u12 12),(R Z5588 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1818,(R Z6548 u28 28),Z1818,Z1818⟩,(R u57 Z3022 57),(R Z5100 u84 84)⟩,⟨⟨(R Z781 u12 12),Z5693,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u7 Z1993 7),(R Z7713 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3427,(R Z5212 u106 106)⟩,⟨⟨Z1124,Z5839,Z1124,Z1124⟩,(R u62 (R u46 Z2365 46) 62),Z3830,(R (R Z5353 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5492,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1606,Z6324,Z1606,Z1606⟩,Z2735,Z5004⟩,⟨⟨(R u76 Z590 76),(R Z5611 u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1848,Z6664,Z1848,Z1848⟩,(R Z3121 u116 116),(R Z5120 u84 84)⟩,⟨⟨Z877,Z5732,Z877,Z877⟩,(R u121 Z2128 121),Z3528,Z5251⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5996,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2461,Z3882,(R (R Z5378 u90 90) u106 106)⟩⟩,⟨⟨⟨Z293,(R Z5522 u106 106),Z293,Z293⟩,⟨(R u1 Z1666 1),(R Z6412 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2825,Z5037⟩,⟨⟨Z635,Z5634,Z635,Z635⟩,⟨Z1895,(R Z7000 u28 28),Z1895,Z1895⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5141 u84 84)⟩,⟨⟨Z958,(R Z5764 u106 106),Z958,Z958⟩,Z2248,Z3613,(R Z5283 u107 107)⟩,⟨⟨Z1358,(R Z6058 u24 24),Z1358,Z1358⟩,(R u121 Z2535 121),(R Z4913 u84 84),(R Z5413 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5444 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6188,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u52 Z2623 52),Z4958⟩,⟨⟨(R u65 Z424 65),Z5561,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1757,(R Z6506 u24 24),Z1757,Z1757⟩,(R u121 Z2957 121),(R (R Z5084 u84 84) u90 90)⟩,⟨⟨(R Z704 u110 110),(R Z5672 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1966,(R Z7443 u24 24),Z1966,Z1966⟩,Z3357,(R Z5172 u84 84)⟩,⟨⟨Z1082,(R Z5805 u107 107),Z1082,Z1082⟩,Z2336,Z3775,(R (R Z5330 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5469 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1547 u90 90),Z6260,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u56 (R u52 Z2672 52) 56),Z4983⟩,⟨⟨(R u76 Z573 76),Z5593,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1823,Z6580,Z1823,Z1823⟩,(R u57 Z3034 57),(R (R Z5105 u84 84) u106 106)⟩,⟨⟨(R u76 Z803 76),Z5700,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2030,(R Z7723 u24 24),Z2030,Z2030⟩,Z3446,Z5218⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5848,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,Z2402,Z3839,(R Z5357 u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5501,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1637,Z6348,Z1637,Z1637⟩,Z2758,(R Z5014 u106 106)⟩,⟨⟨(R u76 Z594 76),(R Z5618 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1857,Z6692,Z1857,Z1857⟩,(R u126 (R u121 Z3157 121) 126),(R Z5125 u84 84)⟩,⟨⟨Z909,Z5741,Z909,Z909⟩,Z2151,Z3563,Z5261⟩,⟨⟨(R u57 Z1248 57),Z6004,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2485,Z4353,(R (R Z5386 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5528,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u65 Z1694 65),Z6448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2836 63),Z5047⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5645,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1905,(R Z7123 u24 24),Z1905,Z1905⟩,(R u126 Z3302 126),(R (R (R Z5148 u84 84) u106 106) u107 107)⟩,⟨⟨(R u52 Z974 52),(R Z5770 u106 106),(R u52 Z974 52),(R u52 Z974 52)⟩,Z2256,Z3617,Z5290⟩,⟨⟨Z1370,Z6080,Z1370,Z1370⟩,(R u121 Z2544 121),(R Z4919 u84 84),Z5423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1490,Z6200,Z1490,Z1490⟩,Z2656,Z4964⟩,⟨⟨Z436,Z5567,Z436,Z436⟩,⟨Z1765,(R Z6514 u24 24),Z1765,Z1765⟩,(R u121 Z2961 121),(R Z5090 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5676 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1975 u110 110),(R Z7584 u24 24),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3376,(R Z5178 u84 84)⟩,⟨⟨Z1103,Z5818,Z1103,Z1103⟩,(R Z2346 u110 110),Z3803,(R (R Z5342 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5477 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u63 Z1560 63),Z6292,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u56 (R u52 Z2679 52) 56),Z4989⟩,⟨⟨(R u76 Z578 76),(R Z5599 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u52 Z1828 52),Z6600,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R (R Z3069 u107 107) u127 127),(R Z5110 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5711 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7778,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3498,Z5233⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5964,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3860,(R (R Z5363 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5512 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1653,Z6370,Z1653,Z1653⟩,Z2770,(R Z5019 u106 106)⟩,⟨⟨(R u76 Z598 76),(R Z5623 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1867 u116 116),(R Z6835 u24 24),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 Z3200 126),(R Z5130 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5753 u106 106) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2198,Z3570,(R Z5270 u106 106)⟩,⟨⟨(R u121 Z1279 121),Z6016,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2501 u110 110),(R Z4603 u107 107),(R Z5395 u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5540,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1701 65),Z6460,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z5066 u84 84)⟩,⟨⟨(R u46 Z656 46),Z5655,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1921 u69 69) u103 103),Z7193,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3318,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨Z1032,(R Z5779 u106 106),Z1032,Z1032⟩,Z2285,Z3642,Z5301⟩,⟨⟨Z1389,Z6112,Z1389,Z1389⟩,(R u52 Z2576 52),(R Z4940 u90 90),Z5427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5435,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1427,Z6160,Z1427,Z1427⟩,(R Z2608 u116 116),(R Z4948 u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z5546 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1723,Z6492,Z1723,Z1723⟩,(R u121 Z2950 121),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z681,(R (R Z5663 u106 106) u107 107),Z681,Z681⟩,⟨Z1928,(R Z7247 u24 24),Z1928,Z1928⟩,Z3333,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R u87 Z1053 87),(R Z5794 u107 107),(R u87 Z1053 87),(R u87 Z1053 87)⟩,Z2295,Z3663,(R Z5315 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5457,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1499,Z6232,Z1499,Z1499⟩,(R Z2662 u116 116),Z4971⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5579,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6530 u24 24),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5096 u84 84)⟩,⟨⟨Z758,Z5687,Z758,Z758⟩,⟨(R u7 Z1987 7),(R Z7700 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨Z1118,Z5828,Z1118,Z1118⟩,(R u62 (R u46 Z2360 46) 62),Z3826,(R Z5348 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5486,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1584 87),(R Z6308 u24 24),(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u56 (R u52 Z2685 52) 56),Z4997⟩,⟨⟨(R u76 Z586 76),(R (R Z5608 u106 106) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u52 Z1838 52),Z6644,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z3118 u116 116),(R (R Z5117 u84 84) u106 106)⟩,⟨⟨Z864,(R Z5723 u107 107),Z864,Z864⟩,⟨(R u57 Z2089 57),Z7811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3519,Z5245⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5986 u24 24),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R u46 Z2455 46),Z3875,(R (R Z5375 u90 90) u106 106)⟩⟩,⟨⟨⟨Z269,Z5517,Z269,Z269⟩,⟨Z1658,Z6404,Z1658,Z1658⟩,(R u126 Z2816 126),Z5032⟩,⟨⟨Z625,Z5630,Z625,Z625⟩,⟨Z1879,Z6862,Z1879,Z1879⟩,(R u126 Z3208 126),(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R Z940 u23 23),(R Z5761 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,Z2244,Z3593,(R Z5277 u107 107)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6044,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2507,(R Z4910 u84 84),(R Z5406 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1447,Z6178,Z1447,Z1447⟩,Z2613,Z4954⟩,⟨⟨(R u65 Z418 65),(R Z5554 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1744,(R Z6500 u24 24),Z1744,Z1744⟩,(R u121 Z2954 121),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z701 u110 110),(R Z5667 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1957,Z7262,Z1957,Z1957⟩,Z3352,(R Z5166 u84 84)⟩,⟨⟨Z1067,(R Z5800 u107 107),Z1067,Z1067⟩,(R u46 Z2304 46),Z3725,(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5466 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u126 Z1541 126),Z6248,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u56 (R u52 Z2667 52) 56),Z4980⟩,⟨⟨Z519,(R Z5589 u107 107),Z519,Z519⟩,⟨Z1819,(R Z6568 u28 28),Z1819,Z1819⟩,(R u63 (R u57 Z3029 57) 63),(R Z5102 u84 84)⟩,⟨⟨(R u76 Z796 76),Z5694,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1995 7),(R Z7717 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3428,Z5214⟩,⟨⟨Z1126,Z5841,Z1126,Z1126⟩,(R u62 (R u46 Z2367 46) 62),Z3833,(R (R Z5354 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5494,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6328,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R (R Z2740 u54 54) u61 61),Z5005⟩,⟨⟨(R u76 Z591 76),(R Z5612 u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1849,Z6672,Z1849,Z1849⟩,(R Z3123 u116 116),(R Z5121 u84 84)⟩,⟨⟨Z879,Z5733,Z879,Z879⟩,(R (R Z2131 u106 106) u107 107),Z3530,Z5252⟩,⟨⟨Z1235,Z5998,Z1235,Z1235⟩,Z2463,Z3883,(R (R Z5380 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5523 u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u1 Z1672 1),Z6416,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2826 56),Z5038⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5638,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1897,Z7004,Z1897,Z1897⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5142 u84 84)⟩,⟨⟨(R u87 Z961 87),(R Z5766 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2250,Z3614,Z5285⟩,⟨⟨(R Z1363 u28 28),(R Z6060 u24 24),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2538 121),(R Z4914 u84 84),Z5419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5445 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6190 u24 24),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2632,Z4959⟩,⟨⟨(R u65 Z428 65),Z5562,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1760 u106 106),(R Z6508 u24 24),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z2958 121),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5673 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1971 u110 110),(R (R Z7512 u24 24) u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3372,(R Z5173 u84 84)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5809 u107 107),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,(R Z2342 u110 110),Z3776,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5471 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,(R u56 (R u52 Z2673 52) 56),Z4984⟩,⟨⟨(R u76 Z574 76),Z5594,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u52 Z1824 52),Z6584,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z3046 121),(R Z5107 u84 84)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5703,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u56 Z2044 56),(R Z7726 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3449,Z5220⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5855,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R u63 Z2404 63),Z3854,(R Z5358 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5504,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1638,Z6356,Z1638,Z1638⟩,Z2766,(R Z5015 u106 106)⟩,⟨⟨(R u76 Z595 76),(R Z5619 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1859,Z6708,Z1859,Z1859⟩,(R u126 Z3195 126),(R Z5127 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5743,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u46 Z2154 46),Z3564,Z5266⟩,⟨⟨(R u121 Z1274 121),Z6008,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2488,Z4355,(R (R Z5388 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5530,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u65 Z1695 65),(R Z6450 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u87 Z2864 87),Z5049⟩,⟨⟨Z652,Z5648,Z652,Z652⟩,⟨Z1914,(R Z7127 u24 24),Z1914,Z1914⟩,(R u126 Z3303 126),(R (R Z5149 u84 84) u106 106)⟩,⟨⟨(R u52 Z980 52),(R Z5772 u106 106),(R u52 Z980 52),(R u52 Z980 52)⟩,Z2259,Z3619,Z5292⟩,⟨⟨Z1375,Z6092,Z1375,Z1375⟩,(R u121 Z2550 121),(R Z4927 u106 106),Z5424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5449,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1495,Z6202,Z1495,Z1495⟩,Z2658,Z4966⟩,⟨⟨Z440,Z5568,Z440,Z440⟩,⟨Z1787,(R Z6516 u24 24),Z1787,Z1787⟩,(R u121 Z2962 121),(R Z5091 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5678 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1976 u110 110),(R Z7642 u24 24),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3382,(R Z5181 u84 84)⟩,⟨⟨Z1106,Z5819,Z1106,Z1106⟩,(R u62 (R u46 Z2351 46) 62),Z3805,(R (R Z5343 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5479 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u63 Z1566 63),Z6294,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u52 Z2680 52),Z4991⟩,⟨⟨(R u76 Z580 76),Z5600,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u52 Z1832 52),Z6602,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z3071,(R Z5111 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5712 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7779,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3500,(R Z5237 u106 106)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5968,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3861,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5513,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1654,Z6374,Z1654,Z1654⟩,(R u126 Z2803 126),(R Z5024 u107 107)⟩,⟨⟨Z599,Z5625,Z599,Z599⟩,⟨(R Z1868 u116 116),(R Z6847 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z3201 126),(R Z5131 u84 84)⟩,⟨⟨Z917,(R (R Z5754 u106 106) u107 107),Z917,Z917⟩,Z2207,Z3572,(R Z5271 u106 106)⟩,⟨⟨(R u121 Z1280 121),Z6020,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2502 u110 110),(R (R Z4905 u84 84) u90 90),(R Z5397 u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5542 u106 106) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1703 65),Z6468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2939 57),(R Z5068 u84 84)⟩,⟨⟨Z657,Z5656,Z657,Z657⟩,⟨(R Z1922 u69 69),(R Z7240 u24 24),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3319,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨(R Z1044 u23 23),(R Z5781 u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u76 Z2286 76),Z3644,Z5305⟩,⟨⟨Z1390,Z6116,Z1390,Z1390⟩,(R (R Z2585 u54 54) u58 58),(R Z4941 u90 90),Z5429⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5436,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z1430 76),Z6168,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2610 u116 116),(R Z4950 u90 90)⟩,⟨⟨(R u1 Z392 1),(R Z5547 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1726,(R (R Z6494 u24 24) u28 28),Z1726,Z1726⟩,(R u121 Z2951 121),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z683,(R Z5664 u106 106),Z683,Z683⟩,⟨(R u46 Z1939 46),Z7258,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3335,(R (R Z5161 u84 84) u107 107)⟩,⟨⟨Z1054,(R Z5796 u107 107),Z1054,Z1054⟩,(R u46 Z2296 46),Z3670,(R (R Z5317 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5459,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1530 126),Z6236,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2663 u116 116),Z4972⟩,⟨⟨Z493,Z5582,Z493,Z493⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6532 u24 24),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z3018,(R Z5097 u84 84)⟩,⟨⟨Z774,Z5689,Z774,Z774⟩,⟨(R u7 Z1990 7),(R Z7704 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3422,(R Z5201 u90 90)⟩,⟨⟨Z1119,Z5830,Z1119,Z1119⟩,(R u62 (R u46 Z2362 46) 62),Z3827,(R Z5350 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1590 87),Z6316,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u52 Z2686 52),Z5000⟩,⟨⟨(R u76 Z588 76),(R Z5609 u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1845,Z6652,Z1845,Z1845⟩,(R Z3119 u116 116),(R (R Z5118 u84 84) u107 107)⟩,⟨⟨Z866,Z5725,Z866,Z866⟩,⟨(R u57 Z2095 57),Z7822,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3521,(R Z5248 u106 106)⟩,⟨⟨(R u87 Z1177 87),(R Z5988 u24 24),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u46 Z2456 46),Z3880,(R (R Z5376 u90 90) u106 106)⟩⟩,⟨⟨⟨Z290,Z5519,Z290,Z290⟩,⟨Z1659,(R Z6406 u24 24),Z1659,Z1659⟩,(R u126 Z2818 126),Z5034⟩,⟨⟨Z631,Z5632,Z631,Z631⟩,⟨Z1888,Z6865,Z1888,Z1888⟩,(R u126 (R Z3210 u110 110) 126),(R (R Z5139 u84 84) u107 107)⟩,⟨⟨(R Z942 u23 23),(R Z5762 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,Z2245,Z3594,(R Z5278 u107 107)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6046,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u57 Z2512 57),(R (R Z4911 u84 84) u106 106),(R Z5408 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1461,Z6180,Z1461,Z1461⟩,(R u52 Z2619 52),Z4955⟩,⟨⟨(R u65 Z421 65),(R Z5555 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1750,(R Z6502 u24 24),Z1750,Z1750⟩,(R u121 Z2955 121),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R Z702 u110 110),(R Z5668 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1960,Z7298,Z1960,Z1960⟩,Z3353,(R Z5168 u84 84)⟩,⟨⟨(R Z1074 u69 69),(R Z5802 u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2310,Z3732,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5467 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u126 Z1542 126),(R Z6252 u24 24),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u52 Z2670 52),(R Z4981 u106 106)⟩,⟨⟨(R u76 Z522 76),Z5590,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u52 Z1821 52),Z6572,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u63 (R u57 Z3030 57) 63),(R Z5103 u84 84)⟩,⟨⟨(R u76 Z797 76),Z5696,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1996 7),(R Z7718 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3430,Z5215⟩,⟨⟨Z1127,Z5843,Z1127,Z1127⟩,(R u62 (R u46 Z2368 46) 62),Z3835,(R Z5355 u90 90)⟩⟩,⟨⟨⟨Z164,Z5495,Z164,Z164⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6336,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2741 u54 54) u61 61),Z5010⟩,⟨⟨(R u76 Z592 76),(R Z5613 u106 106),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1851,Z6680,Z1851,Z1851⟩,(R u126 (R u121 Z3155 121) 126),(R Z5122 u84 84)⟩,⟨⟨Z882,Z5734,Z882,Z882⟩,(R u46 Z2141 46),Z3531,Z5256⟩,⟨⟨(R u57 Z1239 57),Z6000,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u46 Z2465 46),Z3884,(R (R Z5383 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5525,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u65 Z1689 65),Z6428,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 (R u56 Z2827 56) 63),Z5040⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5641,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1902,(R Z7042 u24 24),Z1902,Z1902⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5143 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5768 u106 106),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2253,Z3615,Z5287⟩,⟨⟨(R Z1364 u28 28),Z6068,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2541 121),(R Z4915 u84 84),Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6192 u24 24),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2651,Z4961⟩,⟨⟨(R u65 Z430 65),Z5564,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1762 u106 106),(R Z6510 u24 24),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2959 121),(R Z5088 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5674 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1972 u110 110),(R Z7521 u24 24),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3373,(R Z5174 u84 84)⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5812 u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,(R Z2344 u110 110),Z3780,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5474 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1554,Z6272,Z1554,Z1554⟩,(R u56 (R u52 Z2677 52) 56),Z4986⟩,⟨⟨(R u76 Z575 76),Z5596,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1825,Z6588,Z1825,Z1825⟩,(R u121 Z3048 121),(R Z5108 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5709 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2052,(R Z7729 u24 24),Z2052,Z2052⟩,Z3469,(R Z5225 u106 106)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5858,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u63 Z2407 63),Z3858,(R Z5359 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5509,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1639,(R Z6358 u24 24),Z1639,Z1639⟩,Z2767,(R Z5016 u106 106)⟩,⟨⟨(R u76 Z596 76),(R Z5620 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1862,(R Z6737 u24 24),Z1862,Z1862⟩,(R u126 Z3197 126),(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5745,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2194,Z3566,(R (R Z5268 u106 106) u107 107)⟩,⟨⟨(R u121 Z1276 121),Z6012,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2489,(R Z4477 u107 107),(R Z5390 u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5532 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1698 65),(R Z6452 u24 24),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2872 u103 103) u120 120) u127 127),Z5052⟩,⟨⟨Z653,(R Z5653 u106 106),Z653,Z653⟩,⟨(R (R Z1919 u69 69) u103 103),Z7173,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 Z3306 126),(R (R Z5150 u84 84) u106 106)⟩,⟨⟨(R u52 Z986 52),(R Z5775 u106 106),(R u52 Z986 52),(R u52 Z986 52)⟩,(R Z2264 u12 12),Z3620,Z5293⟩,⟨⟨Z1376,Z6100,Z1376,Z1376⟩,(R u121 Z2551 121),Z4929,Z5425⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5450,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1496,Z6212,Z1496,Z1496⟩,Z2659,Z4967⟩,⟨⟨Z459,Z5570,Z459,Z459⟩,⟨Z1788,(R Z6518 u24 24),Z1788,Z1788⟩,(R u121 Z2963 121),(R (R Z5092 u84 84) u106 106)⟩,⟨⟨(R u7 Z720 7),Z5681,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1981 7),(R (R Z7692 u24 24) u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,(R Z5183 u84 84)⟩,⟨⟨Z1107,Z5821,Z1107,Z1107⟩,(R u62 (R u46 Z2354 46) 62),Z3806,(R Z5345 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5481,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u63 Z1569 63),Z6296,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u52 Z2681 52),(R Z4992 u106 106)⟩,⟨⟨(R u76 Z582 76),Z5601,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1833,Z6620,Z1833,Z1833⟩,(R u52 Z3079 52),(R Z5113 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5713 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7791,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3501,(R Z5238 u107 107)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5972,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3864,(R Z5371 u90 90)⟩⟩,⟨⟨⟨Z247,Z5514,Z247,Z247⟩,⟨Z1655,Z6380,Z1655,Z1655⟩,(R u126 Z2806 126),(R Z5027 u107 107)⟩,⟨⟨Z609,Z5626,Z609,Z609⟩,⟨(R Z1869 u116 116),Z6856,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u126 Z3203 126),(R Z5132 u84 84)⟩,⟨⟨Z919,(R (R Z5755 u106 106) u107 107),Z919,Z919⟩,Z2213,Z3575,(R Z5272 u106 106)⟩,⟨⟨(R Z1282 u90 90),Z6028,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2503 u110 110),(R Z4906 u84 84),(R Z5399 u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5543 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1704 65),Z6472,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2941 57),(R Z5071 u84 84)⟩,⟨⟨(R u46 Z661 46),Z5657,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7241 u24 24),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3322,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨(R Z1046 u23 23),(R Z5784 u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u76 Z2287 76),Z3645,Z5308⟩,⟨⟨Z1391,(R Z6126 u24 24),Z1391,Z1391⟩,Z2596,(R (R Z4942 u90 90) u106 106),Z5431⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19939 ok19939)
