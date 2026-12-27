import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695634010119) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 112162668904506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 1117019159478976602) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 138003608223832) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 837753097467166744) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 837764094731173932) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 1130488178797658132) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130743) (lf 7453250294686092181516) (lf 16712130743) (lf 16712130743))) (node (node (lf 1466515) (lf 13422362652) (lf 1466515) (lf 1466515)) (node (lf 136902151184537) (lf 8412553067204515938358) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827015) (lf 1130496975964553252) (lf 1827015) (lf 1827015)) (node (lf 3326223) (lf 855785095008075808) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 1035937872303685660) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602263833815416992) (lf 7822338327135587500096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789635) (lf 134701986283568) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 122058139484248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 12214951990) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614661) (lf 1130496974085505032) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726117) (lf 6493992579054663139336) (lf 15906726117) (lf 15906726117))) (node (node (lf 385035) (lf 7379472332187444281368) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1026915279752085548) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 134700107235348) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 1071944682176774164) (lf 2105595) (lf 2105595))) (node (node (lf 954846693886673028) (lf 954857684640038940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 8412634131997808754742) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987383320) (lf 1103475378334548006) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 116556688949276) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1026926276613275712) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 138003608961118) (lf 125909316706469) (lf 125909316706469)) (lf 3342675))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 14228111444) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 137997836812296) (lf 1663051) (lf 1663051)) (node (lf 24696913968) (lf 855758701897170952) (lf 24696913968) (lf 24696913968))) (node (node (lf 1695919) (lf 7822239225953552613400) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 900825483422728244) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 1130514567479771162) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248821441) (lf 936849887495585812) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233365) (lf 837769590141796380) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216672799) (lf 1053942376819408950) (lf 69823216672799) (lf 69823216672799)) (node (lf 696349) (lf 134701315194918) (lf 696349) (lf 696349)) (node (lf 3178801) (lf 909828290939273254) (lf 3178801) (lf 3178801))) (node (node (lf 87045020344130017658339344) (lf 102266124582956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377215173) (lf 8486511190180933402696) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777095) (lf 1130514570298343492) (lf 131407277777095) (lf 131407277777095)) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 918844280247222279) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 15436071014) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1130500272888872972) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 7305577262904345001996) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 8265096191712208519192) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759832092722) (lf 1008922871206674484) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1744981) (lf 1130511269347491872) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 765696604954247194) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 1053944574500093980) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926223028272) (lf 8633995063081749282874) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 138000118513706) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440955) (lf 130854233178160) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 737332) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1026937269984641108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841)) (lf 3473785)))) (node (node (node (node (lf 548869) (lf 9328558108) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 112163071557696) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745223) (lf 1053968765098475622) (lf 57730333745223) (lf 57730333745223)) (node (lf 199018786078794) (lf 1103509466953613406) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 81000833945388945089052676) (lf 83568923738136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 864785692495446060) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 1103473178103300116) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039929) (lf 936849886958714892) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 15033171996) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 864791190053584950) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 8191210140623480274976) (lf 3277077) (lf 3277077))) (node (node (lf 2214830101) (lf 954875276826345500) (lf 2214830101) (lf 2214830101)) (node (lf 5570601027) (lf 8412670166292385923136) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 134706147754032) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 909831584239665214) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 13690830855) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 123158993305676) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455614601) (lf 138001058430984) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 828759097586614280) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 774702707247513624) (lf 647199) (lf 647199)) (node (lf 4362477615) (lf 837769590141796404) (lf 4362477615) (lf 4362477615)) (node (lf 16040714439) (lf 134706147524628) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 738671708655091732) (lf 2105581) (lf 2105581))) (node (node (lf 116558434312324) (lf 94566456066076) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224218816401005428890) (lf 9150539923744552026166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 134702523793446) (lf 6107586635) (lf 6107586635)) (node (lf 3309861) (lf 909828290805055524) (lf 3309861) (lf 3309861))) (node (node (lf 14966579355) (lf 128649974726684) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 918844281186779208) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 1130511271360757822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227993))) (node (node (node (lf 13221568645) (lf 900819985864507399) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 15704342618) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979607107) (lf 134706147426312) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 936823495189987336) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 7084387477402337886232) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 1116998268757737524) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 1103509462390210586) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 855765298966937620) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 954863182198259740) (lf 10805780629) (lf 10805780629)) (node (lf 106115691405487) (lf 7822284280641524072506) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451407) (lf 138004682555430) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 1044936279760633894) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954585) (lf 11543461932) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 9150611991234194735176) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 138001863344196) (lf 131407143526599) (lf 131407143526599)) (lf 3457387))) (node (node (node (lf 83572548509828) (lf 116557561413716) (lf 83572548509828) (lf 83572548509828)) (node (lf 103915460059277) (lf 864785690750517292) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 1103490769752735756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 954846692342661144) (lf 11879587985) (lf 11879587985)) (node (lf 12819308727) (lf 123151745499188) (lf 12819308727) (lf 12819308727)) (node (lf 48933972254741) (lf 1103496268653133856) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 936849887898239002) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 918839882200645660) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 8634031091878768312378) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709957996704) (lf 138004682588202) (lf 123709957996704) (lf 123709957996704)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 15704342580) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 116556688998484) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121032807) (lf 1130517869235929162) (lf 8121032807) (lf 8121032807)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 116557561364508) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 125357211287616) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 1103466580228128776) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 5460866824533992112136) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 83571339657240) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 7822320301741961707564) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 1130500273425743892) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 828747003763834900) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 29139004497941) (lf 16643981340) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 864791192469504054) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 1130514568150859812) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 909815091565248544) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 1053954470104891420) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1008911876090445888) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 134703329247300) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 1071978769856315454) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 1138778) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 136353133035596) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595131529) (lf 1130511267736879112) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877774) (lf 7674638242969750470664) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302673) (lf 954846689523826712) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 100064014286900) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523156041) (lf 1130494776270176282) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941693) (lf 828755799856988180) (lf 1941693) (lf 1941693))) (node (node (lf 1499289) (lf 109955995041820) (lf 1499289) (lf 1499289)) (node (lf 12953559213) (lf 1053942375477100598) (lf 12953559213) (lf 12953559213)) (node (lf 794715) (lf 1103489671985922086) (lf 794715) (lf 794715)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 1117015860944044060) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 8265096218100487585864) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041038983332) (lf 134702925807678) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293535))) (node (node (node (lf 11074183301) (lf 918836587893719098) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 126458870415456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 113813212455107) (lf 1130488178260787212) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 837753102030815256) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1008916274136809524) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1103473178908606496) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 909808494495481876) (lf 3293443) (lf 3293443))) (node (node (lf 12416458905) (lf 1116992771199516700) (lf 12416458905) (lf 12416458905)) (node (lf 7084410014100092207262) (lf 8633941019886220738618) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 1130507971483648042) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 1044936280029069354) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454609) (lf 128654404042796) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 8265096220299510841420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 138004682801220) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 109961364504713) (lf 136348770959450) (lf 109961364504713) (lf 109961364504713)) (node (lf 103915728511117) (lf 6863008545114027376684) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 1103496267310956556) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007253) (lf 7010456379322219577356) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1008889887871205400) (lf 1204243) (lf 1204243)) (node (lf 12282388647) (lf 8456454196) (lf 12282388647) (lf 12282388647)) (node (lf 134154714497220) (lf 1103503965234642976) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195149) (lf 891797394520850458) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 1053947873035026460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 102263037837370) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 107764488273988) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 105565330604086) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 8486529211176512684116) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 134706147967050) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 9329164316) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 13422510152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 1103472077786349576) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234498218) (lf 7010429355525432049672) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 918828891648401546) (lf 10201284632) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226795) (lf 954857685043019820) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 1103489670777962516) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521933496) (lf 6272613642368306118676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980732527781374738436) (lf 837764092583575580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 8633977046484216512566) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769369) (lf 1130525563267301412) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326235) (lf 7010528450110397169700) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 1008922871206674460) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 1116998268757950528) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 134704134553680) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 1044943972181147718) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 125358553464916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560226109437932765320) (lf 1130514566271811592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407076245678) (lf 891813890416492552) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 83571339853848) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 102260621656116) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 138001058578458) (lf 114912858317001) (lf 114912858317001)) (node (lf 1720444884563509310) (lf 855785094202769428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1499295) (lf 123151745187868) (lf 1499295) (lf 1499295)) (node (lf 69823350956091) (lf 8634103147273783115830) (lf 69823350956091) (lf 69823350956091)) (node (lf 794709) (lf 1103492970520854566) (lf 794709) (lf 794709)) (node (lf 3195179) (lf 8560081975002093977638) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732825) (lf 1117019159478976540) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 1008916274136957000) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238713586335782) (lf 1130531062570352702) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3424613))) (node (node (node (lf 319495) (lf 1116994971498381370) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053955576194228362) (lf 1130494775330652172) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 8265042148516679974936) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 954875276826345524) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916739) (lf 1130500274231050272) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 7010483408616565243930) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 918836583665713180) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144030826654) (lf 8486403096093294919738) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 1130512369530224682) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 891813893100847152) (lf 3424567) (lf 3424567))) (node (node (lf 8265006124671624741008) (lf 12482723892) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167501956) (lf 112158642487372) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8781695141208057757862) (lf 134703462678598) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375481))) (node (node (node (lf 614411) (lf 1117021359777448042) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 819749698637578284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 1130525561656688652) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800679) (lf 720652912099065868) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 426012) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 7379535399074901999670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005383) (lf 138004682506272) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535))) (node (node (lf 837756402512576650) (lf 954873077803057180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9445602264933595545776) (lf 1116994970625966138) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778806307) (lf 1103492971191943216) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 130855172767814) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1053965465221333082) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1103509466014089296) (lf 136904835899593) (lf 136904835899593)) (lf 83572212072472))))) (node (node (node (node (node (lf 90117) (lf 954846693215076376) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 136347898544218) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093896) (lf 134705744511064) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 864774695634042904) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8633913990591875072044) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 1130491477332590612) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023655) (lf 828759097855049740) (lf 2023655) (lf 2023655))) (node (node (lf 1728659) (lf 13690830876) (lf 1728659) (lf 1728659)) (node (lf 105565532897432) (lf 9150422830154240180278) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023647) (lf 1103478676735262756) (lf 2023647) (lf 2023647)) (node (lf 3178773) (lf 101165807894560) (lf 3178773) (lf 3178773))) (node (node (lf 1946378261) (lf 1053952271081603100) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 918839883140268096) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 138000521166896) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 127555697705048) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 12483387450) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 13422805064) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 1103478674856214536) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 6494001586253917896712) (lf 15906726093) (lf 15906726093))) (node (node (lf 253959) (lf 7822194189957278826520) (lf 253959) (lf 253959)) (node (lf 8781505959783715651750) (lf 1053936877918961708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 1130525562193559572) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 6272631656766815633428) (lf 2056429) (lf 2056429))) (node (node (lf 116558434312338) (lf 94564040146972) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224227824150620029098) (lf 954863182601158710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297449857048) (lf 1130496976098770982) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277089) (lf 7674638258362913259556) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 123151745499164) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 8634112159970596012096) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 134705745166440) (lf 130307766132933) (lf 130307766132933)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 116557561364532) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 15033172058) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 1103503963624030216) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947))) (node (node (lf 927837191354318986) (lf 8412535036313332006936) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959857203) (lf 954868679756480564) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 1130517866014703642) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303889002688) (lf 101165002588180) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 48929945329673) (lf 864791188308672540) (lf 48929945329673) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 1116992771602710582) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 630813) (lf 1130525563401519142) (lf 630813) (lf 630813)) (node (lf 3211569) (lf 936849888703545382) (lf 3211569) (lf 3211569))) (node (node (lf 87046200935750735069642768) (lf 105564659515436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111478853765) (lf 8634085142770878251080) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777063) (lf 1103496271069052996) (lf 131407277777063) (lf 131407277777063)) (lf 3457383))) (node (node (node (lf 9740205143286557491204) (lf 112159514902604) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 136355146301546) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436448843) (lf 134702523580428) (lf 5436448843) (lf 5436448843)) (node (lf 2056371) (lf 7453151215494289850380) (lf 2056371) (lf 2056371))) (node (node (lf 10805715081) (lf 8412670144302153367576) (lf 10805715081) (lf 10805715081)) (node (lf 1396180759362289702) (lf 1026937269984591924) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 5704933445) (lf 1103490771094913056) (lf 5704933445) (lf 5704933445)) (node (lf 3178761) (lf 7010555466210603302938) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 1116994970222805020) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223028256) (lf 918836587021303866) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 1130525563669954602) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 7453340386469849055280) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 15033172020) (lf 3422904355) (lf 3422904355)) (node (lf 12027736542807803314182) (lf 1035944469373599828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274597) (lf 134706147934278) (lf 7047274597) (lf 7047274597)) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 100064886702108) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 116561118134336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1103458883646619656) (lf 48933166964745) (lf 48933166964745)) (node (lf 199018786078762) (lf 138004683014238) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 81000834017446539126980612) (lf 1026904284635299864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (node (lf 1693419988264484952) (lf 101164465717260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15944596496403) (lf 15301640220) (lf 15944596496403) (lf 15944596496403)) (node (lf 136352328261784) (lf 8265006136212335362102) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326229) (lf 1071961175656742944) (lf 3326229) (lf 3326229))) (node (node (lf 1946329101) (lf 112156226453532) (lf 1946329101) (lf 1946329101)) (node (lf 5033746499) (lf 8634031095177303195712) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 138004682637360) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 936853182003937342) (lf 3342663) (lf 3342663)))) (node (node (node (lf 873787397950750852) (lf 13690830859) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052433063) (lf 125358016593996) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595147913) (lf 1103486371437723656) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 7010555456314998652936) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 819738698689445912) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 864791188308672564) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 138004682407956) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 6494001592850987663380) (lf 2105533) (lf 2105533))) (node (node (lf 12282175635) (lf 100059182432284) (lf 12282175635) (lf 12282175635)) (node (lf 9224227823600260169882) (lf 954863185017077814) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107521051) (lf 138001058676774) (lf 6107521051) (lf 6107521051)) (node (lf 3162407) (lf 101166076330020) (lf 3162407) (lf 3162407))) (node (node (lf 1564831) (lf 136347495645212) (lf 1564831) (lf 1564831)) (node (lf 97926090784102505085681668) (lf 8265060189303468556360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 1130512370872401982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277145))) (node (node (node (lf 10000375941) (lf 900819985864507403) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 16643981402) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 138004682309640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 8560226073697495678984) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 7822257240352062128152) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 105561572507700) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 1130531060154433562) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 882786896731209748) (lf 3227907) (lf 3227907))) (node (node (lf 10268876937) (lf 100061598367772) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405471) (lf 864793389076840506) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451359) (lf 1103478677137915946) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375413) (lf 130854233096230) (lf 3375413) (lf 3375413))) (node (node (lf 106113677861009) (lf 123156845821996) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840311429) (lf 9150620998433449492552) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 1130525565414785092) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 900803498022609028) (lf 123154631229530) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511141) (lf 94564040212524) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448837) (lf 1130512367516958732) (lf 5436448837) (lf 5436448837)) (node (lf 9224480056518695862450) (lf 8559955859918876213260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 83571340165144) (lf 14027071633) (lf 14027071633)) (node (lf 12416639143) (lf 125351037190196) (lf 12416639143) (lf 12416639143)) (node (lf 5704818709) (lf 1130517866417356832) (lf 5704818709) (lf 5704818709)) (node (lf 3293449) (lf 101165405241370) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 954868679756480540) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691323553) (lf 954865384040333370) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668512) (lf 134702523875376) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375425) (lf 936853188446388286) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 16643981364) (lf 15235063971) (lf 15235063971)) (node (lf 13490512067) (lf 8412724220483030745172) (lf 13490512067) (lf 13490512067)) (node (lf 7047274569) (lf 138002265997386) (lf 7047274569) (lf 7047274569)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 9328869404) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 12885934144) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1130488177992351752) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 630578720528236552) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 774698310208405636) (lf 94568200896536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 8265042159511796252716) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 134702523645972) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284712) (lf 7010456383720266088468) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46731190542357) (lf 1032220) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371814629418) (lf 7527172402059630149686) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865689) (lf 1103496268921569316) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 6494001601647080685604) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 1117004865827602460) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1026926274868363328) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 134703463465030) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 1071984267414536254) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 15033171975) (lf 2483101701) (lf 2483101701)) (node (lf 32438747488291) (lf 13691240524) (lf 32438747488291) (lf 32438747488291)) (node (lf 128107132035209) (lf 1103490769484300296) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407344877742) (lf 792708307113869320) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1433745) (lf 83568923934744) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 864793387331960884) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465225) (lf 1130496975293464602) (lf 5436465225) (lf 5436465225)) (node (lf 1153058959936815292) (lf 765693306419363860) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12282224787) (lf 112155286732828) (lf 12282224787) (lf 12282224787)) (node (lf 105565801365676) (lf 1116992771199811638) (lf 105565801365676) (lf 105565801365676)) (node (lf 745557) (lf 1130511269750145062) (lf 745557) (lf 745557)) (node (lf 3309863) (lf 7231916401692590342182) (lf 3309863) (lf 3309863))) (node (node (lf 18144022470681) (lf 1053967664244621340) (lf 18144022470681) (lf 18144022470681)) (node (lf 112713432342723) (lf 8412670170690432434248) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 138001460691006) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 102263910252602) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 128657893703776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 1130491476795719692) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 7822284261949826400280) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 1026930672914726964) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1130494776672829472) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163))) (node (node (lf 12416393353) (lf 100064014286876) (lf 12416393353) (lf 12416393353)) (node (lf 864796144299327662) (lf 9150449853951027707962) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123160269275294) (lf 1103489672254357546) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 855777393594843178) (lf 3522869) (lf 3522869))) (node (node (lf 864779649745617040) (lf 136350985551916) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 8412670172889455689804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 1130514570432561222) (lf 131407143297191) (lf 131407143297191)) (lf 3359091))) (node (node (node (lf 106507) (lf 9329164378) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 7084369473998944649260) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1130517865075179532) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 693631314334793740) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 8486529178191163850776) (lf 1812111379) (lf 1812111379)) (node (lf 12819292327) (lf 1117015860944044084) (lf 12819292327) (lf 12819292327)) (node (lf 134154714497172) (lf 1130525562998865952) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244301) (lf 909811793030365210) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 1008908579568877626) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 1130511270421233712) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 936857586492899398) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 112162400469046) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 1026937271729553492) (lf 15503777987) (lf 15503777987)) (node (lf 8121032777) (lf 138004682850378) (lf 8121032777) (lf 8121032777)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 123158724870216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 1130493675550572552) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 666607517547266056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 125354526933016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452267) (lf 8265096202707324796972) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 1103490770289606676) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410180968632) (lf 828750302298767380) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 117108257235091) (lf 864785690750451740) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 900819989488533558) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426767385) (lf 1103509463061299236) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391773) (lf 828759099465662500) (lf 3391773) (lf 3391773))) (node (node (lf 6375858207) (lf 1026937269984591900) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 105561572720704) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 138002669437008) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260753) (lf 1044949469739286608) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630618117) (lf 16644137080) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 126458065109076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044945627757707400) (lf 1103496267042521096) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1076488969238724782) (lf 936849886690279432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695883) (lf 6863008534118911098904) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 1026922976333217844) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573321) (lf 1130507970409906202) (lf 123709085573321) (lf 123709085573321)) (node (lf 210015244501054) (lf 882806691967041556) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 100066162573458) (lf 125351036878876) (lf 100066162573458) (lf 100066162573458)) (node (lf 69823350956087) (lf 1026920779055136822) (lf 69823350956087) (lf 69823350956087)) (node (lf 794701) (lf 1130514568285077542) (lf 794701) (lf 794701)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732817) (lf 136347898544156) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182403) (lf 1026930672914874440) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 138004682752062) (lf 131407277777123) (lf 131407277777123)) (lf 3457381))) (node (node (node (lf 581639) (lf 900825483422728199) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 136354743648356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 1103475376589717516) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2023635) (lf 828743704692031500) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 9150485864056349065240) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 112156226453556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 134702523744288) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 720660608680460314) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349897) (lf 954865381221548060) (lf 101715631349897) (lf 101715631349897)) (node (lf 860289795624386718) (lf 900822188511789114) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 1130514568553513002) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 936849889374634032) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 12885426228) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 138001997561926) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408249))) (node (node (node (lf 1155211) (lf 10200776728) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 7084387488397454164012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1103509461450686476) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 7010501415318493364236) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 12214255644) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 7822257256844736544822) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 1103473179177041956) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 765699903489130528) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 109957203165212) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 900825484630753344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 936859785516154954) (lf 3227973) (lf 3227973))) (node (node (lf 55528894275619) (lf 125356540198966) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 1117015860944044122) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 134706148016208) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10200743947))))) (node (node (node (node (node (lf 155653) (lf 229387) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 12482986042) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 9150621013826612281444) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080077512) (lf 16443621464) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 42334217805837) (lf 918817891967795224) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 837764097147093036) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 1103472078591655956) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577781943) (lf 7010555458514021908492) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 14227767324) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 7379562420672666271798) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023623) (lf 1130500274499485732) (lf 2023623) (lf 2023623)) (node (lf 3195157) (lf 7674701306558673305632) (lf 3195157) (lf 3195157))) (node (node (lf 1946378253) (lf 1117002666804314140) (lf 1946378253) (lf 1946378253)) (node (lf 4765294659) (lf 8265060184905422045248) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1130525564072607792) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 882809986475393086) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 12886040640) (lf 1335443) (lf 1335443)) (node (lf 100067236438178) (lf 116561923440716) (lf 100067236438178) (lf 100067236438178)) (node (lf 110514274869385) (lf 1130500272620437512) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 828753600028393480) (lf 15906726061) (lf 15906726061))) (node (node (lf 385031) (lf 8264916047727113371672) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 94566456442924) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1103509461987557396) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 6493992585651732906004) (lf 2056381) (lf 2056381))) (node (node (lf 954846693886673028) (lf 1053936877918584860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 8412670160794827784246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087627) (lf 1103478676869480486) (lf 6376087627) (lf 6376087627)) (node (lf 3195173) (lf 8560081973902582349860) (lf 3195173) (lf 3195173))) (node (node (lf 1302683) (lf 125351037190172) (lf 1302683) (lf 1302683)) (node (lf 55530505183301) (lf 1116998269160849472) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 16443621560) (lf 128108474179749) (lf 128108474179749)) (lf 3178841))) (node (node (node (lf 10000343173) (lf 9328869428) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 15301640282) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 1130525561388253192) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 891787498916200456) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 8633895965198249279512) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 105559156588596) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 137999044771866) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 1044936278552674324) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 900819985864507420) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251527134608856825886) (lf 7379562422871689527354) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1826911) (lf 1103509463195516966) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 101166210547750) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919820304) (lf 112161729380396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 9150593976835685220424) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805324288199) (lf 1130517868833275972) (lf 135805324288199) (lf 135805324288199)) (lf 3391851))) (node (node (node (lf 9740205143287027277830) (lf 1117004867103031372) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460059301) (lf 819749693805723692) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 138001058463756) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 8634031073187070640152) (lf 11879456905) (lf 11879456905)) (node (lf 12416639155) (lf 1117009263874179124) (lf 12416639155) (lf 12416639155)) (node (lf 5973385285) (lf 1130512368859136032) (lf 5973385285) (lf 5973385285)) (node (lf 3211529) (lf 792718202718519322) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 102263037575196) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926222913568) (lf 954865381624414266) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345375905) (lf 1103509463463952426) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277119) (lf 8191210149419573297200) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 15301640244) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 1053958868151517268) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755045) (lf 138004682817606) (lf 66527500755045) (lf 66527500755045)) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 105557411463175) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 12885639232) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630361895557480490) (lf 134706148212840) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017453136398098442) (lf 1053925882802176024) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 864785694911365164) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 1130496974890811412) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 855760900920426508) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29139004465171) (lf 15435874332) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 8412580088802280210486) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 1103490771363348516) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490073) (lf 882793493800976416) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 1008918473160097820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 134702926594110) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 8191291221909447508030) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 13691347020) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 126457528238156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035269) (lf 1130507969201946632) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411994831) (lf 7231916385199915925512) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 837753097467363352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 954863182198259764) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297862) (lf 1130491477735243802) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007277) (lf 828753600833699860) (lf 2007277) (lf 2007277))) (node (node (lf 1253523) (lf 102258474123292) (lf 1253523) (lf 1253523)) (node (lf 12953559227) (lf 1008906378532306998) (lf 12953559227) (lf 12953559227)) (node (lf 52232909905995) (lf 1103486373450989606) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211559) (lf 1044936279626416164) (lf 3211559) (lf 3211559))) (node (node (lf 1826975) (lf 8456454172) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 8633995070778330677320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1130514569895690302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342681))) (node (node (node (lf 11074117765) (lf 100064886997046) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1032282) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 1103463281961631756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 1044909887320686600) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 837753099614896152) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 918844280247222324) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322158224) (lf 138004682457114) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3252619) (lf 891794095985967124) (lf 3252619) (lf 3252619))) (node (node (lf 12416393365) (lf 1026920777309929500) (lf 12416393365) (lf 12416393365)) (node (lf 106115691372719) (lf 8265006138411358617658) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 1130500274902138922) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391797) (lf 7010555475006696325162) (lf 3391797) (lf 3391797))) (node (node (lf 123705863905425) (lf 125355869110316) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 1053952272424058952) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 1103509465208782916) (lf 127008828350631) (lf 127008828350631)) (lf 3408241))) (node (node (node (lf 109960827576452) (lf 125353654517850) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390243469) (lf 1116987273641361452) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1103492968776024076) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 1071938084570038284) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 8412724187497681911832) (lf 14027202705) (lf 14027202705)) (node (lf 16577405111) (lf 126450683035700) (lf 16577405111) (lf 16577405111)) (node (lf 12544182333624451366932) (lf 134700912541728) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 855768597501820954) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 105559156588572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 1008908577555562554) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564843680) (lf 138001058758704) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 104465953390654) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 1032244) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 9150593983432754987092) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 1130525565817438282) (lf 8121032805) (lf 8121032805)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 112163608428616) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 1103469878763061256) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 6493920521460625080328) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918813498284261508) (lf 10200973336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468655) (lf 8633977040986658373676) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 138001058529300) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360888) (lf 693635712381304852) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801155093) (lf 94561490010140) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814629402) (lf 900819987072614454) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 1130517866685792292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 112158642372636) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1035933474257322048) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 138001998348358) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178833) (lf 936857580050448454) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 15033524320) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 14227816532) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044949476249747652) (lf 1130512367248523272) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1076488969238724782) (lf 8560081958509419560968) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695889) (lf 1026904284635496472) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 900822184887795764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448841) (lf 1130500273828397082) (lf 5436448841) (lf 5436448841)) (node (lf 210015244697694) (lf 828759098391920660) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1302675) (lf 116553870114844) (lf 1302675) (lf 1302675)) (node (lf 1564735) (lf 100064014581814) (lf 1564735) (lf 1564735)) (node (lf 745549) (lf 1103490771497566246) (lf 745549) (lf 745549)) (node (lf 3326247) (lf 7305703377987562766374) (lf 3326247) (lf 3326247))) (node (node (lf 35736342749213) (lf 125352782102556) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853827) (lf 8634031099575349706824) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 1130525565012131902) (lf 57731273252903) (lf 57731273252903)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 1008908577555300359) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 1103472078054785036) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 6124985642184786214924) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 864774699795087384) (lf 3288604689) (lf 3288604689)) (node (lf 837769598262853778) (lf 1117002666804314164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12470404363979179180050) (lf 1130496975696117792) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3326211) (lf 130851816538132) (lf 3326211) (lf 3326211))) (node (node (lf 88520954912905) (lf 864793387331960860) (lf 88520954912905) (lf 88520954912905)) (node (lf 864796144299327646) (lf 864793391492759610) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 1130511270018580522) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 8191210146121038413866) (lf 3359031) (lf 3359031))) (node (node (lf 1008894837821472912) (lf 11543756844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670170696942895236) (lf 954875279644983372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 1103496271203270726) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859))) (node (node (node (lf 221195) (lf 1026943869671735392) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 7822239236948668891180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 134699570364428) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 6272613637970259607564) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 8634112137980363456536) (lf 5570207763) (lf 5570207763)) (node (lf 16577454263) (lf 125352782102580) (lf 16577454263) (lf 16577454263)) (node (lf 1098995421161226388) (lf 1103509462792863776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326221) (lf 6493992592248802672672) (lf 3326221) (lf 3326221))) (node (node (lf 86871821664394) (lf 105561572507676) (lf 86871821664394) (lf 86871821664394)) (node (lf 141300197630113) (lf 1026922978078392378) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 1103490772168654896) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 108863999901766) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 116560447045686) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 1053958869493825620) (lf 15503843527) (lf 15503843527)) (node (lf 128108608659657) (lf 1103503968455868496) (lf 128108608659657) (lf 128108608659657)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 125357748158536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 1103473177297993736) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224435015574619766954) (lf 828750301493461000) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253969) (lf 126454038577176) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 1103496267847827476) (lf 14966989007) (lf 14966989007)) (node (lf 2056427) (lf 7010483405318030360596) (lf 2056427) (lf 2056427))) (node (node (lf 117108257235077) (lf 900814488306286620) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276699) (lf 7822338321638029361206) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210304249880) (lf 134706147655716) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178785) (lf 7010555471708161441828) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 1053958868151468060) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1008911878103760960) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 16443179096) (lf 128108474425541) (lf 128108474425541)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 1138814) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 128657088397396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044949476249747592) (lf 1130517864806744072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047094321) (lf 101164197281800) (lf 7047094321) (lf 7047094321))) (node (node (lf 1433759) (lf 7084369463003828371480) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 1116994970222805044) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556937) (lf 1130511268944838682) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018081) (lf 891813891221798932) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 136347495333916) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 8634112154473037873206) (lf 69823216705591) (lf 69823216705591)) (node (lf 794653) (lf 1103496269055787046) (lf 794653) (lf 794653)) (node (lf 3260715) (lf 882806693175001126) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 11543150636) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 1117002666804461640) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643271) (lf 1103490773510832196) (lf 128108608643271) (lf 128108608643271)) (lf 3539301))) (node (node (node (lf 9739988966106397196292) (lf 105562445135936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 15301853284) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053955576127045770) (lf 1130496974353940492) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 918817892907712536) (lf 10805715085) (lf 10805715085)) (node (lf 169328347742228) (lf 112158642372660) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728707) (lf 138001058627616) (lf 1728707) (lf 1728707)) (node (lf 3514795) (lf 738675007189975066) (lf 3514795) (lf 3514795))) (node (node (lf 828750302635262088) (lf 102260621656092) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581121) (lf 918836584605384762) (lf 1581121) (lf 1581121)) (node (lf 6510288929) (lf 1130517867088445482) (lf 6510288929) (lf 6510288929)) (node (lf 3359035) (lf 101166881636400) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 13690830900) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 9150621000632472748108) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 1130525565549002822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633))) (node (node (node (lf 1269899) (lf 83566373601304) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 7379535393577343860780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 134706147459084) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 12482723868) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 837769592289312822) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728711) (lf 1130494776941264932) (lf 1728711) (lf 1728711)) (node (lf 3260687) (lf 792721501253402656) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 1008916274136809500) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 8633977051981774651456) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023779) (lf 1103496269726875696) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 111063023157322) (lf 3260741) (lf 3260741))) (node (node (lf 29140078338053) (lf 12214845494) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964805) (lf 123153758814298) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 138004682899536) (lf 136355080093924) (lf 136355080093924)) (lf 10201686040))))) (node (node (node (node (node (lf 286725) (lf 1138716) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 12483280954) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 1053967665586847844) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 16846274648) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 954846689523630104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 7822284272944942678060) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 1130493676355878932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023607) (lf 855785093665898508) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 737308) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 7822284278442500816950) (lf 136351858475160) (lf 136351858475160)) (node (lf 135254830104774) (lf 134702523777060) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227925) (lf 855771896036704288) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 109959619084316) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 954868680159297600) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1103509463866605616) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 891817185730150462) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 13422911560) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 13690945612) (lf 126455515504802) (lf 126455515504802)) (node (lf 128107132035271) (lf 134702523547656) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676941) (lf 765686709349597192) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 9150359763266782461976) (lf 385055) (lf 385055)) (node (lf 35737416622125) (lf 9150593961442522431532) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 1130531059751780372) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 828752501322055700) (lf 2105589) (lf 2105589))) (node (node (lf 116558232961156) (lf 1116987273641295900) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 8634031089679745056822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087579) (lf 1130500274633703462) (lf 6376087579) (lf 6376087579)) (node (lf 3227941) (lf 855785095276511268) (lf 3227941) (lf 3227941))) (node (node (lf 12819095707) (lf 126450683035676) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 7822338331533634011208) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 16846274744) (lf 130307497435301) (lf 130307497435301)) (lf 3211609))) (node (node (node (lf 11074084997) (lf 837769595577647158) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 15435874394) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979639883) (lf 1103509461182251016) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 8560181037701221892104) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 819738703521300504) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1026926274868150324) (lf 3557187603) (lf 3557187603)) (node (lf 8265082710607389065360) (lf 1130525562596212762) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 130854232948756) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323049492) (lf 918834384642424860) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115691405495) (lf 7527136375461634375738) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 134706147672102) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260721) (lf 999900283486847014) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919787536) (lf 116559775957036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 8486529204579442917448) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 134703328460868) (lf 128108608413863) (lf 128108608413863)) (lf 3441003))) (node (node (node (lf 110511187435657) (lf 116554273030151) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 837764092583641132) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996997) (lf 1130507969470382092) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 666609716570521612) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 9150539907251877609496) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 116556688949300) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385237) (lf 1130514567882424352) (lf 5973385237) (lf 5973385237)) (node (lf 3227913) (lf 855785094605422618) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 900825483422728220) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 8412670162993851039802) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668560) (lf 1130531061228175402) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309887) (lf 8560145030894435418160) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 15435874356) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1117009263874228308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498697) (lf 1103496271471706186) (lf 57731273498697) (lf 57731273498697)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 105562444922908) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 123158187999296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1103463281693196296) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407546245347) (lf 138004683096168) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112711552868493) (lf 1116976278524887064) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 7527172396562072010796) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 1103478675661520916) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 6272586620770541846548) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46731190509587) (lf 15704342556) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576115755) (lf 9150449851752004452406) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426865737) (lf 1103492970386636836) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 891800693055733792) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 1026932871938015260) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 954868682575216704) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 138001461477438) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 999903577189843006) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 737291) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 128656551526476) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1103489669972656136) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994799) (lf 7305703361494888349704) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 864774695634239512) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 100061598367796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 1130493676758532122) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 6494019607249497178132) (lf 2007229) (lf 2007229))) (node (node (lf 1302681) (lf 105557411659804) (lf 1302681) (lf 1302681)) (node (lf 12685107373) (lf 1026920777310224438) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1130507971215212582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 1026943867054456860) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 954873078205808712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1130517868430622782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 864793387331960839) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 125359358771296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 1130484879725854732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 5682263784414951669772) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 9150422813661565763608) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 954873077803057204) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 1103472079396962336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260675) (lf 7674755343157132083220) (lf 3260675) (lf 3260675))) (node (node (lf 10805780617) (lf 1053942375476805660) (lf 10805780617) (lf 10805780617)) (node (lf 105015911309487) (lf 8412580091001303466042) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321423) (lf 138001058709546) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 101166478983210) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454617) (lf 126455380754476) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 954875277229064268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941383) (lf 134706147917892) (lf 135805726941383) (lf 135805726941383)) (lf 3457393))) (node (node (node (lf 109961364447364) (lf 126453166162010) (lf 109961364447364) (lf 109961364447364)) (node (lf 130304007577765) (lf 94566456131628) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1130514566540247052) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 6272586616372495335436) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252833928) (lf 9150593950447406153752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292339) (lf 136347495645236) (lf 12819292339) (lf 12819292339)) (node (lf 117112149942421) (lf 137999447425056) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 1071961175254089754) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 1026926274868150300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 1035930175722438714) (lf 106115557105825) (lf 106115557105825)) (node (lf 140752589553824) (lf 1130507971886301232) (lf 140752589553824) (lf 140752589553824)) (node (lf 3440961) (lf 1044939579503476798) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (node (lf 13893181639) (lf 1008922873220038740) (lf 13893181639) (lf 13893181639)) (node (lf 7047258185) (lf 1103509465611436106) (lf 7047258185) (lf 7047258185)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 136348770959388) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 116561655005256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 1130491476527284232) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234498250) (lf 828743704423596040) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7527046280383705464964) (lf 116558433779736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 918828888023990316) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 1130507970007253012) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 1071941383641841684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801187861) (lf 819749693805658140) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 8412616117599299239990) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287234073) (lf 134701180977188) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293467) (lf 828755800930730020) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 116554273030172) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1053947873035239488) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339044) (lf 138002266783818) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211601) (lf 8560226107782356140102) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 15301959780) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 123159530176596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 1103492968507588616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344681134) (lf 855785093397463048) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1302667) (lf 1116976278525083672) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 954865381221548084) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 134702523695130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 210015244697662) (lf 792714904183635988) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1499283) (lf 6040223772) (lf 1499283) (lf 1499283)) (node (lf 35738356244535) (lf 1008906380545622070) (lf 35738356244535) (lf 35738356244535)) (node (lf 745501) (lf 1130512369261789222) (lf 745501) (lf 745501)) (node (lf 3162411) (lf 7674638259462424887334) (lf 3162411) (lf 3162411))) (node (node (lf 18143888220177) (lf 1053968763756265500) (lf 18143888220177) (lf 18143888220177)) (node (lf 125907571876035) (lf 9150539933640156676168) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238713586335814) (lf 1103509464806129726) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3391845))) (node (node (node (lf 73735) (lf 1053944576715079738) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 15033417824) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 1130493675819008012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056439) (lf 6272559594774731063308) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 7822320290746845429784) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856932) (lf 109959619084340) (lf 169328347856932) (lf 169328347856932)) (node (lf 1745107) (lf 1103478676466827296) (lf 1745107) (lf 1745107)) (node (lf 3350935) (lf 6272613645666841002010) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 900822184887795740) (lf 101715631349909) (lf 101715631349909)) (node (lf 864796144299262110) (lf 900822186095870010) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 1103490771766001706) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 882806693846089776) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880453079184) (lf 12214255668) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 1117004865827717196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 1130517868967493702) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619))) (node (node (node (lf 352267) (lf 1035951068926492768) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 819749696221659180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 137998105247756) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 7010483400919983849484) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 11543085084) (lf 1220755) (lf 1220755)) (node (lf 16577388711) (lf 7084387493895012302902) (lf 16577388711) (lf 16577388711)) (node (lf 134154714382484) (lf 1130531060557086752) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162383) (lf 738678305724858400) (lf 3162383) (lf 3162383))) (node (node (lf 102264984453258) (lf 918844280247222300) (lf 102264984453258) (lf 102264984453258)) (node (lf 7121298999747529801888) (lf 8634112156672061128762) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6778806339) (lf 1130512369932877872) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 1044943977549987910) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 12214550582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278210) (lf 1117009264277127252) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136904835915977) (lf 1130525566220091472) (lf 136904835915977) (lf 136904835915977)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 1138740) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 1130494775062216712) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444022773874507946) (lf 720650713075810312) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647185) (lf 136349643374616) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 954857687458938924) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 1130517865612050452) (lf 16040730831) (lf 16040730831)) (node (lf 2056379) (lf 720657310145576980) (lf 2056379) (lf 2056379))) (node (node (lf 83572884127876) (lf 918828887084204060) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 918834385582129206) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601361141784) (lf 138004682539044) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211553) (lf 7231916400593078714404) (lf 3211553) (lf 3211553))) (node (node (lf 1319071) (lf 1117009263874179100) (lf 1319071) (lf 1319071)) (node (lf 8338874188302428700867) (lf 8634103152771341254720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425509) (lf 134705074077790) (lf 128108474425509) (lf 128108474425509)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 837764092583575559) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044949476249731208) (lf 134699301928968) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 24696914000) (lf 999900281473581064) (lf 24696914000) (lf 24696914000))) (node (node (lf 1695903) (lf 7527091320773662916632) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 102263037575220) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 1130512368456482842) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018049) (lf 909828289731313684) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619751945) (lf 8456142876) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705583) (lf 1035927978309894198) (lf 69823216705583) (lf 69823216705583)) (node (lf 696397) (lf 1130517866820010022) (lf 696397) (lf 696397)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 100067101294636) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840344261) (lf 109959619231816) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 1130512371275055172) (lf 135805726957799) (lf 135805726957799)) (lf 3359079))) (node (node (node (lf 79791760533807327459983364) (lf 1008911876090232839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 136354877866086) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1103478675124649996) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 7231790286609372577804) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 954846689926742040) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 116554273030196) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1130507970812559392) (lf 1728659) (lf 1728659)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1008908577555300380) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 8486421110491804434490) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 134701583630378) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 1044936280431722544) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 14227767348) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 1008922871206723668) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870067985174806694) (lf 1103509465343000646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251))) (node (node (node (lf 1400971) (lf 819738698689249304) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 7527109346167288709164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 138004682342412) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040055) (lf 7010528436916257636364) (lf 2040055) (lf 2040055))) (node (node (lf 1269907) (lf 12885426204) (lf 1269907) (lf 1269907)) (node (lf 136901614297241) (lf 8264979114614571089974) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577716423) (lf 1103475378200330276) (lf 16577716423) (lf 16577716423)) (node (lf 3293455) (lf 8560081971703559094304) (lf 3293455) (lf 3293455))) (node (node (lf 2214830107) (lf 1026930672914726940) (lf 2214830107) (lf 2214830107)) (node (lf 9445602264933327044768) (lf 900825487046672448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772459235) (lf 1130517867491098672) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 999913478834339920) (lf 3342661) (lf 3342661))) (node (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 125352782102618) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 134705073340504) (lf 128108541542600) (lf 128108541542600)) (lf 83572212269080))))))
set_option maxRecDepth 524288 in
private def p35384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c06b8c4b1bfa010c0d5907ea0d341a41a9507f85261a7c330865f06b6030c24c849b1f8201a41cf812b1fdd41de1aa8d1f1a920774850807b20a6095435286a30d3e1a7415282770532094c012907f199a01d483b906b01aa33e48418da6a0ef0a64850807b2132122c82380c3035e382a835c28500b21a7c05690510df60d7436683530e5e0b7c10b435583561a7c1aa905d853a12ce179835a86ab369c1aa905d19f10d56850905304da362c8358c4b01a2099c6b48d4903c20164259905b199a013484c807b012a0a0c03b82550d3e41641aa835306ba0abc82687411bfa1b1c23e84730d8a1cdc6e88df3046e00d41c38163002941b683b872aa0d74284259905b199a013484c8da700d23f840ac8cf902f632aa259d0a120d60b7c8538c4b00ae414c1368d8b04ce35a414184b30d8e1cac82a82f31a9112ce83690a120a609b46c590a7189603442598cf90dc642aa836c4b319f242640e984b320d941ae2598cf90d3e41ac1a950ab80ae04f40a4805d006232aa853c4b319f242840268fe11b4d41f62fa820c89670d542598c4b215606c40a9907c8967428482982671ad2429c14e8d4903c209b46c5828300ee1a7c1aa835306ba12ca855d0a1009a42640344fff855e3ffc10b50a98fce1caa853c1b12142414c13686a50d421a7c1ab908107014296149869f035641a41ab50a38fd21c42850d053213e0a4c34f90a103560d5a850d05320d2427e35286a30d3e1a7413d827f00fe0a6484d5099a0a61a94351869f0d3a02bc05880b306ae0acc84c827b213b09fc84dc1e704a54266829869f016202cc1ab82b31b160d7482080b5015e095435286a10d3a023c07080dd01b611646fe8cf90702312c6f9905905ce015c03c8d49050a413284bc7e70f014256247805b0332424e05686fb0d9a42463c283dea11f02b4388908d8fd21be2845c1a10d3e0a4c1b58356a0a7414c6d350898e3a070a843c69f06ae030c1ae848b038202b4842d04f0e39412e825817d00f631fa83ec6a50d421a7c1a9835b05260e02829c69f20fa414c6c5836706ae02c415a50838d3e06841b48356a0a7419c6b4905304ae347c12c8c7f009a01ec04982e9208142060d5869f05d20d6a83fc1a7205941f682990671ad202cc05c82931b16095c12c8d1f18fe41ee0268092896712cc09e813f195641e607b813a8967035482c805903821c7439086c70d9a1bdc39586e7015a0864032805d0b660f7425980351bca37f47e28dd0a0ef1f9c37150758fd21c12839c06b20e310a4283506f88be112a836ccf920d70da46d3506986ce369a833c69f0d3a084603f8210a0cb11cc22c4fed81023fb2831c6d30e65418602180688f8b1fac3e250538d3e270440e89c90356414c666816711ed417e39980ad0da61bfa829c69f20a5084614c824e8413082400d8210a0bb1a7c174836906a5416e34f9056a0b3063c34f8191199a415e03e90528147029c051905583c2085a829c0ff02f1414615780ad0e82413e3f386f6a09b1a7406c82af0e821b1c37b80ad091a123c822504b82f605f46558c7f2093012c04950478d3a125c24a90459bca40146f9504383560d6a820c69f207f02c4059835aa07b0a7481dc1e504491f3e0f282268db71b6c3e7503987020d5a81bc6a30cbe193c02380490b5d40d60248fc0a067036c03650318cc2193c1e084f0a05f12bc240502d8d3e40ae03e81789f5719cc7d5435585d2369a1a9c355017a0d4a3adc671077a13c236fc6df0eb540a6338869683e307bc0f8866a8bef19b42fb8692a04f4054370c6e10fd91ae633986b8a04b1f6c811c7eb0e991b663ee86d90ede0d82370c6e10fb21a3a810c2a506c1407e08482d8a03b1a0433686bf05fa1a5a80dc6730d1d40660f5802aa02f013410550158cf61ae2809c36305c21dac3aac7ef0ea91d3e3a783630db21dba808c7ed0fde1d2a386c2c105b11b7636e870ca01f1b643ac82e0a01b1f7c3a744cf8532092a262c4c5016a133a805c019004e0f42804c3251ffa01fc0f382990499401e07280689f930e547e45005810212841ca845c9c930524722c0f7023d2f762f185ed17b9390e7218e49080a391234dc6bd0d35390e7238e4b0812390a801c11f004a0832800c6bd0c093ffe39587e70e810ca634f832f06513ff634f83289ff719fc34c4ff986621aca7fbc0b5017e0752723c4190806391a7fac68307ed3fce071815500d53fc61fb85c58b7a17143354fef817600aa0f5c1e903d619aa7f6c4a308b93fae33f86929fd3038c0cf814f03a53f9e25580c29fcb1afc34d4fe381c6067c0a781d49fc3038c0ad80689fbf052407b812095172a2c1978b529fbb158c24e84cc9fb702f40eb4fd98c0a17fc33e86970d4219aa7ebc0e500d93f56218806c9fa703a47e8c37105753f3e25b87811f9b1f9c3ca4fcb852a18e27e4c081094211522b0c5610d653f1e61c852f18893ee6040838f1f713f1624d84211f870e341fb4fb789363eda7e0c0e7085e01b27dfc1a30ac612742a94fbd893610a41fb4fbb81ce10bc0354fb988de126422a4fb7885213327dac1ed04953ece34685971f631f6c3dbc7eb0f6d3ebe33086530c561aca7d6c4bb0986030a7d5c68d1f531adc7d3c7d91f4b1fbc3f64fa3820e05d27d0c6770d1d136e26c84db00553e7e164833706253e760f682970459) (ReplayFast.packedGroup 6 0x469c05e822505d6369a8dec0bf0d3a02f431b8dbb055a1a7c4ff80bf0d3a02f431b911b234e45948bc51bb9bca124c6f951b98dee02b28dbc6d71b5946d61af831114f546ce8c882871aa1469e05f80bd0d3a18dc8d351b1a14e32cc8d7c1e120bd42ee34e8495092e42ea8d6c31116d946ae34e8495092e36b48028daaa34f06ac8d391a99a920a346dd51a7a34e067c0d581ad2236063c05e80b700ae1a7434f8d49199a33e46dd8e0b208e01d405686f70fce1b8c8d48d6904a6079c68f9197028a381a8d4d11b199a01d40c78057208e02b437c87e90e721c4405f80b1016e1a7418881e1046e0954825816d02e20044002852f1be6401422c845d1bca117c1c790ab1ba231fc20086d7212a37f285cd0b91bd9469e0cf80cf19f1417e82f8218a34b0cec50351a3817a18da3eac7eb0faa192a4f7c33913dd46860f0831104aa08da8c3c69f230e0cdc19d8b70a33f1a7c5848b9b067a2d2a8cbc057232d467605f80bd1905466e3738744a33310546d95197806601728cac5b30c75464e6b491631a3d464614582831add463e05f80bd0d3a124c6ee8e0b231b174c31d518b8b66089a8c4c35d057542be857821ca30f1a7c59a833915f946163e58764a10b02b484281c6a30702c405e82baa3030d7412a82b4a2ff1254056508d802a02b484686c8a2fb1bfc11b917b8f661cfa84dc69d0d3e34146a6807f213545e68bc8ccca2c7079c8b15179862235a23bdc7d70ef545de0f3827aa2eb03dc88051738ed21e2a8b8c07b0d3a1a7c130824ea2df0a5431b5099a13202b28b6c04d04ce45ae0f38206a2d31be40564fcd815a12dc7e686f6a2cf35341888d6ea2cb01fc89f51638d3a1a7c03f825f04a145860f29052a2bf015c063808700be457637386f2a2b70c4411b515980ee08da89cd13901591d363f5874ca2af0ce41b051558d4a1a8c34e869f04fe09f48a9c28f04a544fe34e869f227d45463f8875f8fd61d7a8a7c0b10575453607482baa2971e748a4c7690de9451e14882baa0f701ec06f826d20f545168458cb4a287073c2b751418fba1dba89fc1ed052e094a368c7b30da144f61488224a277195c3308506a2731f2c37e5137852240ea89ac6730d1944ce2b785528fbb1f7c3ee51318dfe02b23abc7570fd61d7c18a512fa23632e23d1c7eb0f4544b616182d8a2570b0c18a4a498d3a292429b890ea2530d9c65c5127847a1cec3eb872f224b430c891c5b30c61448616182d6a23f01f434e869f04a2093c01280bd205944762f28fb2a237069482d511985920cf418a504981ba412288bc69d0542445624f86368fdb1fbc3f686b88e0b1c143f486e49037206c1aa50a181c6053c0344fc79f8e304a40dd06703560a8434f90a120b6429c887835706ba1a744ea89c11392206c31b848b094a127c255911520a203646fb8de90a5e330a88ac1690a96331a850c69f05424282889c69d095618da888c49f0185443e14182851a4544361c58014a21744141ad510981b64192883c2a119071a7431b4c8199063204627817b18a132060c3817d1901320e6418cad0302314a880c1ab2201441605f8636a207122c31b510185d204ea87fc2391a0302b484687388e6f1f9c39b4c579a02315c62e50fd81b601a287dc043206543e634e8d5b200a3562835c07f05321a7c34e824f04a609540ed906aa1ef1a7422c90e708be00bc04450f5a15e4152879c7d70e5d340612e82591a0143c602190ef82a601a2876c7210dcf1f5c37350eb9a76401469b50e981b202b23aec7ef0eb9439e34e8081200a116463584731bad439606a80d1182d438e812868ca1c312f40ec4c5784ae315a7f9c0451fe51d363a682d6a1bf1fa437850dd85be415286dcdd70a0237da86ccc6b0a0231e286bc0e120f5435603b805903c2430c11c90d38e5a43463f48738a15f42bc39750cf80b2430a855c19102fa02b404490998dee1f9c377506580f6426236bc49920c91b4e3c580ad0dae1c02363c72b0e661b1c36986e30f1242aa366c6cd219b1bec05650cb815a1bdc37d86c70d9a1b8c3c290aba1560182864c7d70f09431e39987b30f11431602c805b1a6d430e0f08218a0cb01ec34e9064a1830e2c1f350bf80b21a7c34e821720aa076c6a6829904a542f66bd90051aed42e68028ddca16342c435286a10d3e42e41c082f306a542ee65f9005198142e614e869f034212ca643c069008a011c64350b7810e0abc37887438fd21d0a85ac04500d142ce0408499018542c614e869f05ce410a857c7d70df542b634f84b28e931b4c3a450ab80120f82853c07500ee32ca852c0d901a230f2850c1ab0965412603d9048a133010c0495083827a01a283fc05d209f02b482786e2a0a70a7417382248e2b1f2c38a50398d4a1a8434f80b101ba40e21aac6a50d461a7c34e9053214201ec1aa9059053a429413b81ed04a541a62d983e6a0b30d5468f8d4903ba016482982550d4a1a8c34f9069013a029c0c7905919f2422c6c5827705320d6c1ab907785be0d747ff506986aa347c6a481dd00b2428403d909920a61a7c83b8d8b052609846b48077051241fc834835b05be085c39787d70df6030c24580aca0d3414c85082611ad20a2403b80590d3e06bc7059047015a1bec366872f20aa0b7c834507fa0a6428483b8d8b04c20d5432f866303ee422c67c807b2132)) (q (ReplayFast.packedGroup 6 0x18ca1a2c0570d3a1a7c89f82531a86079c14691cf1a3108ce03a869d033214bc11980b901820a0414a829f05420a6c37883451aa2476c6d68d6f08b211bc22e80d10706448c36643458de212bc119829b053e0a5414080c1017214bc0cc816900ea1a7484a900508b21b5c237845d0706432c8c780570d3a18c42d986cd1a6e0d146bb46cd80ae125c3668d32a31f03440638c609a67015c3c2872f07c210048618d32a19714bc0cc807500ae463c87c8d55018e00bc24b91caa12b0a6c14f82950502030402b8d5b1af634ec06883448ec7034424b85b523890d160f0869d0c6216cc10c905f0e5e15243eb873b0ec608dc15683448de308cc1508281018202e4297869d0de2476c6d68daf08ba0e0c84a46f184660a7c14a8281018202e4297819900ea1a7437891eb200a11741c1838f2246432a8e5c401235f472c05650cb833201d48d78d7f1bae371406884970802432a8d7c19900ea015c0698491212a46bc69b51eb80ae1a746f48d3b01a612440f091e9a246417a378c233053614bc0cc86f084671a7431b82330a5e12948ff42338d3a445411951a798de09ec8c5c25923692d8e35286a30d3a1a7c03f824f04a6030c0f391fc846705a434e82330516480c297819900ea015c34e8de901a6124405686fb0fae1e143978b630c7616cc8c58dd3231a430c69d518b8922420602b840707c92d8e03a852f1bd2034c0cc8057092202b437d87d70f0a1be43f487390e221bdc3f38795017602d42548dd3080e420411b8b6302da443600883dea103015c0ed801303c20f848c58d3a96c71a8c12a8b6301260264027848096c737a424886a30d3e1214637808516c6151c25b42338a5e066403a823323f61bc687c91eb23d108ce34e869f1bd2356c248807f227e094c8f381db23f105ae24f8c8282d305ac0b482330de236d41509039a1023682378c0750d3a1a7c1888d6300fe44fc14d91fb04a6350c6f681db03ce0a3468c80330de244546fb46f180ae1a74069848d20be02b42d986f90c761fa425486c9221a3772119d1f50466476c1509204846747d4297816b02ce05a403a80570d3a125c81c9207095e127c88b91a71b5a031c017808108b2117422f838301121bcc37887d70fd21b2c37c8015046602b2903c52f23ea1a8c34e91ff0102129422c845d07060e3c2448083240a0a041509095234d481634e852f23fe480e2528636a3ff36b415091fea0731a7481c849f23e23544900c2a10c6d40e68c486a30d3a480404084a508b247ec22e8d51071e0a8484084890186037c81c52019ab636b414c91ffa102365a8fac52f02d201d434e869f062247d48ec807f227e0a6c12981db23f6374c8fc849b0c6d47f6070827ea3f71a7c03f869d0536094c01484a508b947e602b869d1ba637a469d84a901a61244146863b23ef16cc82f51f5862214bc0b3816900ea462402b869d092e47a48f584af01d6127c8f88d5b231e020422c80c7005e030c22f8089050242628f5c4970a5e01d48c486a30d3a479c04084a508b211740148383071e12248f580dd212a030c14d8d5ca3cf015c34e869f1ab637a403f913f0536034c8f351e9892e14bc03a80570d3a47a4257849f23e2356c66a918f01021164067802f08be42ac8f9c2810c6d47c624f91ef8d3a47b614d8636a3d3125c297807523121a8c34e869f23d20204252845908ba00a41c1838f0912020c8f59095231e0a6c129509580ea034c2039094a3d71a7434f8281050e030c12980df1a9947a602b869d0d3e339c6ad8de9019e01fc89f829b23cf094c2038d3b03ce0a3468891cf815a00cc8e5c6fb0dce01828c4c19f231146de63f86d71bf9469e6da8daf18ce14bc8db518f9ac631746ae852f0dae356a8c4d189019e472a8c4d1a7223602fc05e9189231e32fc8c691cea31f067c8c751df862205ca8c7c1ad234e463c8ce80bd017e46241aa91e0a31f46748d39189231e477c88d9165214e063c02b80ad03561be43f487390e22429c0c791e702e235a41888dbaa3cf063c0588d69209733e46dd904b062209540b9800f046d479638080aca3bf06b48ef51e3a2ca35648c68d68a3c347841458dab231a36ea8f0d1651aa235648c691cca38347346dd518f817e02f434e8c83208e37748c791c0a3bf46248ce91dd9c1614bc822c69d2089476e34e8dab1b6a40142978daca3b343e42978d62a31346248ce81ab1b75475e12a82b8a3ab03dc09351cba33a33e28c4d1a722ca46748c48d68a37b10040305189a33a473c88d91a722ca429c8e5818f00ae473405686f90fd21ce41889189046e09548ea5189a33a473c188911b234e459485391cb031e015c8e680ad0dfa1f2c3b291bd016202f40ed9165239a089416f9189068547568de80b123a702f415c51d184560ad416f835d0685460602b80ad0dfa1f2c3b286fb0fae1e1437c87e90e7210041c283e10b66089c11581db05be08dc8c08342a39f446c66651cd851635a28e5d19d092e06b470551c98dce1e628ded1bd017e02f434e86371b15471e0be8956a31b1a748c6444985160c44008801302e6112411e51bd817e02f434e86372379471620690cb80ae432a8ded1bd033e33e28e1c53702d947068028deca37f0bac11251bda34e02fc34e80bd0c6e42c435086a503620df48de916522361a8c34f8dbb199a35a48da827703ca) (q (ReplayFast.packedGroup 6 0x14046d5523d815a1bdc37d87e70fae1b8c3c2805f00120f7a919cdc523d2487c6e2869d248e487c919923d23e6490424981692312154c6e286a50d461a7464180b905420a6c6d78d6f1b5a354436b8fbf08b2319c13d8cdf097a05f412c891ca3e71a748f95241a43e371434e9241248f102c9008db2a48348f490f807500ae4904922c0ad0dee1bec3f387d70dc61e141ef924380120182920cdc502d2064464182a1247f36bc7df8cdea47b487c6e2923d245a47a291ed21f1b8a47a491dc407091e015c641828105420a6c6a88d2f03c248e41ef83830716488c6d652398d3a1e243d987332246086291bc69f032212cc66f5235990647a2919d21f1b8a48c68b791e8a45f3efc8458daea4471a7422ec08108b9487e6e28169243b12ac8f4521b880e015c9065215815a1bec3eb8785080e48361c583dea38700bc1c5846501121bcc3eb87852429376e2808ce49b8b05a46e280cf01a603448db8ddb2385473614880c29bb705a42518ddaa38f31cc7df8c52a38745bc6fe8fbf19f146de66c8fbf1afd439e6b4917118fd376e6e280d302d212742958de89b8b473418891c31b8a020434e8169094611741c790051b7e0e0c22c845f045e1a94351869f1bb645bc6bb91b721ce375c04182591f7e09ec672817d123146de01a80570822018437287e90ef214cc1d54ddb888241126e2cddb02d2470c25191cd06221a7424791b7241a1b16040869d094611741c78383004e46242a98459062208bc19a86a50d421a8c34f916f0d8a1b5c7df84bd04f60df46e28dc914fa0ab45a24dc58d3e35cc6308cd90802471a362c28b00ea462402b8d3f1b8a078401a840100c21b8c3f386c50e56005482a80f305be327c09d814d1b3546de040869d02d2128c22e838f2312154c22c869f1ba246dc6fe84011f7e12f48e38cf89bb705a48c491c30946154c2aa80810d3a11741c7838308b2117c80291cd0516065c03a8057015a1bdc37d87e70fae1bbc3ca8785243a36fc01a8ddb243643dc6bb91f521ce096404551f5882212da87bc0810d3a11741c784590d460a448f591f50185376e8e180810d3a05a4251845d071e40148c4855308b2117c1c191cd051601d40cb8057015a1bdc3f387950df61f5c3c2921d1b7e00d437c87e90d921bbc2aa81e1002a059487b8ddb083612da90ec05707be372620584011b91470e0b491c31bd6487c90e518d853e463290fc169239a470c6f58311091a111c245921f22de484a90fc501066a1a94350869d0d3e375c6bb8fbf19ca0df41af8b509bd7462424585530aaa065c02b83db0926123c8dd92231bd23efc0b58ce71bd60a540a28d7b06be43b603290ed038d470e0b491c3243d48b634e920ca4570a4464152298c6247de02b91f6a44f129c2558de4a38747341458075032e015c05686fb0fae1e1437c87e9062214ac91191c307bd488e2058deaa3871c4403a80112385488624e84ab1bf9485602b9220a39b065c0b480750d3a1a7c90a84410102128c22c845d08be00a41c791cd224e47ec1288255208a1a74802848f1ba246dc8de803522ba022a893c0810d3a128c22e838f2312154c22c8441066a1a9435090f91aaa123c2008d691aba1b5c8938fbf097a317414a8cd506fa05f46a6835f12cd473625180810d3a11741c79005066a015c8e6913f23f646a405686f70fce1b8c8de51cd8946020434e845d0706110402b90f924461e143eb86fb015a0a0489391cca44b45941c5922380ae0f7c2058d60a443101c1ef521f8a5648762808dd2a437140469b5219827a04ea90bc6a1094e154c06180ed01d215ba90ac16923fa37cc90a8501237548566b4807f227e0cd48d4819700ea015c05686fb0fae1e1490792138a023792907c38b241e48462058e06a41f015c1ef51938df61f5c39786f70fce1b8c6b4807f227e352419a91a92312015c34e869f23260a3c0ee919704a6085c09e802505be04ea8fec69d095647f4906c29f0c6d47f68fc920723fa482e28092091ba6356424691f11bad4826249848f1ab647c46f45207850e0a3469351fd8956065c03a80570d3a02b437d87d70f0a1cbc8fe85011ab247fc902c29b232947fe02b869d0d3e34dc6ac807f0536094c0ed8218a3fb12ac02b869d23ce0e2c1f383df0b66102c31d829b1ac1479e6ad91f123cd47e6255916f8d3a45ba0b4c1690a4e382a8b8c28f22e147ae04091eaa3eb037c24451eb893203b406151e986aa36ea8dec0571bca374401a91bca3b700bc0455095893644ea1a2c0b5057508ce02b905482d301d402b869d02d208cc1a28081200a12948fd845d1bba358c1c78dcb006a100484a8df70dae31e4063912705020a5414f8d851a8609640f0823700c2472e373873aa24f1294641509580ea015c069848f19060a041508db5032e46ba1a2c23302d201d402b869d1bda0d1424f909505020a5414f82a1053636146a18db51ac603440f081972396111c89351cb893e432e02b869d23d142560b58345846637b403a80570d3a37dc069848d068a0304140829f05420a6c6a18db51ac607840cb91e8868b1a741a286369a67123402b838b1a6540e602b8d33880e0f821a2c2331bda37dc1a290391b69346682a86cd0d8d0d1611984a91bba101c1c580bb091a034c03a80570d3a065c1a28d6305161bc605686fb0fae1e141f086cd8b66) (ReplayFast.packedGroup 6 0x470a8d6d1ad215b1e2c8c48291215947462ad886aa35b1d943c591d1235a48b49098e0aa35b01d402b87650f160a448e891e1015a48ac8d691e8a3a31d943c5916500ea015c20391d1238202b48f486fb0fae1e1437c87e90e221e2c0b480752312015c87b83df244a00448ef51ad8eca1e2c148916502d2057c8c4869f235a03a4061917910a546b62a291aca4571d948e8d22b0f151d963c5829123121a7c25987649b2b12a46ca47658eca47440cb9257094e36aa8e8d25323d21e2c8b29253238201d402b80ad24861d9692987652303065c8f44765a4a647a43c5916524a6470403a8057015a1bf43e587650df61f5c3c286f90fd21ce43889181016a0a440b49259062205cc008800f207208dc2d9825523a149668b28d630946489637d87d70f0a45949128d5aa303101c929878b00ea015c05686fb0fae1e148c092591b1d460603a8057015a1be43f487110dee1f9c37184af07b615142568407016a02ec3c5829102d21a7434f9193062246045ab81731ba203c400280f3071e017c655845b027a014c1de8120a4b30a44175822b0b660f92929c78b22ca05a403a805709561294254925724a636ac6ac8dd306220a2c05686f90fd21c4439c878f249d495e0cb81991b69494e03a805724ae02b492992590516363a92cc78b22ca494c6a74bf9895e1a840d8855b0ada2fe292bd253094a101c8db8d8ea4a7129425580b50f160a448b2807500ae495c92980ad1fa2337c1458cd4a4af12bc3c5916502d201d402b86a1036215b492980ad17f2156c6da828b1ac52fe634e869f16da2ff45fc8235067e3542929c78b05221a7491ac6cd18cb1bec3eb87850df21fa43888d33207237146d6478b8f163194245923498cb31943c5923585260cd491a521da3120a4c34f835706ce422c66e4c6598ca0d543c54c65a3121e2c149869f06ae0d9c24f8c651b3542be85780ac98cb1e2c84584ab242212a434f829323120d5c1b38c651b2948460cc819119e531963c5869f052646241ab836718ca34aa635c28920a931963c584a50d3e0a4c8c4835706ce01d4908828918d6365c1c58d330d3e0a4c8c4835706ce05a403a87830fd21e3c22584651a9e45c46325211a3120a4c34f835b05be015c05686fb0fae1e1439792112072004c10f5211852631aa3c5d21124621e2c9088daf093e47a2908c78b2422122c90e916f2426122c8c4855302d2057c34e869f07b646ec6fe808108b247ac7dc84bd051e37248bc8b56a43b48748238e0aa43b122c8b75211a43a1e2c910819700ea015c8b791a9015a1bec3eb87852293015c90992112291487690e916f1a92065c03a8057243a45bc8d4925301594956076921ea4a746a43c586f90fd21ce4388819702d201d46fe919301da0c440f0817102e608dc82580f304aa32ac0c2904918fd48763c5921d212949466f2849b1bf9425684a8dfca49f1124913c1710a86112a90ec0c1032e1e2c03a8057094a127c2548de91a7e375c1c5828d015a1bec3eb878507ce31ae34e86cc8f1731ac3c5921d2461486e3f4878e98d731ac245848f091a45bc8224c6b8f1631ac8b791a90a02486a90fc07f051e030a90dd16f00ea065c02b80ad0df61f5c3c28dbf1bc9468604084589b7f015c203914898d7065c3c5807500ae129c25584a3235202b437d87d70f0a31ac69b921b1a7531ae6358407244d31ae03a819700ae02b437c87e90f1e1ce437b87e70dc612ac25384a302d231ac6e98dbf243e112a635c075032e015c05686fb0fae1e1437c87e90e2205a46358311221b44340b94c6b80ea065c02b919301591e2e3c58c6b2172468491850b98d3a124424690b8a34331ac8b791a900ea065c02b80ad2342493620d8e06a3431be43f487110dee1f9c371819702d201d402b9193062205cc002805f027a46248d68da701d24682925c057015a1bdc3f386e300c2001c82f524981d20752635c78b18d636ac25491e898d71e2c02b816918d6122c03a8197235202b4921c6f90fd21ce4388819700ea41148c984490df21fa43c7848b016a02ec0b48075208a112c22f846108ca374463f804f012946861b881d298d7065c24580c1017601d434e869f094a12a46e98d37051a02b437b86f90fce1fa437787110e721e3c6df844b001211246ac9171049e31ac12a808a9b7f0a3405a80bb00ea117c23084651b7e31ac8b8804f1ab2468404b521f80ae490a3c5c07500ae123c203878b22de46a49248db50332487a924c78b22de46a4203848f00ea015c0cb921f815a1bec3eb8785229146b625786a10ada05a434f8e0b19f2464c2ad91aca2930f7c1c1838b244637ca3c5c78b1b6a34bc0cc91e90182123c0b4807500ae1a742528dad071645248e3c6cd1a6545263c187850fd21f5c3c786fb089602b4232828918ce45c46a8478b891e01d402b81970f1646a405686fb0fae1e1437c87e90e22065c203848f02d201d402b83df002205cc18891928f1712940cb80c10176101c247807500ae1a7434f91b7015a0a2c14691e71a460e2c8b8824f07be316412a878b08ca45248ed51b780ae1be437d87e90fae1c443c283df1b8b065c0b4807500220e2c0b9831123cd05a68c481691b8a487c06280cf01a2031c069923f236e471c149908b00f633ac923c49d018548ce88391e8a43f37148f4921f220e48cc0b48dc52483)))) (q (q (ReplayFast.packedGroup 6 0x8cc85681690d3a18dc31880b323ee41be264801320dd42560cb8191247e495a6e2cdc5212a1d948c8878102d201d402b869f015a1be43f487110e7242c4697831110a605cc007823704aa096412b8cfd98b2435c67e50b18df61f5c397849f00ae426e34e9124a12b08cc0b4869f238636ba6e2c16900ea015c34e8d95093e47c48f98d51032e02b43c586f907f210043f48d550e221e3c7dc8dc50c6e479c0598dbf8896117c2644d958f0208cc34e869f1a7e35746d7828d00fe0a6c129824f032e34de0ed82551b291e063b287811b15319633990e28f031e0419a82330eca35fc24f92328f031d946c58765046635fc24f922d04661d946bf849f1ade065c0b4807500ae481c05686f90fd21c4439c878f0f02118c8f78d4d22ce493a3c0c7651ade065c1198d7f23e23534632840b1b0508ce119848b091e123485c9045220e1404247848d208a42e40b4869f1b56374c8fd91c3224d118e34e90bc84671d942318dbf046512d62808d848467118c3c09165238201d402b8169046647a40cb80ad0df21fa43c787390e221bdc3f386e309691e0623182331bca1e0428092568f03118c8f4878100fe118c8d4807500ae02b437b87e70dc608cc69b90451a92026c9268060813701d402b80ad0df21fa43c78169005a0024003802f0896365463f845f04aa026a3c0c46323521e026cac07500ae02b437d87d70e5e05a4828821705be461a3c0c07500ae02b437c87e90f1e1ce438886f70fce1b8c231823302d212d60af90451ad245e42248781096a112a69bc7651b16118e11991890d3e118c150835b1a6e48b41738d949a6f1d9484a910723121a7c150835b05be01d402b84ab095234dc6ee8285033241ac05690f51ab142566bb84a9220d118e119876502d201d402b90952136459491691b30956129425492571ba636ac6ac80ad0df21fa438887390f1e1124231844aa13708cc84d81972482495a84dc233212a426c03a869d216234bc8f7828509663542858c07500ae08cc84a8287015a1be43f4878f0e221bdc3f386e3213605a434e863121620c443c081730022003c25a91f7089643aa858c23321361a7431885b30c6e0a6c03a8057015a1bec3eb872f23fe1e2c2e0841d1acd426e03a80570d3a030425584a924ae34dc6d5828d015a1bec3eb872f0d9a34dc02b90c323fd42563b280750d3a35bc6bb8197095247bc8c68d4d1a4e481c259c1e1245108ce3b284b3046636fe8589058846712cc8c084b30466459484a4233896608cc03a8057235236fc8c080ac9b7f1bec3eb87851b7d12ce119869d240208cc91684b3032e48ea259c4070eca01d402b84b323224912632c07500ae1d948c880ad0df61f5c3c286f90fd21c44117816922ce4432259c7650966319490382851a5d3196119840700ea015c34e80ad0f1647ec14d919518c91e2e03a869d1a46448c92544b38eca35bc6a691fb0f1508ce25991810eca08cc8b284b3216242568e0909a9a330c448f4478182d201d402b8173000a0182259c2330182462434f84ab0f0212cc92b4781846603048c4869f096612943b2807500ae1e048c880ad0df61f5c3c2840700ae46dc9068dac8f0312941199165080e4252119c233230208cc68c8781045e426e203807500ae02b437c87e90e221bdc3f386e302d2057c030800523d245e40b94d19a0b246a23c0c6a30d4a1d9434e80c101761a7c1198d69049e094c0f3827f005201d402b80ad0dee1bec3f387d70dc61e143c0920f1be51e061ed869d08b611dc8de42338182101c3b2918900ae1a7434f84ab0466029c0cc92571a8636141ab835b06ba0b7c3c08d191ac51e0606080bb0d3a1a7c129824f03b609547ff42338eca1e041178233221e0a2469342338f024624060869f21ee0d6c16f84a500ea015c05686fb0fae1cbc84d82331a75426e03a805724291e0634f80c121ee129405d84070eca01d402b869d239e094c0f390bf21360a1469d8cfd0066018437187e70f02471a84dc0c10eca015c6bd909b071600cc03086e30fce1e041ef50bf8d3a030405d869f080e46241ab835d239e093c12a8057015a1bec3eb872f20a24624060869f06b60b7c05d90bf1a4d473e34e8d4d1a460a14366924aa3870c4450250f7894a030405d84070eca01d402b869d0d3e470c87b825303ce1e2c6978d6f1a120a148e7478b880e1d9403a8057240e1e2a8e1c4a501821d9403a80570d3a464491a80aca1ef129484ac76500ea015c6a68d51050e1e2e8db80ac8ecb46243c582910eca122c84a91e3190647a4823816923121a7c70583111bca214c90b5095a12a122c14883db092643dc8f5916f237543de87b8de8a12b122c247848d208a463487b8dd28ecb1e2c14891890eca42540cb9237211648bc92b5095a12a1d943c5829122ca05a48c49193190647a46b4869f2385477e6d7849b1b55464e92890ad893e12a46eb5095a15a1e2c1489095190647a403a80570f1645941488765212a320c8e080ad02d2462434f919323870c4442980c301da37f284ad0950eca46b49108e0aa35b12ac24f8df6a12b1d943c5916502d2015c8d685450eca42528d6c075094a127c6f48daf1aba0e2c1458311015a1be43f487110f1e489a3b2c78b052205a403a91890d3e1d948d68197246e422c07492570186140403d808110a636ac6338dad02c2) (ReplayFast.packedGroup 6 0x34de8c48d3720b61a7c0b4918905020d5c0028cb1050a44a465a4d378f1632f40b48335000a32d46588d37091648ca69bc005198201e40b4918900ae1a7c056906b0df605e465987d705421cbc86e835a997b05a400291890d3e0a4c1ab8367225d1e06255922c896b122c249918d1b5505a600281690f1632ea0b4c78102d212d4252922c82d305a43c0911b240e05e4395c69d200a00148c48057094a47ec9118027071e40b465e8cb5197e32c465980350802034403086e30fce1cac8924c8386be07023c0c4b50f0248b4641878102d2462482d8d369acf270c4e0833913a934de9038005198232fc6588501000a47bc65981e100f232d4068869d0d8a331c85d92289907446c3c08005198248b41c5849302d2001465a82871962320c14d8cb303c2331402b840b1a3348e41ef4d15a32246cc6a6478182d2446c00284ab0d8a127c3c084a90916015c65a8cc1198632fc1438079242933f61c590928f17462482d416982d212d688d8179800a33320b4c005231205a482d8cba82d31a7414a86370dae00140bc81692236330a0bcc0050952446c65f4169800a12940bc911b02d2459400284ab0d8a122c36b8781052a32cc14584b482d30014252816902f3446c6604169800a12ac362848b01760a548c4869d0d3e05a40bc802504a61e2c1458cab851a348a3c5c38b00f2101c36b878100ae424a0b4c00509561b1424586d70f020a5434e8cb1051a05a23c0c0052312034c82d8cc28ecb425c37146d7893e45ba362c19b2236331a25ac69d02d31b3404dc05700f21b4c6994005a312001406280d101a6026c0b4918f1afe01ec1aa8459854244420b4c09b000a033c90e409b813647a434f816923860014068809b1b16001406390e70137001406980d102d2462434f8459093e45bc04d91c31add116600280d3018e034406291891afe31cc14a807b018608ce25584a9227500161198355046600142459106846700143b281690d4a1a8434f87810466411c6c5878b08b20c447058fbf06fa33e4231c35f169511666dd8233800a08cc14f869d220508ce002823308b246ac9208db488b31e04188869f02d22812119c4b508c61e04002848b046605a48c4869d0926125c3628db51b5a154c91f80810dae3ee422c84bd18ce37240be897a8d8b001424b849304661d940b4831119561b146f54cab845e1a94351869f1bda1b5c13d8c7916c7096454044b58f020014119869d1b5e12d46eb90051bd2125486d44b5800a122c91682330926125c6f486c51bed118e002848b245a1d946b78781000a2d8c6bb8463092a12d264fd187233d2d8e00282330eca124c24b8d7b0d8a36123c0c0050eca05a43c090471b161e2c35286a123d2382c7df837d19f20d7c506478b846637f23c0c00502d635443c090f9088212548fe8d628f03125c90491271ac505ae24591ee813735fc6a6829b16c5001600283550d3a0014150823323121a7c1ad809b222a0bcc69f409b8f02026c1419189000a1a7c150835b05be08cc03a80570d3a415439987b30dfe02b40cc91ad0c6d026e3c08233000a0a8488b91890d3e0d6c16f835706ba015c34e8d5d00fe44fc83382531a7e09540ed82851ffd001604d91e902d6026c119909500ea015c3c08765000a45948d980ad0df21fa439c871102d21a7c188885302e6003c079823704aa096412b8dfd195631fc68f80510f1512ce8b28d6882d700148b28d69013708cc84a807500ae1e043b2800522ca46cc05686f90fd21ce4388869d053e026c0b58daf093e18ec8c685b30b8636ac8e28db882d70a7c119816900ea1a7c188885302e6003c079823704aa096412b816b193e31cc68a922d00a202d4049409b853e459434e8d5d093e18ec8c685b30b8635648e28d66800b08cc84a807500ae12cc8d480ad0dee1be437d87e70fd21f5c37187110e5e026c8f491a91a9208cc84a807502d20c440b9800501e2462402b905500ba1d8e16f921881371d8c119909500ea015c25991a9015a1bdc3f386e30eca05a48c4869d013636bc6d591df1a5e35448028b631b5a02cc67e8fc51b5200d48cc806099fb02b437c87e90f1e197c32b85b30bae417c213906e813712cc6a487630466425403a8057096646a43c081691bfa33f403f87410b661e0403a8057015a1bdc3f386e3208a379404d8fc500c2374420a8e0699fb12cc6b4474180fe02b437b87e70e821a7434f90af20be0b7c0ed918704a2095415747638466425403a8057096646a405686f90fd21ce438886f70fce1b8c3c083db1bfa1d8c68c816900ea1a7c4298173001e03cc11b8cab237a095412c805318fe1e2e07080928ec712cc8f484b31a921d9411984b31bfa42548d491890f1635a45b180b302d208cc6fe83db00ea015c05686fb0fae1e1437c87e90f1e1bdc3f386e30f0245248de8e0b1f721d8c6f98e0f071610b46df478b846612cc84a91a90f021a7434f80bb018235a41298d37049d12ce11990950eca01d434e8dc5215a1e2c8c88d9519fa12cc6974cfd80ea015c05686f90fd21ce43888233215a1e040b4869f0622214c0b9800f046e095412c8257219633f26cac233212a01d43b2878b23223714856869d096634fa3c5c233212a3714856878b23de35423c5cd95046642546e290ad0f020a1c8f790f91a461e2c1fc807500ae02b437c87e90f1e)) (q (ReplayFast.packedGroup 6 0x349c6918d3f0d4a1a8c34f827b090a3164232825914fd08ce37f8d23062205c469386a50d421a7c1be8cd306be2d2c29782331a851bfe0b88b2d240e065c03a805916be2f6463b80431aba0c440f0902d04aa37dc11b8fe10e7e1ecc37f8d9b208b1234874502d81c641927ffc5db0c6137de7f08d6c9abb481c0cb80751a9a35746b080d91ffd31de25585530aaa151402c92070d4a1a8c34e869f04f61214816831118ee35fc639825915062a042228a7e98ef01640cb8075091a41146308c7701b202b437d87d71bee4362822c48d0622038c02c819700ea1a7c0668465015a29fc37b825904b61f9c6828795029e011c25b83f900d540b6903819700ea353462e8d5d1ac2032c7ffc48d015a140437d8d590fae37de1c5840321212f6602c9207032e2f647ff831103c241146fb848d205941165ec80430a5e40de7f08dd0a05b038c03a8d8501b235de6bb80ac9fff010c6b18e078a5e37446dfc15b21f92f6635286a30d3e09ec2428bd9062237ac6df8d7f1bee09642978a809bd71a94351827b0d3e318463c852f1502315c6e88de5808e3f826e8c6a50cc6195c35082f906f2327a6dfc69f08ca29fc5ae82590a5e36125ecc6a50d4609ec33186570d3e353462e8d631aba14bc2328a9716ba2f6462b833d008e3f8417c8b1e96bf05c459692070d4a1a841be8b5f0466036c02c819700ea306c18881e1187a35de37c87e90e7208dc622c25520c930f661e8d7f19d637dc06a917e987b123405680d901ae336260dc6a10ada353466a8d631aba2dde1af852f0ab62e425afc6a10d4a05c41be86a3090a08cc35286a304f61a8434f856d16be0c44622852f12ba2d745b68b4b150202140de8c5296bf1a842b68d4d18ba33546b18d5d08ca0d7c2ad8b84965b481c0cb8075000a307c61e8c21184a016406c848d0622078405686f90fd21ce411b825504b2095c6068c1b00f6013459680dd01252cb618886a116be08ce255913282e305c4119919d199908ce1198d7723d108ce6bb8df31aee08cc1ed8171017a02dc34e869f033e06b45968dc9085236fc00d804304a62dda6dfc0b100d92dde34f8d69062247744ae8b6f19f12cb60b881ad033e35dc11983db016202f405b86a50d421a7434f8dc902722cb41298b7706f60aea596cb2d1c1612b629784ac9aef46740b84b2d8d4215b434f8d5d19aa47646b1855b165a2ff419e8b6c988b1a7c63c8cf31bee05f4232895896bf1a842b680050d3e3f1c6228c3d182e156c5b6423382e208cc05f9230846705c411980bf22de37ca119c65702e202fc8b780bd016e1a9433186a10d3a1a7c0cf81ad1b9235dc6b4825316ee0be41bd872b193d05c6119800518261a7c0b8869d00fe0a3c1298b77197108ce11991e904662d7c6e44db9885601b25afc17100fe1a7c34e828f04a62d7c00d80e501860fbc0364b7781ca2dda5afc19700ea08cc8dd90c50d3e05c434e807f051e094c127825522e2458c89d8cab16be03945bb8da6995703b4923423382e208cc34e828f0c6d2d7e0028b5f18712dde00d90ee96bf001460f8c3d18363034146803908ca03345acd099011505c60b88b59230233325accb59197647e43624b59a3f2495a3c7c941067625520b8cdb91b922d7c3c78db9199a05c45ac8dc923d23334188850107b61a7c67c91dd095a10a4655895d16df05f463f44ad9c161a842564b599b922d645afcfe9029e198c32b8dbe96b337248f48df30622195c32f85df01ca1a846bb85530ade374432b865f0bbe1a7434f8d491bca381c70784090b6a2dbc5bb8b59088a12f45af4d778cae197c2ef80e50d423794705852f1bd63744256c56d1ffe37f20b8cdb90f1e1a846e48171095a129c24d8d76895b3724256854f1fc505c66dc81711be51e2e0a9807082e336e4853878f1b9240b4280849d0f1647a4862848b016a0c446fe852b19f2035c05686f90fd21c4439c904b02e140b625683db093637cc350856d1c1614bc8c991e91fff1a7c1888b6d0ab633e2256c0b50cbe195c2ef84ad095e37446f98e0b0cae197c2ef852f232647a46f5c69f06222dbc6a485b51c1d374621985ff206e01b26e4c0051895371625485069b7f0dc417c8dbb827600648504db9846645ba6cacdaf01ae337a3c7c78f1ad135de2b38fe29a6f052c0344cab80863f5a3c7c005184232ac0a7916f1ab61b5c6ae848d1a4601640028c210f16429c25584a90f1e02b40668c5d197b010c87e478f9ab635641c58cb31ac614bc24680051842429c37c87e90f1e112c23084651aaa317402490fc99571b5c6ae8295000a30840728cb31ab61a8466a823323f2030c2b68d630a5e47423c5c78b05160a24697478b99563542395c52f1b411c2614a82ba82f308dc00781e102e634ec2978d4282d314bc051c55b0a99001634f918902d24174002816906aa05a434e82a1240500163c58004813b1f2c3844005997a1cac04e80a702d200148c480570d3a1a7c6588cb5014601fc833829904a609541ab835b03b641da051c00519821cac0b491890d3a1a7c0bc8cb305420d6c16f80a30e6618dc31987b3093e12a42d98789198634cc65f472ba312416c8c481691aee1e2c69b8cbd02d200146588cb5050a1cac1aa4d37a312416c0b48d37231235de34f829d06b60b9c0028cb89a6f34dc3c580d1019e05a400291451959) (q (ReplayFast.packedGroup 6 0x352402c9050896305c40b584b11b150a8e34f8b4b0a5e382a0bcc16b1be61a84352817106fa05ac0bc8d8b09620a8c2958cdd000a305c2a4c0430e7d14ae9038d4900b203541af807f032e01d400286a1189614ac2a9856f0a921c8c3e586fd015a124c90945498aaa036c02181c7027a025425e806a8a57016403f869d0d3e0304910824f04aa4132151d207054603042a9855519f2065c03a835f01aa152462c817d101a14aa2a4c19700ea01645b7852b8d3a366a258c17102d612c46e4804318ee382a258c6a10d4a0df467c835f1c1631fc297817d12d90a8e03f86a50d461a7434f909d049d05e60b8816b240e065c03a82a31b162d7c6e4817900f6036c061849d094e43146b483111bfa411437c87e90e221ce4258800f0a5605ca258c0db008601ec351823704aa025c2408fd50c7a383a0bcc17102d61a84352837d1b1605e418886a304f614ac5964179a40e348c66a8c5d00b20d7c0be8df70a6225b20b5c171000a1a94351869d0d3e05e403f829b049e094c00d81e704fe12c42a4816b187236fc6cb45498d3a05e414d910482d71a8c35281710d3a05e403f829b0d3e093c12981e704fe12c406e801b240e065c03a816b0186127c25584a9218a15243668dbf0e563742366c29b0d3a001460f8fc7214a1b343a04549800a30947038d84896305e434f829b0d3a01fc127825502e2481c0cb8075096234ec6bd8ce700b20d7c06a816b20a112c60b8869d02f20a6c88286a30d4a1a7403f829b0d3e093c12981e704fe076c12a9207032e01d4002816b0a9212ac06180db096230922a4c6a10d4a0df4903819700ea111c25880db0186127c254856d218a152469f8cd316ee350a2a4c075032e481c61e86fb0fae1cbc34e86cd043112c60028c1f182e439402c835f20a1111e00286a10d3e309466c8d8501b614bc061849f0ada35fc2ad8b9116da0ce45fe41798d3a05e4119c0bf234505e60b89207032e01d40028179187234ec6ad805903c20c44119844700863f846cb44479ab635ec0028c390d4a1a8c34f827b18de09640658a81046e2a1439c87e90df202b42a48ded1f7e37a4242848f14fe374c258846d14fa10946e042339ab60c440028c391af61a94350837d19ce0d7c11980db00860aac25585530ade01b4221c65f0cae1a7421484331ffd0aae34f8b4b16aa1a846f685470ad62d32119cd5b1af61a94351869f234d05e60b882330e763efc4278853107e2a0c02190370086214c18880eb1f7e481c0cb80750d4a1a8c34f852f1a8601640bc87e90df21cb422180ad088e2d1c1558da120aa379419d827715092d1e18880eb0d3a1a7c5a88445168e053c870806a888f03ac7df86a50cae1a84330837902b641ca221cfbf1c02193c34e869f0cc2124c22384431bba2d84214847d1fe6372c27a8ca309d22da20bcc0750e221ce4622817895073efc0028fc706221a7c502483f862205c4903819700ea1a94351869d0d3e09ec5b18deb04b2032c540883f150614bc2238d43015a07848be4b63800a1a7c7e38b631819214e18880eb1f7e001435286a30d3e19846128d850a5e3744429815b1bca09dc6828a8104b631840218097209201ac7dd875b192235cc6c184e916c9213e7df9207032e00146108d4d1a46358c02c84950a5e37444278c8780863f82427c0051842056c7df8d6301d601d462e80cb015a1bf43e587af03aa15542a6473b8466127c0b89207032e01d400286a50d421a7434f837d0e76307c6918d2719a6039c188835f01aa213c5a88b4b088a111c2978b47015a350c37b85530fce155425e871d038a071c0bd817d027a322c62c804b00d51cee35086a502e20df4119849f240e01d434f805916be154c2aa8c8701c2340418881e11ada35dc021902d209633bc6ed8d6119c20aac11b873b0fae1cbc8d2821699c3127c34e869f16a211145a3847d097a33843188b4508260ff467b85c119c9376e2498ddaa0971a7434f835f16a211145a384bd00d935de002869d0d3e305c620835f16a22d2c2228b4708fa12f46188b450a020ff461a4d6d82e208cc5af92070d421a941be849f0aa615546438005184a010c39f8d6c9ac307841888059032e01d46bb4d01893e154c2aa86a10d4a0df490380050d3a1a7c6108d4d19aa35841af80d5205a34045a88445168e140423e84bd1ab235541fe8b44a05b010c64f813121f934060cb807502ce071439187cb0dfa482c0564c8780b2065c03a86a50d461a7434f827b1bee0c440f08c87165a40b4629825901962a0c11b84471a0140b68168311165a1a8c34e869f06be46d45a8895518ae11146408047168e121c0a58fbaa05b001434f8c1723163032643c31100b201d4002869d0d3e309466c8c6101ce03240be891912c225944ae895504b61114223833b2156250401b8131190d37de0cb80750d3a353462e8cd502fa032c1af8d9b838a25c44b68723088e44e26aec6fd01592d7e35086a502e20df423186ff00862d7c297873f1b412d7e0218b5e98ef14bc5afcdd10e7f054c87e46ff8d4a1a8c34f827b0dfe0c4439f8b2d0a5e33cc8c58c78965b1a7c5a58a8106be0964629473f8d3e33646308d8502fa14bc4ae46ff9a9a317466a8d6302fa0d7c297896c88c7001434f8c21184a305c7e3831108c508ce0b88b2d0dfe348c18882330e7e010c7f08d2a8e7f) (ReplayFast.packedGroup 6 0xa2c0028c13214e039436b816b1986332c2028179195a111c021806902b632e20bcc05b0d3a064c06b86f082d305e46c78179014605a41518d6f000a30b407191651aa236b435286a302b637940348d0904ee0114021804904ae325c63384b51b510a8e0028c2d01c6459435286a3054612cc13e804300d2056c6c7417982d21b347f481690d9a038c05181790d4a1a841bc86fd82b601a400c86f9833e0bac09d46cd8d9a0c44051869f1b92281400287811f8d1b360b480a322ca05e46a780051842038c6ad8d4d0d4a1a8c0ad8de500d209dc02280430092323462e8c571aaa12d6243818108d2247a0bcc1690146459435286a302f20a8c259846304f912ce0748291057105e6074829102f20aea231c0432141111e074829122ca1a9435182a30e75110e0cf80c2855700a41eb42a3808e42820bcc00506e230a20b5c2910d3a170c319416981464594853816b02f236b48f4869d053e445425a8cdf032235bc06a91651a2a05c46d5805b015a1bf43e587af1b5e48b425581691b6905e635086a502d60df4051916502f235ec6738d5b06be0c4415587811be505e6051816b0d421a941be844302f20a8c2598311088e118c2218311088e039c8b286a50c9e197c3518fc100da10cc2d4872b095b079410644638d4a4594351827b01ce193c32f8fc100da10cc2d484490d4a1a8c13d869f1b1633e462b91b48893079410542a3814605ac35086a506fa110c8b281791ad20c4422382a308921a8405880b52265112603481531b4d0a8e60d84ad06223614679835f054505e6051869d053e44540bc44478d461a7434f804500860124640848712ba2584222895882f3028c0b8829f02d61a84352837d0886065c8b28d15214e1a7491680bb016a02fc25586ff183605e42238043187a1be437d87e90fae1c4439c8785089218cc8b2817102f216cc2e1846307f201b2231c6cd07c2375c31e8de08887459423187811b9105ae05184431b92039414891650d4a1a8435182bb05720dec0b590f104f9110e22180a30522444a37bc6f719d6033462946f781ae032463946cd892612346eb4443814645948539257088636b46da852f23d236d424a8cdf22ca1b5c0b88daf1b2a36ac5fc855b00b61b1605686fd0f961ebc2a6444381461b142218df28d8b028c14886c51b92039415d80e50522459435286a10d460dec0b586cd0dee1cee13e82b88def0394148865f0cae010c830806d05f610cc21485d504551b3670584ad1ad11b16051844382e244ea0bcc6a10ada1a7c02d8d591bba375c67283110ab621520b8c4a9231905ae023900705f644da051c171014633040b58179199a00146098cb11976481c7f484ab198a3efc661848d000a304c02c86a50d420de46f28caf03ba14042218cbe82f305ac0518cc100f205c465d8cb1240e05e465c8cb5000a304c35286a30d3e379439d8caf196609dc12b8d6682f332ec3628cb500b2331c85d800518261a94350835d06f2379465786cd190e31420b5c0a3198205c465d9207196a32b40b58ccd197632c40bc84930a0232fa0bcc0d50326016403c80ad0df61f5c3c286f702f2330a37bc4ab0d3a18f43188ccb0b6617048608cbe82d705c40518cbb0d421a941be8cb1240e32d465680d5198201e40c98059198e42ec05686f70fce1c741af816b199a05e602c869d093e18dc318829b0b6646c20b5ccc7195a03540028c131982292435086a3198615b42ad8b91038e111409e8b85197a1212051c17102d636b405191e9036234bc6b78005185a05e491f8db30e7e34246f28d8e8e7f12ac246828500b207742808dab08870e2c2018d1882f336d429781791b1d08de0248fba82f300146168de50e7635bc68486a50d46354413b82571391028e0b581711b5a47a46b78cdf1a5e001461680a3046e110c0bc8493248105e60028c2d01ce12c468481dd095603540c8828500b201d434e905f240a05e2397c29b0c7505e66a880d503220a1402c807502f202b2221c4ab088512c6023806c82f31bec3eb872f095605e211bc4ab0d3a468c35091328147337c0c880751b6a125405191f1093e35bc06a8059050a02b437d87d70e5e35440bcc28500b2426a051ccdf032201d46b780d500b20a146da8495015a1bf43e587af0a5e028c6d7416b82d637cc0b5817102f212c47df9207032e01d46c58d491bfa016424680d9015a1be43f48739046e369c002873b189508de0028c4b01c601d46b4917903c208dc12a825920ca31fa295c4a70bbd12c60b58df3096205e40b581710a551cee071807f0d3a1a7c0ad8de50e7601a2295d207032e00146258d491c16038c02c90470a5e374464f815b1bca0b7c68f819f03ba076410b85550e661ecc3d8854c896305e40b58171240e065c03a80050d4a1a841ae8379096230e469d8d7b1bda379402c90471a221b346438c6e89631a840b886a506f205e40b5852b09611b3612e80cb20a114ae366835d240e065c03a80051896382c0ad8de5208e14ac65e8c7e8a57347c065825d0a551b3603f80050d3a1a7c61280e302b63794366873b8036010c8aa82508d9b00140348c2489631a840b886a506f205e40b586cd09611cae13b90648d9b001435286a30d3e312c6b491791c16379429782771a3e095c54044b1800a30946938d4d10a62f620bcc16b1be605e40d684b08a57))))) (q (q (q (ReplayFast.packedGroup 6 0x7748cb8ccba0da085a62bcc570435331e07682ba998b108c1fb4cc389221e32660c1ab018532fe2b181d886db0db43594cbb805e10442368cb980be32d68ae8088996706b409d4cb18c461872657c57f0b5132b60a986fc856b0a5415a4cab852a0ae2651c14903a50dae1b582932299327e2b181d6801f0c4414584b50e6e325c007823c992f0c440cb816c99230d641658ffc86970d2c0614c8d852606bc6554c8b835e3172640c6390c6e31fe2c2861c98f3135c3ad4c778abe12da639c38507bd11660d5845898df070c0448c6ba1be1c7a633cb6107a931862558c2898bb0a847f34c598afe187262bd0c707c9314e38386f28b3f167c3354c5185860c4a625c46d011131162af81c2898f126c2634c418836019261ec00907bd30e63bc845f075930d610c8c318e6a45cc1f14c2d8f1a4222614c2a10c7130962748118813b02743674c21861a05b260fc06120da214a60dc6e700c1305e2548fc29827011c0344c0d870a0f825fec369060509e625480c284eb09e4358827497f30e3421183d497b30c341ae83509723038423e8096970b0e341ea4b77a2f608e25b7c62504f52da68e5806096c71dcc1b14b6187260e443354b5f83321e325acc2a106b12d463aa874a968f038c0aa90b494fb032c01c825d14f92cb621584b0950703dc53fc14d023d1cf639e918506851bde02b86f694fb01cc85b496180e62d6242ac05920bd1fbe02c90ae8137124c04d46c780b61b1a3f5c07722b51fa606991f48fcf01cc8af47df8cda3fea3ebc5e11c851f4e02890028fa31a7c80447cb891e40e23e4c07323b51f0e14490d48f83106c723406180ae018202ec05700b9018e02b806280bf015c02f406580ae01920b6c07502d9085e02c8216811701cc045423980ee08e20b7c07502dd05ce03a817287c7016c1f143e180b60f82043c073010d113603c844c87bf016c1ef43e780b60f9a1f2c05b07c9086e02c821a843f016410f421980b2086210ec0590439112e03c844a811301cc044408d80e6023211ec0770479113e03c844e847701dc11d47bf8cda3faa37cc1510df11eee3ef87c08eb31f7c3ac47b98fbe1ee238dc7eb0e351b2e3eb86ca8f531f5c3d447278fae1c9a383c7d70e0d1e363f391b88eeb1f9c3c647738eea1dca3a9c7750ea51ed63e887c88f671f443e147af8fa21eea325c7ef0c951da63f787be89ab1da426a47ad8ed21ed23d5c7690f591e763b4879c8eff1da43bf47298f661ca236ac7cb0da91e863e587ae8f3f1f2c3d547238f961c8a364c7e90d911de63f487788e4b1fa4392464b8fa6192a26ac7a109a91b563cf84d4802b1b5400a46cf8d9e0052365c6cb00291b26364801490a7016463546ff83221bfa427c67f2051133e03f84ce8d3719b434d483f8cda3f92406c0551fa91ec60738fb68f2703ac7ee44558102115204bc07b012d16ae33785aa88af020422b445b8102116a30cc69d0c31094e03f8252849701fc125424d80fe0932127c07f049d1e1603f8fb484a301fc12843258d3e0c92349c66d0d2513ce33884f28c3b1a7430e409580f60252049c07b0125026603d80988b5319bc2d445b18cde16c22d6c66f0b5916be33785ae89ef19c427b44f18ce213c227ac67109e9186e34e861a8c3f1a7430f46178d3a185a34ac66d0d291a6633686988d2f19b434b432b8d3e0caa193c69f064d0c8e34f83228f0301f47d1417580fa05d20bbc07d02ed02b622080ac8ecf05348ba4743808e3f5a002c00518811d060028c388e7f001461a473b800a30c239cc00518491cce0028c208e5700146064711800a30b2387c19f02a204ea380c19f029241e237fc07501e605ec0b646f78abe106c87646f18b1600aa36bc19f029e04ea368c62b04ed15b614380d506be0aba1f4c19f029e36ea1bfc7430e710dde0598638846b1ecc3b3416b86fe1aac1bb40ada236028c149869f20861b4407280ad00fe05ac00d813100d102b63688235015a292211ac0e520ca028c0d5829301ca01ec06180430cc6197c330826d21fa01b40fb812b005602541f483b3073d02b605180ad23f20d52056c0a321161b4407286a10d4602b46568cc7199a314436b8485198615b42ad84650de22632056c0a321161b4414980ad01ca08d429788130de31bec640423581761a7431b8e0a815b028c84592110da203940d5829300f2030c245823519a633cc66a8c5300b20a2429790590dae12a437b8ceb19ca02b4232838b0e02112c366c7690f2508d6051908b24221b440d586f101461b340d582930da2039406186a5211601e4351869f1a9e416436b84a90dee431437d8c8112ba08c411a8923210e09f409e86fd808e401a37dc0451a6d1bc614980e50186122c845921100f214bc2228d431ac631e402c828902fa03248559087005a420a368c1690d9b028c34f829306ce453c1ab44b58fce1c3a259c0730196097401c8086888f00543688732854709f40bcc0df057505c601383d682d71a7434f915282d3001461440a3a236028c0b48cc1199a05c465f8493071605ac0bc8cb9000a304c07186fc82f345948538cbb195a064c0b88cbf00b632cc1458cb501aa02b437d87d70f0a0d7c35086a506fa0a7c0bc81e520d2089a0bcccb522ca32cc35286a3195e09dc12b89c282d705a466080a322ca33340b88cbf0716124c14f8cbb1966) (ReplayFast.packedGroup 6 0x64c1a150bd850a2152363c6c7043142ee129824d21730b2c85bc32f064942d61c283fd07bd42c62788124a15f0f840558218983712dc60d8798a15b010c06d806aa1571234230844b07561dec3c850a79fde0fda852c4a907ed427631685850ba9426e05a80b30c75426623b9095871e1152848c1f10449422e2978172a1130374049439d89ba0e7433550878512087a841c3cd00a216ba839d0730cd541de7d68566a0e71294308839d08ad222e8399077111604544cd50778222045c4715073916a24ec0898ae2a0df089c01080c2a0d71f6c3db8594a0d31a7c19686b2a0cb135c343866a9ff31b047fc5061808a01ba82fc5750b2941660d08e0ea08b19cc3454ed78afa3b5a821c57f0482186281bc6870a0d0f662ba83d90c1115ee2bd86089f230edc1e2802a82e300640b84f0b86760d8a63fc08100fe31fa780c2a50c813bbe2be8ed987e2176a34ac6bf0d293b5e2fa85a89d1f0e2c8464e858042089273dc4bd0add187e31c861e9ceb0b64738c7530fca1a3a439c66f0c521aca435c07b00fe09ec13a86291ced21362cb87518f5e1d42421c2c102220b6240cc33d1f55204612d82571d09202673d82591e39200e2ba85968fff01fc43987ff02fa060474c47ff90e601ec03f8e5702f639d23abc75710121ffc08b88029013044c08888428eaf1fe44048115102106f605c80b70eae21340de835b10312176017805c9033007c05b813b1032411c40b807b00fa39c477387011e0120661808e8f102d06f642687571046007c05b813b01720d440de8e8f100d204e15d82748b7716ec33541bd837a205c29b8870837b02ec05c80b7015e020403f904b0d521af42a981d7190221740de8813102a20642a38f90837b059c0de485d80fa3bba0dec85d10d606f47854e8f82a20534434484d9046213429b905f101521ce03d807f00fa39bc76b81871d1d2136439833d10993a7613d80b9015e0aea6a6c4931a9939de00b8021041939c603d807d206d21a603d807d108b39dc8224757816e208c05c884520c2204c3ab835b016e007c4268d950276416403d8e711cee073c4348e939d9206047464e77a0863a740c08e769ce301ec03e8eed1d2639c44348187039e3b623abc8231026213433b82c9017202dc03d835110ba0cdc80982e120861d5a830c8451b2a14dc2998810a01f403c3f95045a08a3b6236fc2e10dbe1f9282dc01f002e049a422c1091046416c426884520b22d4282dd05b104614dc084880916a2417e19e8818a0b714dc4055059867a21ca82ac02f00be45743e44b518cee0b2416c8b5105c121a6434850b10d541366c686b2a02719dc16483372025412e33f8696a08f19fc35f8696a08b3a4c0c38e70a08705ec0be8e5ca073060473c50379dce3a1c0c08eb89e033a1c0be8f00a05b3b0c77581811d1540a614b81ed044d285e14887ce874b28e451283a5142d409e35386a1201307cc0fa866aa00f01dc141913087230e4426b83d70bea0f42662c38d1989400e03c84950f193ffe146819b21993fee0d3831f20553fce33c86b69fd703a47f3c1a101853f960748fdd8346030a7ebc28f05713f560f3824a9f8f038c60947ed8fda1f627d8cfb10d1916662ba85989f8711942308e5e9f83190436d87e09f7f0e2c249840b1a3f347c1ef4fbb8c3e188c22a4fb781d603747324d43891e101c6a183e49f6b00bc23280889f4714bc2254e4780a20492721d15d010d309601f8c249c1f01fc14c80c29c17188c30c4e07853a0892700c4151bfb13a428e4705882a13a4382805e9bef0a4c1ac47058e0a04626f9c105205537b61c38deb8d921b926f4c0550055378605a80b30c6d377615983310c56023c13d437f85060abc1bf91589bb70a0c0ef82570471375e06080b5044e006c03647c789421f1a6e9c31f099d0af606f8096856f0af405982b69ba340343b74dcb867a409a6e0c9eb0bda27926dfc4ab1f951ee60e787b89b7715cc2cb412981f240aa091c1290032048a6dac3bd09ed36ce35e87be9b5f13c46d6c6650b5136ae14c8358991b038426547c7872a0fda3dcc56f0ad60e04646837a87b316543dc87c6879f0f3c00e83d89b53038404b4da7809e11dc1c783d09b430f0427b4d9b8d82159a6cbc2c106760b826cac4d709e5362e1e385ae9b0b091c1944d838b0600aa6bfc29906ad35ee3ed868e9aef160c2c0802a9ae70cbc3594d6fa2820d8a6b6c3c109e135a612386189acf091c191431785860c5a6b1c1e70499183603c80770c1935863ee87c69ab71f74347460d8aea1832005c0590f12432483190cd001608626acc07b01ba030a6aac04f012935468d0845d071e122264fc0eb193d353e86f87829a9b0e2c2068d4987c2350e3b280609a7f068c07592469a77061c0434343850e0d7c1a14d378cde0832697c03501a2105c0304d278b0a185a11ad131046a0d0a691c0cb08d200ec0454d1f8eca017a68cc0430129345614a849f0c691b5e07f86d69a23069482b4d09816a02cc61485850c6d31ae0438c6b038534160728d0180923f5267cc14d027533de27983d699e7057409d4cef81f206748154ceb819a00ec236808a98b3188462c4ce781da0ae2672c03300c11bc62c686f08b9f17242e7866a99c302f40e94cdfa2e60f7a66ec29306ce331a66cc37506de1aca66ac49b07ed334e26b84f0999b)) (q (ReplayFast.packedGroup 6 0x491e1c7845aa48719cc33b8b40a4830f1c669523fa26a1d367d987db0c8e1d3291ec64521ad48ee0ff89caa47304440dc902497f707fc4e94ae995d22fec29b89b095d314c429e89aa927348e449c853715d148e6298853d126d48de0ff89c8a46b14c4483523389e20e847d85231871e48be02983d2a45b0424386522ba42e1662914c68322f1489e165834f06454886910853b0a7a263a912c543121148865ed8543135d4876342917897bf07fc51c499997be14c429b899897bf2f7c29e89968db31b643464fb19f62417a4e1c1ff1385268e2a085330a72268a6bdc2c10faa35ea45cc1131171486632686510ba932460ba8c91064d44f63ed81110bb9430607290c0a23b006c89e47698ed21f626c1c5730cea44721e5c5b10b560f2c6c15021866a408290bc75105b9485634183f10a0d483633a920ca427073c2b5521183fe2f4616082d6868f0cb41658347064926269088bd1131214ec4cc4bd18a7a150c5e852118a7e14e42a0898ca41f013404a4b819702150c4b542db8ea20b6a8f3c2a504ed409619d91e69d4340943454e979d2e3a840be8e6ca41b1794346520b872a128422b4b6396c61fda648c17519214826048827aa40f1a0c3355205a25a0b641608b00a3b7476c3475203817e0d626adc7610ce6356a8ffc027003a04928fec4bf018547ee08a82d8a3f319b435e86b2a3ef0c2c68351f58cf647ce19d86b6a3e31a0c28351df8d06177a632cc6522593586252829b04a600a422e457b8cea35842bd51c18bd2477c8e087f2a3df0efc76b51eb834a47a607f8174a3cf1d3c38651e38bda19028f0c7c50f9a18fa8efc6790d69477608b81151121476e2ee87daa3b300ac16987d789be19aa3e0c7d70f81474600e820c8fdb1fb434751cf897a159a8e5c75305b13e5e7cb8fa0a38f35bc7d051c58796470e10285aea3831f7489a51bd8a12142c4c251bb8d06180a8dcc4270bbe17f26ffc19d03ad33c66ff85570abe33c28dbc6730cee2ac26ffcced0ab637fa8b3c5090a162b5260dc0d31835372e33d8dca98d703246354cf3835a33ca37bc0d30ded449625291668da7125c369506b8bca41aa85fc0d5224916de33c85b6a157034c85f4811870e42aa404c81110113ffe02c8ffe9a87034c6a1409b81a6026a62ec07b18b9453e312914ea21f03cc887437380720dca88bc059222d430614890c0a117066484550658ce24192625c0cd18953fae1498fea9a7700dc69d4cbb819a32ea3f5c28b0fd51f9e01787e68897123422551b5835205d2889c03722253f4e14a8fd2a0871894821505d835641726ddc5e31b7546ce19d9014a36306bc5ac4c9f8346327a6dcc0e51b711f2606387c8a35b1af48254785852e1e128d5c0b3016a09340148456a35312ac8d3c29b0185469681b8700a3470a44115519f804a00641064d1fa47a000c0068d1ea33b03dc00c80271b2a0f528ccc1e50451465600683de9ac335843474d499a92086a8c9c6670bb546462bf86210b553eee7dd8618a31f0344363518d870a0f8a8c5c0e10131462612b856ca253129414d86150c691b1e6a486c6a10f0784843503980a2049a7cdc5330a8214fc4c54e939d263bb27cad12920723b6a602c0ed01d215a25e5c5ef179517ae2f785eb0be63012726c6850afa175250fc5e9143d1f5e7ca87d69c97039415d47d19ffa097c3e847c19f2a392c3e08e4c97672b4c5d9811712fd3e567cd8f94a30f28745e5c5f314b528561d483a714292f262f185ef0bda2f2a5e3cbc90bd22f1a8b1c02f22c5317606d8c5ca067010c2199032a303077414682169a33036c68c517f808a03dc0a58120a2fb079c1054129835204a28bcc66b16c245d62c4802a88970e1c230844aa2e30d6c1ac832d1ff945be2e090a4a2cf185422e516581ce10cc0355163818e390c02e4ca3833e0374651515f81fe44028adc6230b16114c30b48f791ee242c0ff88f899f303dc1728cf8a2ab1a0c2ea515383560d62319c1e5045918c631880c10c65453e1238276a293103c236803b019a123c1c290b50f0643243bc87990756143425b46d380ea016c0cc86d3216945161c2848f19d61bcc89fd0c907bd44ee024843100d544e60ea8ff903a541ae33a857320d61a32892c187224944ce379872704011b8637086b4a17b077485e512f82123652803d15922f6401a894c18702f639ca893cd9507a1449612e8086a2470ab41b2511b882e36f2889c1872225445e03b81e10d91444e0648088a21f00dc0c08118a21b0464883c7070e25314e01b80c918a5441633284f486e70974045436d86e60db23d6c7ad0a99440e0ee8216a1fb1a3481282d89ee7106c7b94f9b8816101c2068f9aa1f3078442a50f783fe0b743a8859aa19f0a2486750f5a26a19cc7d386b4a1e31fb489a50eda1c61c32738ce7122593e661fc86049f2f1f6c811870c9f2b3e5420d841d1f313e567ca841f1f2d43ae2be85aaa1d31814301857d0b5d177681182dc8bb3177432c85d898a7061c62950e78ce61ad2872c3390d7143860ff859a98a7022462981189a93004c0038d48a1bb0eb486dc7790dc94366371909707bd353e6a7808885fb1a0417e8694a1af1d4416b50d58ef20eaa6b9c69f1ae5432e1b090c78ee61fda862c03508021f9a861c57d0bb54306034801b044942fe3748787080e0f7c004805e8687) (q (ReplayFast.packedGroup 6 0x47a99ac285043129fe07b805314fd4cce07b8053023d4cc6804824aa65f128c84a532d83da170c113519ba3360aba995c28721094ca639181c6a64f1ba43cf851ca64b0e2c24983e0a64700bc02f5321816202fc26452598932496218ac2c906294c7e0ef825706fd4c1681a856ea47b077410c51478efe1bd27c5c047041a081c31485a8988b035c6224f099e123e2a14bc1ed052e089285fd03b008e4146059806898ef03948a34aa780160f84006c00d0026215254dc40318ed2296310930485c70164171474d853e08aa155c2ab0c8648f2155c74d0d19083e02a82ab041d228e25184548e7b1cf4452850b11451ed654e8aa70a1a229a39ec5190a262a6a11ac19b092208d2187c491033641420f1c30f03c61cf48ac47af8aea1ebc3da90bf0b2d47868f0860895e73fb4579531d80aa4af2646c47319194c6e35e8692a31f496c07f802aa02b0a148c7500f8cf6403c80a53199a7e126c28351af80ae46ba98bc07f00f609d440e5315892e42d2989c07f052e030a65cc49307160f7a0b7c0f3032205ba127c41508d232e20fac24f049607d430b531181fe46d2382c0310e094c3e1c283fd261b13a41d5530b8c2a47b2984c0e1093211cc04a9307803a1152982c57f0c314bd697a876ca607034403053018ef60eb297fc5851ad14046808912ca5fb46cc97dd0c725694be619b912aa5ef185422b52f58ebe44aa979c1170e194bc63038634a5df0b0c3255181a0460b0c268864a9bd737ac03050bfa4f207e411782769acf0cbc6b34d698c4a35a285dc29b201242ea223c1dd088e4602855c037217d268e24790aa9333268c4cc51c58c5647126b0c6151ac1362e3138d8a98bb06bc62e514f865e453a1b9c0cb06e534ee0648d3a974b18a45d252778d021af493b47b98d821ee2976c03d08120e142c992eb89d20eba974c411006a017a973c7310dd24b9602e800704314b8e15982b101854b86022806aa5bf045c89652dd80a60f4296dc0eb222135be6b7868ca5b30b0c96bc1111ce94b5614a8fe49ba3374495a52d3809201ba968d2b105714b3e19c90ca890f01ec0408486a59b3ea4959409781b6025a2c0c581077616a2965d0a30dc94b262e8866aa4df15142b548bb867222ea914c6850bb52e962c182030b552d0e5a18ba48e731a1c937473389ae48a2395c7390e661caa962c2c325893d3634187d69e3301f403f8ffc9cff20247a68e7f04ba3c6295ec08125794b1e19d833914e14b1619c8314a5870be4098830aa5630a3c14a8618903715fc2d592b100aa16a2399d067103609643994c4b8076312a960c347060d4afe0d280ff02754af61c7802a88b7116c2c0838f0b5d488e91180a287370e6c22a474f8e9e0b5a95dc29d044d4ae6150863aa56f3b941af8eda9b2f19ec6cb4b4396f20cdc5a152b586720d8a581c0331a852be63428fa90cd5236e58188da940f0ce457c49ff8062017a4f8c9fd140e0cdc50949ef93fe27bc4f84f4f816602c41ab4f2b9eba3cac12b8f4ea5671a1c3eb52b18afe18748b585aa9f530b347d44b91809e2e427d4c2cf005527fe19d833d13fd2fb614f822696a72d4c46b851917612d4e289850b11b12b563398fa88dc319cc37048db96a60cf4587451795aa236c28b8beca55f3e44956c68709be0b3c33552ab9c7a458c7455037a06e1a1c33482f891a30cdc4684d1f80b6347a5a4c05302492c1e5a4833d160d2c0e19d833916054aa607d80fd0cd50d2e1a4834aa54f189434e8ff888a312146a884511fd948ce26b9232a54b19cc27252a386763eaa950c7f10f6e417a272c4e51f612286950850f0a262282950ca910a36228a94fc6830bad4a76659850695bb2b7429a8af0a53709748b15299816602c41ac52978aea182293ec4a524f94a562a291b2a5270fc421d523f83fe48fa948c33b06c141167e09044a51f431c35b45f78cfa1af42fb4599877213c216dc1ff05b6166291ed23d0b2d4a36341866b22eb161c8ba528b8bda43d23f6c6730fd9414614380d920a1435e86b8598a5130d64150829d0bb14a1e8a584b68db317b436c528581b20dfa941c66722a9401e14190069af719dc6bd52818bc21efa93fd225145149f604080c2a3f70b048fd527b83fe275293cc5750c1549de17f86969ba3374416c51fd897247f293ac0e300e149ce14f90909f533ea434745178a2e2eda3b8c6db0ee140be220902ea4e30ab4506526f89ba19aa936c441074212026d5cf910b510c967fe8dab064949ae1568640a4d30f142d64a0f855a283a35ac67b0d69499e3f087b30b713b663418ed8a4cb455414f8224a4c70fc421e52618afa16b28b3c3f122a92fbe00d802907a11b6615686d895ab2b5446d4bc58a16143c28988d895e740142834ae18cf61ada56ac50d0a222f12477cbef0a3223a2284c8ef15aa2bcc2848ae491df23bc8b38515159d23be568850f15c1236e47788db0a12239a92fc2d30645497633986770cea2cfa92dc325064e01fc1694f8d80fa01fc1934f09a4b63e342af8f08a4b715642ab8f049f173c1c7c5855b1f1d0b4e16882d3005533361468ccca4b30e3c22b52578ce639d2929c5f30d21407e63c84cc89a31344324901ea197432c35b52519f8244d2927c5e90c7d47be31391eea03f407c27a51798d3e00ac1689178a49b07fc2f6923f8ce648fa925c3c709e1) (ReplayFast.packedGroup 6 0x5f40e15319a2e64d1a97ac07f00fa4b0619683268797189c1e5528f8c4e16a2882c3c7220a362a8e5d05f1f621ef432291ca84c30cbc13082931ffa069c06150458bda19cc34590450f5e1f8291dc53d0a72266a5b6cb6d0a6e14cc4ad4b6d92ba15045b2495f92be2db429e895c92bf14dc298895ea3d301fc0408c58a38718a41e691c2a39b091c197914f237b09f406f8094a337160c1018d8a9f330ce494792b4858f0b1c08682d89b3f0ce497a92b49823311c6088df899d345743e44cb7880e10449c98dde9823101c6ef4bb181a603446be49b1a39a175a284c1dd043510de4d88c1126da05446d18f99182226c40a8814f184e00c49b68da3027a14246cc80d300be1b8c37490970f3e2ec41d084e90a3a155c6cf8cb70a0210da65bc66f0cda180428085b3231a364a5d8c9b1182205440a78c27027a00c42848d9901a6017c371909726da46f2284c9b118224db40a88da319d22ec42748509085a36425d8cc11136232dc0e58151029e309c018813d0cde19c409893732632466c1048d071762277a8cdc28106ba09541588d6b01a2466c02f4f998cde19b47cc51bd9b4619bc33691bd0c0932de4d88c1102a2053c613803126da368c0cf8ce9027a19bc33681d7018a03740758c631b32106c02f86e30dca425c83a8cb709d214248ded3871b26123c1f285b30bf932de4d88c1102a204f488791eb196d33a64d88c11027a4db4337866d0aaa073c0e481cd02a2053c6d18c27006204c467484e9082a14743d2879f212e1ba402f809f01a642d46cc90771b2546e611f8322a1c719dc8718bd099d34dcc6d186550d5e36449cc83f9270e4dec2168d930502366424791e901a6347c65b8325032e0d4c6c64a4f8eca0f9251bd23b149d26c627389b085af191c16b49b1982226c4098867113e926c69b68a370c9a19b4338865313622b94283854521ea2b9a4d8c9b10cda19c451f49b18582304408489b105be19b40ae830526da19dc34687e10fb21b6c3aa82e1066a33a25d8cbb10ce2271a674c6a70d5e3c041be4bdf8cde19b42fe4bb18cde19c45ef4a3797624db43388501146e19bc3368ce9237241dc67a51b999d219bc33685591c1241de213860497e30df41824bb18d4e15ac2aa866f0cda14045d886051362304409e936d19ea311c6ef8031019e102c993805e9763304408489b102624dcc336815d060a1a9c2b585010ade12740d68555027a4db41fc936b17e214743cf86e9176233d46238031019e017a5d8c66f0ca21abc353866d0bfa2ec41be91cd052a477a5d8c66f0ca219343369077053a46e24d8cc1126da4b04608937509d24e6421881531b21142633686710a12045c8de89b10a1e2ec29bacc1126ea054c66d5375a6ea4e54608936d0abe054c6d18d9908664e66337866d0c094e5e3378047041a079c10486af0d5a43ec3a1827aa6f3425c3d253758d4e15bc608936d0cde19b49ba860525814dd6608936d08664b060a98da298234db435786a70cda4e5c0a0814326f2144c28c8c1119b633d460a830b060e0ba41be80e500e24e54219856e98234e5c9b693790a2614649ba86af0d5a304465e8fc701c601c49609395033e4dec0e980c127324b8c13f53998cde19c447b811113bd4e563388a36a583038c0389395273130469cb8143184e4de4289819f0cda0c2c338939b126a2b7c8f492c11822059c55b539b8ce20444482539980d23f1c0248d0aa72b32f47e38c551a3610cc2158d13229234329bcd39526f14e5e33884e7112d13563b28cb8802b0e2426a8014a6f71a9c9bd80c2a0ef1a9c64582a120ed4e563368513022a044c49e53939b9a01549be4df5850a3622678c1dd26692ec65d8811712f933a66788df519d14e4684b8776a71f123c7e7cfcf197137d62ac855f1be94e3623b83d6a6e310ec21e9371271711f46aa53898842109c6e64d4f819a32e42328d4ea70f368c2118d90a70b034c974538383924e062a8856a9adf19dc6b75319833e1934329931901854dfe0248b84a6fb19bc3388b84a6f7153c83b4bf18d4e15ac2b785511f5923ce3378bf10a2617b42f488f2a6f319b43388ae511ce04444cf5377933e045449e53758ce21d5a5f8c66f0ce217a42f68bf0a6e719543578f1903794db69b9936d0cde19b49ba81171b814dd633785ed12154dce336936d13d6045c488537181c2036c21e536f8cde19b452c536d8cde19b43388a390bda28fa9b5c6a7098607342b7530f807e4c3a94fd29f23be4da61f88604a3cf161430c4361866e3e7c1b0822f23cd1ebe15287aea6cf07fc155536584860ca29b1c3f10ba93ece0fc8fb2a6c3038c0ea52cda59a00aa96ac4ab25a907162ad81c4a6bf015c06882831ab929f61af828714f94d768cd9196812f010c04b535ba4460e3c0514a7f89ae365453f84f0a6b319cc7d853579b2a014c2785355867a0b241895353895648029a8c54306e54d3e31385b09b5311cc0258da8a5b701fc14d92daa69b0a3410e534b83ca0bcc70350dd806a0e1c23490dd2693031c03053478326035c8f253458536094a863d0c71e154d0e2b380eb0ad54d0600e806c94bf399c74a817d1d3d296652c8a5b0bc6297a99fca5b17f72fec4f54a598bda17a452c51338072097489983729d0b3a1406147478e461d1a99ec025023d4cee0178086a67314d44915337a552)))) (q (q (ReplayFast.packedGroup 6 0x38c9638e59081239849408071085230d631e8e6488134a048fb8e6b1cce496473290351cbe0e1420485b5050a3f1c72981dd18694b1e14a80e326c60aea8fbd2c71cc239b49d38e6723ee125c2478e691cca10cc3c951f781c6340472f91f71caa4cb485a878920c60fa40a782df1f8e440c72952c788564b1a9d3ce5b1fa63962963c0e3258d4e961798e5c8e4b170c73580b5016202cc05787251c22039c9ca935da68e3992392c1df03f2174c73085c31cd616cc06280b5006610340308d4d0dc61b94731873726ba1c9472c82571bb60804303886f0c7a0e3c732846f08ad4d760768e65006616cc9ae8d431cc14d762e98e6ca0db03b4732848f09222f147304fd1a0da01820f8cc4f189a123c2488e6103e239a25ecc28304ae4d745ec91588daf06640ca8e4f1ca21b5c7e88e10a7470fe40628e651f6e039c7288e111cce4e860a28064a2c3396c8b08e52a24f0124893539f88562c329cec42b0b8e375c1fb539b802e020405781211cc639ac03684331cca10ac9b68e60a72b0394061502b9c9e0c34815539380ee0a2c866538da0da087292ac2850512396492a8e56a70f085c83680649bd32d846f4537d8c7a39aa9b6d1dd01ae016c246807926da39649968163219a4dd60c891eb1c9d4db66828fc301ae12347338a9b02c61e62996c28105060a1472b8e55265a39b28c9c3e10b6a39aa7e8d1dd1cb2036401980610dc6425c73684a51972398a63bc033262d07be0f681e504ea3994247805b04aa3f4472880d718ee0cc413e86a903de37461b38e5a83df07b472b807703de076c0128e5d06460dec8c9828b205645a46e88e4e98ef07b40f28c7704e947de736829f0b86089c00d91f6a6d710cc038536386e2396a9a3c63d1cb14c5e06980609fa3396c736829501c63f4292cc5e101c60f6c2579259086a4b1e038928182b6396a92cc04923ef3f8472d51dd8806399a8c9c193032e394472782eb0dad45961758e5aa23b4474036515fa076394a87cc425100d431e03b90f89ff703fc7fd505b80ee01e472b8e630932383a684c46f24b12f162808e689743457c72d4b8d86d2396a5bac1ab16a604ec00c8e670806102c2048e651c2245947354b539cb62d3e0a98b4d9c222d0e2058e6686d32d0c728870f01fe393c0cc81971cd239741b491b11cd92d0e0c78191032a064c7278e691cba13ec281807d189e313473682a119160d6c18e8d090cd52c3603881531cb516ee2df85ba91c3108c8b745178a2e2d4c5e2851b0a2a2382580c53712e91466289851917d52a1659d8ba1066e2dd246ac8d5161a0cf45a748d586760ce458048d191a229cc53d833d151923469638a79066e2a120f8c4f909fe07c2463c84511a22352422c845118d236e46d8b4296172c2c19e8b4c86530cbc1944ac9971a25cc08b8ac88f6b1cf43da5055907a23a27cac5050cd53b3e7ca8ecf08d239927cac46d08c2398a74cc31104793a5e61788bd186d3a1637d887790ee3672740c66f095939fe00e83f69cdf345c21b8c849ba343443f54c63818e415257fc66d0616318a548c66d23ed297e0258126917b013c33786711179281e09e830a9387014c09348bd871e4e3245dce47117319b41858c9290ef10dc6494875886e380a436c6510c9a4d8a435cc3f086e303a434c66d0616309a42bc66d060a368a423c04f26f90ca619481a7064507260e4856a908b22ec45e483da3ba22e449f483b83f2453a41ac33906762bfa418c0e725c120b627483fd11ad209619d8a0690432cac5b58337171d20564ed89c31421203e54885411239201e024806c8fff039403847f989ae481a30fc6270c3d1efe118808100f601fc03e80851d0239bc222816710ad1a567ca8a5e8cfb0f046d7461f878e121a090c61f024217b42f98837104e189c8c9461f906214d441642fda18e46ca090c1211075075e1e08cd28243208417e80b9016e02bc011801f002e01fc01085e10242429c3ef87bf0d561afc0eb8c910cfa187c17f905b0d2919f626b84f1078221b230fc5e10f7e1afc3ef861f06050486940867d017202dc00f807f0bc2048434986990d560bfc0dfcc910379048633e85e1024229fc34c4121a50202bc05c82bb2502208400b801f02421d5c0df80210bc21fe4103886b0d561efa3fcc07b00fe09d440e882310e906fe05b80af03ae01fc3ff8e990ff2203c0df88148d2b02e405b835100f601f44128807107a1a54422482384b6096475248218bc236cc41d47fd8c4a31fa3a7c32d03791a5619c833b108d18ee1618dd085fb20ec17e85e10c3f1a0498d88310a6220d217ec2fd017202dc2f0861f10460d6403f807d06560c9c32e86ab0d25187e17e88071042209405c80b7061a0b2419b83510c7607e434a861f10d11a5641281b10e9e207a31dc0b905fa02dc1868351104a208419b80af057639fc98b461f82122084412881f05820b643a58fa523ea20f217ec5e105fa06f405b80bb015e02e42f082fd1d0a01ec00f801700fe01f497a91710cba199c43b86950c3e0c041b4863b023e207c3fe880702223a5a747c4931d1d058e8648cb882c305840b1908ca3270efc2434e7f80f601fc73f48778cba464a43ac07b00fe395c72982571cb121be72985931cbd21b643785e310ea14c4436486f90ee14c443752818d7e4a0230fc0bb0172020403f861ea64f) (ReplayFast.packedGroup 6 0x124424b8e6105ef173c9d190a484a7007c09980c518e6030c24f8e64820f181c0538e568157140473040a784a642dc12640a5a2ca029a050c0a101564e9416780a5189e31341458e6d1cae184c95940ab81420a04053c02504490296736802501420a04052822d189e313407f810305ee0bcc72e90bb2221029605384a91cc21294731838b095639a424f8e65014202ac07880270032007c6278c4d0b66170c735840507c21e0c8518319061a0b4c84580a5020e393a18cc0a1050200941298e570516417472e40a781420a0400f80250266030c05382531cae0a2c72e82270e4a4582053c01f050202840138019004a313c62682d309be089c052c5cb259102861408e6d014218dc72a82891cae0294013801f003239b40128c4f189a184c0538e690a064762053ce550512395c73686151cc60a3472e80a5063e393c18682851cb2007c0508feb1ca2495473280ab014e03c42ad852f21161eb438c40a59caa0a1472c8133003e0a04050828d1cba030c1448e571cda00946278c4d04a6133c30982b3255a0d42050ce550512395c1468e5d1cda0a040128133189e3134050835b04a60b3c30982f50fad028673684a51cc612a4730838b095639a492a8e650512395c1428e59051a397405580a5014203c40138019003e0c34169831f0632393c297908b0e261c6486486cd089e112c3038e5f0fa2394c0ee86cb0066384468291dd232549567368133093e49528ebc4a50c2211725fec13d1cce051472d8e5105d22ff28acc19b06d20ba472e4ecf87f2155c2488c731b731e747674c299852396425093b0985312846148e5f198a4df2614c7c71c22015c2488c7325d230a43738e5d17424e4c9638e6c97430fe42ab8c730332066c7278e5d17424ba4376879d1b720fc46144ba1827a2e82614c4a1185239b288bc0570aae1244639878d0f2a1fa46df8db8a2230a2c72b4fbd8dca3374213842d1cba398472f828d070a3ef472b81e1222e03c48889125852a39b2888cfbd1cae337472e86e30e6e04cc673825522b21fac8154fbd851e4eaa767c4b71b7f117c7e44db998e612bc7318ecf091a12da68ac4a902660a549ca8017024236e473541b7886606da656c29522212c36067814500bd0f2e2d98dbf1cd906de0738b0c82670f2c732813309224492099d3b70796399463993b9033e39440998e5500b2063c1468d5d0e4606b4734855b195a06dc0e34cad816202f41ae835f057639620dbc1ad036e39a2639c0d301ae475a437c0351cbd104e1fd8c72836f06dc73643cb90de396468a8e111cb60f2c9d68e6b0266395405881ab195a054c72e8e5300d20a340ee801d082608621e5c73522e60f2c9d68e6b1a2a38440998e5507f210a42178e611cbe16d48c6486fa75a39ac68a8e11081239440998e55031e0a1406a83cb07f210a473085b527662a9a209c5b30b6a3ef473043cb9a2a3844058806d003a006425893ad1cd640d44378e5f016e4c841e58a1d0826399a74cc4971d3239829d6cd151c2210cc0588b0c9a2b34549db4e99892a39b49e08e629a2b345473581331caa063c05e828d034a06b40cf8e4f1cd2394403a80cf275a3a6472c93bf27861c749de53c38266395402c818f20061e3473184971cda398421393c1872a45ba9dfc35d198d3a669d6819f1ca2033c0d68e69031e0d7c74c93bd838e15647334e99833e394406781a51c9e01d40d68e69026639541468059031e1c7c38e90d10f1a125c7368e991cc14ec67e58e6ca757097c6734d159a2a033c9d54d15a76204cc72a818f1a2a39842da840d154e0a349db4d15a75a345473180792762399c0998e55035a39a420f80650dce3ffc9dbc1ab1cb934560998e5527624edc2108e5f006a39b49de8289050a395c72c861507e234529ded3ad0266395402c818f20fe4ee603a81a51c9d4ede1ca81331caa178405f87c71fea16cc9db8e5f006a105c03086e32152433c72b93b920094eee8048252a773161430a85d6a76f02fc05893b4a76302fc05881ad1cd2125473193b107f2105c72f93b588de13229d8ce6d013e06b473484971cc24ec437193ad00c94ece24b9124a7631cdc0d58e5d1d3244960d68e689d3302ac0998e55017e12547318395034a393c22e91250c0e395c0f08e98a75f035406891d79ca21024708485581a2465a099c1331c22459442a4133a75a04cc0cf8e51019e069472781ab1cba02c405e805d0dc61bac39b874922ca089414b81db03ca395c72991890fd6475c72c4133817a02dc6278c4d006600d47298e5f03ca089c112868505e204cc6f451bf9cae394c72c827504ae270242ac0bd044a02c400d812f00d11b4e15c8e58836f02c405e813d275a3844034801b1cb606dc8df8e54836f399c9d68e11081239440d28e4f00ea04f40588069008e394c024818f051a07743698e6b10de4ebc42a81b71216498448653afa75a384409e80b11cce102472881a51c9e0a343698e6b00e202fc2d985b51cc210a4732863d1f963962369c1451c2204f489d8e5f00e210ac2198e611cca035c36953ad9cce05149d5c19f1ca14ea606991ae9a9310342da8d48a74f03a42215363891a0e1c2265341853e12a431a50b5891e1e6486490b4a58f44a472b4409881245941f4528188524d047de52598e6a45cc8c64409881239b28fbc4291cc9102672a91f71cd6)) (q (ReplayFast.packedGroup 6 0x484099829f17da18cc061849f1cca07bc31e86d28c6706dc73584b181ca039c9ae4343836e39ac7368d151cb20d0c0738c34868739b468a8e59095206dc73581210812394409980c305020a7c14d82a11caa395c72e81e1068616cc10c90f30e8a4624729863d23ee12c21a1ce6d1a2a39640db8e6b068630d22cfc06d1bae39fa1a1c0e7250106de1a181b71cc90d0e2048e5126ea10247288133068639649cd863308123944731936d0b3e3982319ce6d0c23129414a93948b3f0d0c72c80e5273d0d0e0508133189e31341a18e611cb610ac0a9878b027601bc05a84fd05ca00747f843438686397c02484311cb6054c0374343870a0fec247932d18e6396c02d84091ca2028409981530276440416f8e5d07be1e1c8649185219a0d0c03a902a8abb123c1fd8c0c800f398472a828500b631cc2458e6d094a12ac7318e6900f20e2c8ee9093014204cc0ca8e510812384465c878922e6418c37680650ec6001a26fc2a51cda129473184ab1cd247741c5807900b631cc24581e503da394c72b828321261b5c0cd93a486a345948d1422d99e639a20f8c0b30f9e394c37587490dc61cdc05084df1cba0bac37c81f1032639420f8c0c501660d441168f9d03e2395c7db91891ca1137e05987cf1ca6031409982e7045a3e740ed8bd91cad113e01980c500c10f7614293af014204cc37390f300ca1d8c0524377871a18f473588e11cd90bb637687c71d9e2f1210ec40b082a398472f849b1989082e2bf85ae82e70ddc7338e6b0b8239842d9820b01ce38441ee8e59093e396c176844f1caa0a1472893af028a167c03292e7202a1b8c39180a902e642a42ae8e69043a0d741af82df236239721bbc20b093e0dda227c0b30b8618e2105c49f1cd604cc2278e671cd6396c1ee8e5909be3844142805905da39449d7849f026605142cf80650dd21c8c105842d1cbe00d431986111cba030c31b807d0322393a31bc49f0266030c82d80ab20fd18460a286108c674ebc1508e5d0c23064c1af855d8aba071a105d3af093e04cc26688270aaa030c1508e5d0326082a26fc4330f15113e72a8445853e170c83742ed9cce03ac9d7849f089e0bb472b86e30e6e137c72a829f08890bb62048e11093e02846278c4d0b3e0184016803500661c3c72f8e5305da0b9421685a51b2a319a2cfc4150816397c73085c11989137e05090a910a60b7c387444f82664b6a222c1330b864c4c3e786351cae394c3038dda87cf0e3447043dd9cd6127c6278c4d01da0a541ee83e70992396c0768cc706da18ac15c43e78b8639540db8e110b660fe42168e671cbe00d472d8fd319ba394472e8b0d051a1b8c7de90a9247a394a1eec49f1f950d4602b8f9d0c66395c7298077051600cc83f42f7832a400a17ac55904170d7c0e34173892e39842138e9881ff03b465640ab8142008400b8023010204847318e6b092639842e08427214d029e2d992e6801b18549a2400b801600341f34007800e0182052d303000f001c10b40a1814203c40138c4f189a03fc08081031c9e01d405280a71cda0a54150829b053e396472e8e571caa4ebc1888059015639842808e6905ee398c8458495211d02ae0528e6d053e3954055829b1cae07840508019052a396410c85b51cd6016407f8e4f0542397418893af02020cac0538075020603c40128c4f189a46fc17a81730e2e1c548bd8d5d0fd6125c12a8e690416140c2cf42f5803202940598e6d053e395414a8e590536395c0558e5b03c2028410c90ef1c2201649d780a701fe393c03a82f50dca45a4249848f07ba398c73293031f7221ba17ac0a51cda0a54150810101fe0a6c1958e4f1cba395c188801901660a7c72a91bf0156396c0f080a1043216d473590ef1c220304013802521a21de43f5823d04aa181c105845d0b1e16947318e5f071611142008035075902ae0528e6d053e395402c80ff1c9e0a8472e829b1cae0c440f082951cb24ebc05380c100ea0284013872d21e64344866823d0926181c22e8e62814f029405980ff1c9e007c0cc81971cd239746458e6c814b39b40558639189a313c09980ff0202040c0538e5d06a20bd473185b30b9e029473042f58c22185417a866a86a302ac31b40a5803e04cc05580c3018a029c72e80a51caa03fc72780a109260d440c88e5108123edc8ee86c71c210d4603a87ef154e0b7c5ba431985d2396a17ac2f522e102ae05582539cc2041e2548e6c8157041c73280a51caa02ac245805901fe393c03a80a11cda12ac2528e691cc606648ee8cfc820f02d40538e5d003e116473640ab84a639b2053c0a51caa016407f8e4f00ea040405080f1004a0cd40cb8e6d04a602ac38a80a7091612a425584a523ca39847348e630d9a14bc845838b0622041c22740a79cda094c07f8e4f066a029472a8103020200946278c4d063216cc2e78e6106a2029c72b4351832e028401381e10622431c86784930e5a398c868845d0c0e08f2053c0a70c26481a18cc6391cd90bde8eb8f94815739b412980ff1c9e065c0528e5500b201d408181010142009c00f81330dd2357424580c3063239a417b848f01550bde0138101020639b437480ff1c9e065c03a80a1014a395402c82531aba007c099848b01861cc419a802505ee39842498e630c7216cc8678e570c2a029a17bcc4f189a0bda18ccc4f189a) (q (ReplayFast.packedGroup 6 0x1c843cc800b1cca12442ab84b706ee18f47e18e5f1cd6398c73682e50b820bb2005c0031cc214047348e671cb206dc7088007018a03ac7288145032a15640e38e5b06ba0d7c72e82e92531000e72c809b1caa0a1400186e3212e42a4137800b0796086400983e28017000c371909704de396404d8e55050a06dc00390a901423994077848f07be004c10b82df0e1e396a001c1b71c22001c06280a10266000c09d813d16a60192001c1b71c22396404d8e55000e031405780a1189e313416f8687000639a427d8e670816113c03080651ca600d405581eb1bd2397a001c285036e38440038497000606547288fb723ba0bc4052800919be1cd2001c007018a06dc708805700160f2c73284070005026e05081330136459409d4003a48a000c178409b800e02cc6278c4d0262026c73084fd0a0a424204dc131027a001c06280b3036e384404d86e3232e457a04dc131027a396400380c5016606dc70880a1212e396c37c8b4f207603bc65c8e531cc6465c0f885b3231a397c7368d090e4a185472b4007800e3984129809b094e07bc734409b82e639940db8e110136041c72a93af0266097c72e8e0f1cae02a42d990cf21521b8c7338bfd188102a612f8e5d02e6399405480071cc2041c72a809b275e06dc70885011cce39a45fe841b0aae30a41ee8e630f3212dc1bb8fc284bf094c003825f1cc1094e17a8e5700fe04cc12980c3053639b2129c00704a50bd60b98e650152001c730809b020e395414281b71c224ebc02b8077218e43342d986e705ca397c1c682f5214a39b217ac1b71c22026c0838e5507f20f72172c03508224c5a0b9c0a9000e398404d81071caa0a140db8e11275e015c099849b1cda05cc09080c30536395c03b82e5219a431c37385b31a5e3f1472f42e59cda001c730849b026605cc09080c30542397412fc501033639a2055c0a1026604f409d82e51cb502a60038e61036e384404d81071caa02840998c4f189a02a409d82df09fa14047338e69092212547328e6d1cc605cc05583952166107c14d8e5710a642a437193031a5e00b472f8fa9243a3f12054c0a9000e39840db8e110136041c72a93af027a14047338e690922399473681730156107c22c83dd1cba1c8472d815105ea3942003c25f020e39540038e650796026c14281b71c224ebc5a186c684bf124c12f8e62879716d4258425f800e39940db8e11026642cc5a180071cca026c0838e55036e38447368173053616d472b90cf0e6a42a48b986e307c60024981400787b6026c0838133000e39b412f8e5700fe469a12fc1071caa078403b848f036e3844203809b050a4ebc02b9245091e06dc70884070136041c72a82850ba2085c39a90a90dc64c0c0048cde820f041c14f8e6c820f041c73284b102660484061849f1cd907be8ac8e5a820f026c1528107268e39aa083c1070b8639b2083c1071cc2026c099822709be41ba083ce6d0b8e04cc254906e813739640f78e6b0136041c72a85c706a1041e72c809b0266097c083921e84bf396c1e58e6518e6396404d825f03de39ac0db8e1100ae04cc72b80770512433c83191250812030c24584a72262456473444099072170473643cb8796396204dc1ef0962026a137c1b71699026e13781330136487c72b409b9cc2097c0db8e111cca10247318d330f12418c2228e550512421c04d85d185be2e32222c26f03de39ac09984451cd910261378133010239b41f7c29501850db614b913704f909be12f8e61036e38446278c4d079639947368cab0e1212947318d3322e61bb417880331ca609bc1b68e5a879707bc25842f1880e4c5a12fc25f0e1239b212fc25f195639b212fc2f11caa07bc73584b11cca102412f8e610796395c03b8289178a108c72f8e6707f206dc7088ba1222d0f2e09983ef243d097e20483f903de0bc472a84b11cca31cc12a85b3036e384424783cb1cda174472b912904be398c72986cb806618ce26a80608ba339a463981b71c22015c03b828903c2374472e819b0c6244c43038b76881307bc1788e55056212c473282550b6639ac0db8e110bfe163c2048e61080e39b42848e5304be3f2c31884a518b114260ee8033262e080439486ea881316cc09981070812030a258c1731cd9102601183f685e316cc1a841ef83de16cc17881ef024204cc2da8e6d1cc209e614a8278880b14241a1c0331fa107be0f78e6c85e30d4472a41ef824206dc708813301fe0a5473280c318e6107424584a9094a39847318d330f1245cc83186ed05e235340198e53142e07bc72a42f18266048407f8e65036e38442528e630952398469991730dda1e24831848b083a31cc0f78e550ba24c5c0db8e110142313c62680350066397c729913703ca0bc46f441ef836e384405081331a921d8c03241b783de16cc31981b7080a39620dbc63303de16cc1a18e611cda06dc735812102661024732849f206a030c72f829f05360ffc1c28e551cae30c48674409836e4df20f7c1b71cd612c41a18e61036e39ac0f78e550b6a39b40908133080a396431e8e65093e40d40618e5f05360ffc72b9259219d10161a18e611cda06dc73581210812394409980ff052a184415d8e650186398c1ae8c73091e1014255838b1cd20f840ca855b0f0e43243918799038e12dc09e8fc30c6f012403441ef8686398473681b71cd6) (ReplayFast.packedGroup 6 0xcc47298e570a8a1aec19a83530e0a1fb44b889628e0b395c198832f1ca61aec1a985450e0a31cc3e98d95133e25c617491ac8fa71aac72b855106620cbc35286af0d763d3c0e9856f06ae0a4c05c83530d0e35fc09182f509ae13c45d08fa916fe19ac13a85a10fa51c163558e570aa20cc419786a50d5e1aec7a781d30ade0d5c150829306a635fc358896b09ae13c45d08d9507423ee45bf8109023e186c13a92ad12e207e42d0922b12dd1aee19786ab0662394c6eb86bb0ade3944091870516da048c4b5833919c23b244cf813f1b6639043b5c0e726d51c167838e9f16da0ce438246bb865e395c2a283311ca606c472c8b6d12d64ad419c876b1f4a1aea72ccba11c92365272bc6ab0d4a1abc35893430ad639560cf91389ca726b429989a11ca32e847228d94998b16f46624e4fa68615ac0cf81d29baf222444088911c9e46b453f8dd69c9f220c44787ef8fde31cc708c1b124dd37a64448dd78a66221a4cfc9ab0a66267a670cb6d0ce61a3c3ed9023225a3384639852705d9374629b8be89ae714cc49a496b92da14cc4b54d6d8a8222c2572c54115cd22de45b93770226044457248b791ce223c08b88b69abb06240c18d9e9ab72acc88c8aaa9a93044482a4d2f82fe0d8a68fd0e522a24b1268ac337062933f619c833712a5294e29e8a5294af244c29e8a5699f328f42a0890e921b150448649df91f215044ef42cf8cce0b3c6d54ce19ab64b1266fc90b0a8228e24d7c9af0a822faa3f7c7ef2035337608b88d29987330c4ad81151101330e08b8111119532fe164900e995f29fc4274cad851a0a2c7974cab989e3652646d01121c931de0bd92b498e70ce43f64a858a8226d246ac8d51509319e32e86550cc619a49dd4c4f823604740154adf83222b7a055c0eb01551fe633887f8989b01dc9af4c4181a2019261ac1a3197d30c623093629853107463b47d181da1f42606c6c12425104e2478412980b174c9a04c0381ca4472308c0810c210ad607682b48e57427c3954bfd818e4c8a5ecc02f26912f2624c8c8c978f1294985416f82f605ba5e2c621195d2e8626b9356971b1a7432b865f0c62176c25490052402028a5bfc0e127151cce338873296ef0fec8a24b7581a2353237bc1450ded2d4e06e8d54969f10842634b4d81ba02525a1c05120312b7e0649326899f056441844818ade1aa4240421d84b24cea0d5c07f03ce03dc028802b0532133c0d58d630636087483c4aa7809e0e3c23b83d294fb12649da4a17853618546b14a158c4e12f41df84808e4b1c9442749f98b1e17f2470c62b0642482416948c99f821a32463c57d1b1521be1f8868309ae141a422c773252120e63158d728157127c055482782621fee3988d948fdf450495a47eba68613242b347d79806059c4dd47d1893e13323d6c72d21be4d44259478b82b601c23c4c61d0c2e1d8e14d86388e9b01dc87f47318e0215aa0ecc0e903b11cbe07b929c8e53485c6dd472589ae3654278805307a6009c1c9838f071a141c0d6814d220204ec67c80a320c9082e310820a8e3300ec1d5914701111c5e0ff87b720460b5c2cb47158c861ada17fc2ff20951c260a08c248e0b044408a896a8df3170c3a646d7877e4d3a1d1c6d7074628aa1d2c0b319c10e8e1d286d70746287236bca150749026606e80988d6b4a8435a46d38d8241a2366c4970ab20f7c9bc851c8d8f1e0c37283df013e017a32dc337067a2dfa2e8c0d506be0c4498f44df8b26018c86d83ae896303cc38244a7892a3e8a227c2f1091e4362222c4a10f8e13f4335858508b9102603c8e8e833b1cbc95c832281f303e40ce817487bb03741edc04b01290a3e0608295051e3eea1e5c61d04fa129484c409b8bd6026a128c0290496094414d915a86ef011c03743698c4a091c197827c86ab15f42fa926886a31aac9c143198ce6293217bc54112f50bd6013801d023d0bb6176899702222b7a176c113022a24da137c49908e6468212fc08109463f72129c4bd091108b60ce9360843b162c39c42178d3a4d4c1aa421585824b5a0f8c6290b5d07be32d8d6c836f1894780827682e71894123861c826719c435941078922066c3c640ab85423f9a054c0f902e9029e42288c706760cf446440a5830e29f2050c0d71985026e5e48bc6801718c431c84a50c39001e05982248007001c0db8e11000603a4728800b028a399a005c0a11caa026c09882df001642a4003800301d239440768e65018a06dc70880570ff6214c72b83191cba064c9a6828d0b661e34736909b091a185473140a1a2ca026e00180a11caa0d44341809a8143001c00180e91ca20284730850101da3994733855f036e384420d8c05014a29441f88a1a814b001c00180e91ca203b473280a11cc2399c2af8501180a39a400580c5036e384402b85b31852398c17b821513f102860059097000e000c0748e5101da399406281b71c220284203848f19720f947368e630b6644a472b82891a3e06541b4822c8137002c84b8007000603b473280b3036e38446278c4d06a216cc84884fd1cc241b4840400b8dc6001c00180e91ca203b473280c5036e3844733841b2741000e7338e590136395414281b71c22001c06280030836107c7328fb71cd6002c728821d0e4605140534003800639842808e691cce06dc7088e590136395400380c507ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6c0dd81b902fa232c46788cd0006143c0b2930904d209cc5bf8ebf1d623a9c75d838703be01046f5435782460cbc82b81131d220d5c3628043000605f474d46c58d5615bc34ac0e700d11746440895b0a26258a1abc6af0d4a1ac40719138825317443558331065e0d5c6578d95021204a436286950e3e25b429a896918f249044b385f112dd1c7e29b8543170631e49208b7b0be22e4a362c9550d7714dc5a54695858604a46328b0117320c6487e45d186621536456892e888b15ac0a887ee881318bc69343a5974a36aa1ccc32f16d90d5e198835192d6150429b8b86867f14dc584412992e614dc5cc410b821604c4094416d9b2a2db2094c10b0d5604a42b7832f066209540b68151235907265548941022e2bea0dac0550b4a2fe20b6c6ab06a20d4c2b781b10ace151482b816d0392255457b8ab315162d541608677036a1fb20e4c1c904832bf429b894083930bf455f8b7912ca0b048e386771cea0424120416d836205b40e48337238e3bb497e87d6839305b40e48271966a09ae29b89528483045c6ca8820839331cc19c89511666059c776416d82da2c445878943155619cc3f682c3036b39d408481171b2a2c1a0b6c16d02ae36540da833d1b962b2476441b5973614cc5c7416d9dd63db4087833d02ce2e6a0b0c10f0f1d04a6197810b06a2415c0948eeb021604c4197810b06a2415c094816104e239cc1358edd007204f42aa833104aa0d4c776816d1db6064c635814d0d2905b60a8810a82c3042c098810b065e0d4482b81291dca155419883531dda3bac0b08151256d058612a8287027a05840a88eda82c3064c17f412982161aac094856b02c205447ae86ab021604a42b58151029e04c4380815f027a09c412a902d25550586085832f06620584098835282c3042c35581290ad615541988161261209a40b68151029e3df414381971c7a015c0688f81036701d429784950d8905b67c78f891ea6066429784950a9a1e846268fe91c81058608586ab025215ac0b081511ed9058608586ab025215ac0af832f066205840d9813102da1c047c0902d0a5e043c4ae416d8d56042c0d981290ad6057c09e82550e02053c7be8fb902da38f47b8902d218a3dd20b6c10b0d5604a435786a50a0a05b433383991f92473c222416d8d5607249a18f7d0d561ac40b641b382161aac09481510ad505b685983951f9240148e782410c3218bc66a416182a23a2a094c16102da3a2c08581290ac605b435581b503650bfe06a82af0e8e071a0d9c15d025a297a0b6c1610ac6153c2a880750252042c09e855502da015c0d982ff1cf23a7c984826904e609c452f8b7f1e223bec77b8efd01e23c340ef80331bda215217fc555021615442a7856302c205b40d9832f066204c40a6835300063b24134827304e217420d9c13d065e0cc40798031026214040de835305fe05ec06781b30e421c7c37390a300be1bfc0878e8d1f0e2dfc2008f84821f33f4087897485ff01d47878f07032e39e402b930904d209cc1388b7f01c2030c1408f111df63bdc77e8f0d070e124c0ef80d1211906ce0c8817b019e070a0b6c16d0216158c0b081b301e60cbc198871f21460bfc0bd813102a60d4c7098e4104d2325c713416d8aaa042c2b18161036604f417f819102f6070c06a815302d90bfe0a98e1e836b346473d90fa82db384c1388e3282c3158c094810b027a155419783310d5609540b0816d02fa06446358037005e06ce0a681531c3505b6041856300ea057c09e81b305fe0d4c7838197029a1a5474f80f3006e054c2808e1f1e1e015c06387e7010e100437790df1e1a12d47dc816d1e2233f42498975067e45a20d9c1310609061680589c282c304f412a812d1e0605f40c88c6b005a00dc0938ec28253042c09e832f0d5609546ca882719a604a42b18b7f14fe052c7758f031d1605f4955410f867a250a086c0c710b9042e72881850d760cbc35582550246395c2a8854f20ae14040858e951d9a01d402d810d0ade1a5474f930904d209cc1388b7f03223b447598ea91d6e3b2c249838b0506077c02080d502c2401a086c05b065e415c74a83310d5e1a943588255074a158c89c8fe91ab20d5c76980c501d2386c7498003091e3adc0178197050e23ac4b089711da1042e197905702460cc408982ed02ce3bc408583a51ab22adc1ab8e928217016c197811305da059c3ab905702460cc4355856f0d2a4c24134827304e2038406182811db63bcc7728ee11dba035401e81df021a06cc0858408821b016c08688af116206d40878408821b016c08b810d11a606d420442ed85da237c08b88b2956f044c19c88ad02223372456c5371589044e0898cc3115925c622f846d212a3b2a475c46512e117467548eb30ba23ada089c11102262ada0c2c3310d56061472747ef833e1c120c2c7ef0d760cbc198855120ae2bc40c28d490a6e23aa6a4c1b902222e6c0b38e9519c3048c5d08e44830b2bc40c2832f0aa2415c3f786bb1db6059c47581111d3e3c0c53f812295e30cbc57886ba830b0cbc2a887ef0d761abc35286b1227203740c24af18a6e2dc24b8c48d12c106162a890571cb2048c6a48003030a3a523f7c6bb0fa714dc57846bb865e0cc435d893f0d5624b449787d3127a1fbc65781228fdf24dc6ca8d728fa71aac3f74705a686074c2b546bb865e) (ReplayFast.packedGroup 6 0x167e23287c88acf28dc4f144ad8d4e159a224cda304cb09945e58a20844f36541ea83d10c4e43aa081c46d00760fec1c2855d27220eb2003c04702060794003813106ed08362468465096e452c045412b8e724b32081c10303ca1124256859f03ca011c8cc82270256083405c8d771f1512b62569199026211221d7c4e9007e0eba2e5c03f070a4baa256c0470959167e023820d0afa3e2a256c1e520f91126023806901661f3c08181e50892170c2e58f8a889312b42cf8448895b42fc023806901661f3c0f285f504191126023806901661f3c08181e50b9a3e2a081c431008e079410684490206011c0578069053e04c481d4103876e112414f903b03ca2fb42e584ad008e3a047c8934b0206028c57c4449808e3a040f288b30892089c95d80b901824d6c10685a1255d22ce0f29199084a011c10685a122a912b60f28047095a257c14b8225018208341c788b292bf0e3c0f28047089240a411380c1041a22ce1df88a508ad12b645983bf09591126342896b084a011c726895f0baa112431586650b0e33da4b5c04703ca1bec05780f71f2208324afc95f095b011c256495f9c9a109476b44cd998e0304266495b88121e2210bc217014523ae34687db0f8a232412b860a91bf05cc2528d68907701341064289854a20ea0e6c53b244903be0e680ee847307841448238919f05bc9658826919b01845ec80310005232e197824716dd22ce25290948beb17d472648b1894a4bda2cfc42b273a171c014859f0166089a457c07f235122b603a8b5e82c3101c80a410f82c2043c4b2488f8b161634627460988c21822440c32d064521f67d08fa723e9001e003806c90bb49ec4f648558a8614fc4bc483d80920f5a411c82300050c961a982d30649209e01880cf027e017203bc07705064332266c0ed099917be5b18ff287b317bc1ec47d7a49619946c5475d877e180a18acac5125e059c559410b862a14dc08583150eaf14f45214315862a241a28ad2b1198d0c560858531121109c633b90fc83933a848964113862a072416181130a2a09c487e8537063109c62f982708a2b042c48483150226072489687530fca09c428a925284e31d5c138853d0eba31e4298853b13151d76298897a8eaf042c4cc875712fa14dc5dc475798f249fa35cc38d09e10e664128b5a862b042c49c42fd8bea43aa138c10b1331090629a898c83930cbc085895e82db0efc10541299f72185a089c109021636544cc410b821604a40e4824102260cdc0b681091b2a1ae43ae82710ebe0c543ab82fd09ce265a17ec33704e21d7c18a82c90732149c17e43998d560e623aec1091b2a1ae43ae84e713411d760848d950eba045c520475d8eba1e86572893e8ebb0cdc138875f062a1d5c27389348eaf05ec80946b98212365435587a10d722fdc08b89ba8d731ae46cf82fd0eae149c4d546b9866e0b241ccc1b1073105b6120812902260cdc16481c902da1e8416c874b0eaa1d7418a8d970fad05b6120812902261aac0b687470d7206c480946b9866e0b241ccc56b0a8a403a138c6ab0eda1fc41b18e1121c905b619b8b508227090419786ab02260724094816d04e20e641398d950e62151419d86b921e21fc481185f30bda209c0eb92051575209e3868ab484e32de455e90250e1a06c43a5856b1f4a4a520b6c32f021205b2120c12902260cbc08581c904e209023b0c53715f909c613887610a8a1fbc4138c8d12a214dc59948278fde04246ca883d022e209c594817b1a3d1d86355856b03621d840848d950fde209c41ec4e71291209e08b8b2302ce367a3b0c63b0fdd072608981c904e20724094882713da0b244898a4d02ce4be43b0900d05b24b7c0848d951481209e0e4832f04e72dc429b896483930cc435581c90a8a09ca3f6cb250a8225323e9c9f50a8223ea0e4d1ad14fe0cbc09481c9067632fc8d987f12046280c47e92f313b1072619781130252042c0e48b6d0fde44b43a5875d258a27dc0b387d2839307243f687ef955e14dc49547ed89ce35744a447d38a6625223c7c07b04e9044e09881128eaf059c5f3811715dd11164888541147d044e08584451ca2044c3ab88911342144c4dd47578a8237422e8c83d20aa26840888ae68227042c0948113088a39442e888b70eae151419c86b90fee1dcc95a8141031237a23abc3310d561d5a2e8c11302520cc408584451ca21aac2e885450eaf04e438245d18f1e1e842e885130eae24d23d0caef0a6e24f23c7cc8d0f1e239c2a0888e8f1f323431d81b9133d1d5e19c81b90a6e2bbc97d86b8888b0d5c22286c48e8f1f4c49f46c58d8a1c7e2a0853313591b165f48537134111160858113088a04a22e8cd6d10f9111622288970a8221ea222c123235a36cc2228a350a6e2412222c4450a8223e2222c3390d56045431d81b1028a15bc3b582e91c31044e197811306ae2db2139c56704e615aa1abca7f235909ce8d68c9f0889044e098811284cb17b48c341bb804e00740934165925a14dc55c411386620c2c09c81311ca21aac198813102161c142a7832f20ae04a435786a50d62095409185d102263a4403a83571c2e015c0b2856f1d8244e40698f4f01ba03a475c80031d6a065c143802f11d63afc6a8860703760994758823b21a245a424785011d7906ee13a8d611d8d059602b8075065e174408981230ac6)) (q (ReplayFast.packedGroup 6 0x16ae08982230d1217844c08a590c5219f2089c223022604ac09085e107e221bc331849d035a4a246ca8ba119a61ff408d935b0e6512fe3b2932482271a2409583050446044c1f88981097218ac25e84bf0b9a1b0c1a985ab1b1e41322d3c3f1174a15f493285a68b9b1784331880f04661732407c32f0242178494491b90185198e32a86628b9b4a0c2ec829706510f362e683cc8a7714ec4708bda879b24744cd4315862a356a103c3cd040d146628c88ec8ffb1a0c1f884d70e5e3652395c72b134214fc4ca472b8a82150c5ea46859702150429f89688baf23042a0887e839b0734514853d120517362a0853f131d16ae09589f1025627ba2d4c5a9163a150c4a445a98a8214fc4a345a78d063bba2c0d23b135d0b365178543121d088e11185d6846b1a2411a42238be61784111812b0d1208d41668340876f18ac09942cd8afa0b321dac5510ff50e962a18537163d0d56091800285ef1cac9ad42e78cee0b0408a85131ce90b361e3928e825704ac1da866f0242178434381d709ae2e842eb924b09e215f41dd8af90d3a491c0518131101e0b9c3fe412b876a04ac4be82cf026222742898115059a15fc31881231da90b36095897d059e04c444e81150a260ed43378355059a1a8c31092ad0c622d2476a42cd876a04ac2eb8355077e0b34337897d059e04c444e81150a2617842d589770c62491c4b3833501460bda1aac12b12fa0b3c098889d022a144c1da866f0bc22f142d685a90c621a8c17bd2ad1c8e3b52167c5e914750b3609585d7076a04842f082cd059e189c2f48289945a14d4523412b876a1784342857d0256088c14486210b4e04c42c092928513088c09583b50afa04842f08289026e0e92144ced700aa1732111c5f305ed04ae1da81210bc243ac93086a305120d541db8fa90afa1a1433781210bc20fc40958223218526067cd8a250a862412144c3b50bc243ac31385f3051125f62f489e6913b17a444e496795aa259a29cc5e914a214e451d49678bd2298236fc0b30182132a2ebc5f3143d16060238069000e37842eb43cd80320f344b385e10b0219bc09085a90cca197c32c86de92f704dc08f49778d0e19bc09085e10d3a15fc5e292ad074a19ac1e2881b22d60e6c25286188b9b1a1410385cd1ddd259e09085e10b6216ac1e68d76928b0f1c6d6924a91db23b428588e29263402413b491d8a862f4a470c53f17d507d60fa861a919748dc4f04347a3d60d1a440d357005513d602284f487870f0c21f804509ed218617c834f19812156085827c9093162427984f10772313a2c4c4d909b6313c1e484f68b0f16243328587189e13ca41dc277107609ea408c5f114b9203e33884f326ae41840b48af88dbf2d0c27a43b58bda0ed20e8cfad03a2030a1f7c4ab07dd0ed63448a590d12099409085e107e2337c6698ba1076a04dc01591750dbd1ff65c685d68dbf088c914453b8a7614e45e94525928a150c589423584ca08d226ec4dd251908d611a896714462b943ed87e10f6e1f1436d86df109215042928a95247e27a236fca23046a259c36f82c9101e19c442485430a7a204436986230ffa48fc566480f90921504407923f159d2126498924d12391ff648e8543151d0d06545897712f50a265598855174d08d65118ae50fb23e943f086db0fb61f143db825512ce0b2436f832d06ba1a7c186823505120d0431586411306150429e8bb517861b04099434186822eb42a1898285131f8436d8625051221843fe884913021b4c29e8bc090c325f436088ca868319cc9458fb1100649e435b929723c618fc24881df068203642308861200d1ff61238ddd0c4a0cb497f87fd0c5a18bc64091e30696114c152888111c24b02465c247065a06dc8f18fab054a0cd4465837d109701345a642898fc21b6c3ed87b71b760a248f14849848e0cb432a86510646237c6b483490c711496339928b1f62200c31f92970082149211ac30d1092212c8f18fab21ea18fc14380d90469259e1328a2315a62c5c160867321fa04246ca8bb28dbf2ad436f89670bda25fe4bf85371775259e95189670a6e2dea4cfd023130f48b46ca49858e1a2b024abc513133d0b2616489850a6e2ef2164c26512ae2ad416486df930e14dc5df42c9867a0b2433b86df15c92b2608b90fc85ef0bdc564897895cb1a3489a867716352b4615692909593150429b8bae8cb718b431780c287330e6458283990cb62d12412c62d213a1284693439987320cdc4128b1a957b09ec0f5883a95770a948a74ab789b613ca4bbc53512ed2ad64a285371629255e4ab853716ad25f64be85430a7a2eaa4bec97d0a7625da549c0b31fb5074e05a80bf03a52046568936715250a8e15182768b9f173c85245258a4a20420e8c1d10add2ace2a0853f12ed0bde29982f68c831b6c3d786409517150c29b8ba8864f0cbc1934a37879a420c27a4a218f9a49aa3b8d1230ee249aa3adc3dd023e048c07e875a93eb0e141d549d98582042487e499f822a39c24c6ce1d1c7e156c71d498ba1521b8c9814971891e0f7a138c2c104e125ae0ca81c292bf15cc93348b38ae6178c2ca4327848e36141938667059606bc5ac8d688f9f19ac19093308cc7199c32e86630cd2176c93992828e73185c30e829b26610a6614c8c668c1317e41e086930d5236ba2fac6090c7d17362c181e50b55) (q (ReplayFast.packedGroup 6 0x19dc04e81130d1a1f8407a801f071200543208ae2802b19dc089868d0fca1dcc3ed9023027a1c343678189002a3c2c5f9401f8216135c279935719a6007c1dc82d3048514961b18f0b104109f603f807b04f913ae87d8e24871319dc34687d90eaa0e2449a409d857a044c27585250cee027434687db2046175c36a854d0a82484449744eb857a044c2758525a48219dc34687db20461caa275c2bd022618ac08586770d1a1f6c3f09023013a15347d8852509ca15042758f97101d14963208b88857b149415e867702261a343ec8fa50fb6408c6ca81090e1a47d456e468585822b22292c6851b2a04240898524911b150c29a896c910b47d44d04883a3ea2daa43fc6770d1a1f8436d926a90fb43ec682827e908724cc29a89368d9f044c367887d150a21f45f94243865e3c641218c4e8ffb0cdc68a817b1add1cae47f89db25e6282a2c4c61f2336162492545d794d2246c9798a868a9b2b1c4b792f31711149633b868d0fb6408c386854c84870b441218ffd065202a2163c62721d24d3a07ac89701ea0b1c462851b0a262c645938cd30ffa075c1d08b3d20d62ce2163c0f5058e1494472854111190b1e07a88970226144c1638b8b133a06e46b7833b17e90b1e44b851b01ea19dc08982c70d1a1f943b985d713061cac5e645d799a60e8433b81130d1a1f943b987fd03ae23d483589b30e56301a163c0f516fa1ff46698ba303ae0e84163452581ea12ee33b811309ae13cc4ec89e8858f41ac5cf40f581ea12ec2eb80f509760b1c92088bf0a8621fa163c0f50976044c46184d71b2a13c416388aa897703d43e988970a3603d425d924103ae149225dc8970a3603d40898cd3074212ec58b9359163512ee66983a118f21ff492e8fb1097518367d891cb0ce62ac2163c1090742472a07ac1130cee0b1c30688430d1a1f647d280f50a8247cc44848438c1a220c16388d28c1b044c44b82c71086225c2898a0b058f0b1c306924105c51836163867702261a343ed87b72046135c6ca84f102120e8438688b485c70b8c2a1853711b90b8e444853511090b1e33b88970226146c16382e30d1a1f6c3ec90231f4a3654084870d03ae2532171c2c7112e146c33b81131b2a075c084868d0fb6408c4c242c78cee044c163868d0fb23e943ed90230f6e334c6ca83a10212417c38691f515e90b1e089809d8cee1a343ed90230f6e334c6ca83a10212417c3868ac6802b19dc34687db20461c34871803d0fb21d5416082e30f8a15d43068fb103f602742a087d5058e14dc00a48438a2619dc34687e50ee6210c49a81b91e162b9a421c5130cee1a343ec87550fb6408c42183899b2e268207ad1f311d1027601e868d0fb61f142ba860d1f6207ec3ea80f50712027461248b5a0be22d24b3c67712932524346494da3ea2b5a4a3c05122f9225e44b88fb0a6e27da48ed12303121c3244bc91d022619dc34587db112e2252469c54111a5247608989470cee1a2c3ed9023123a277a4a3c94710fa27b433b81131299251e08986770d161f6c8118946929b1a2c4a4c99f0fb5251e4c389da912f408c4cf891d10f64bcc44b491d908647ec48246cf8cee1a2c3ed87b71006417c3e287d90eaa408c48e86ce8903334c1d0905f09012516920890c861f0c3c31f48f5936e23d43958c08923b3e843ec86770582138a36acb89150e484456146cf808218342ba867705821c340fd8d7b05c60e2407a86cf0daa14a494b4919955a2c949b38a74921b0e944a38535129523b60c49122849f031c127421d818e0872460c3f911810a2e06b828a838b035c0e248e181d630d214cc31b05310f2e1e58618888f015c83f405980b2111a392c67f0e4906ae83381aa89bf00cc26f426180f60982127c03b049d113e203844e842b19dc10a44b1828612c2050c1950141230620e8cb6913b18948e6428b891e2a6a0e2c1950389078e14581e290df3e348c7481b8c42206a422cf8d24bd203e497887d127d007e03f801f016e02e464847338a6e2b6a395c1b91e151b5e02983d68cfb44d432087e089c715d47d884e30c9516ae4da853717fd15f629b8aa48903253429b8b2e887f246429b8a8087870ab442242cf855a455a15ec1130b521a14951872a84db29d42a0891684470cf435b420784da0af2089c2230d120b3c33e85e1059e081c1118113078610fc2f685390b5615f221fc3bd1b6a10fc21a9005168e120233ec1d714b115f63388da10afa40c40f793368b5719f46d083c10d5210fc0aa856e859f16ac16785e9121916ae11185ab23de26022e6c6c1228516ae2f68cde876b1b040e78e7a840f0ed4103858383ae088a1dac223040e17b463c9220840f088c2e6898882270ed41118733077e178494785830dae189c0898207076a088c39984bd0b551cce1da822303ae2602361c5d9120614d448345d98a86169e29b8a268b03160449a853f126516062a0854315b10ed611183b518f217b429cc90b0a8628aa25dcb210a8625321dac223130212f42c041138a72088c25d81130d820cc409581210b4e0ed43fd92e30ac629fc1c045a7844614e425e89808a73088c09585e10bb2169c0eb85388bb3088c2c08c790dbe04ac344911514b20fc434185e122aa48642ec86650cbe42422e6c5810b5747bc29c45818bda1602089c2230d12178408985ab0c5612f429c894514b1) (ReplayFast.packedGroup 6 0x27f44f683a9041a1d4487042ff879a0bfc91f858085ff271429f89c683e319cc27b810903e10b8e4ea8a5d26ce27b2144d31907bd08be053822e84631c5c2d4422f8a720a246c185d911ed08364ea8a5d242227b2077c4c300ce03ba0ebc0cd0419074e09881d68253074c2a78569093e04a2105c2ed1111029e053898103ae04c405341d79b2a073e5d0897a815b19dc34240a7930207340eb80ad014e1734606849d0992365408e9321015e02cc0768a83039e1ee40b5832d06b502b60eb80ac83e31a343ed9023126902b605683410a360b8a056c1d7014e19bc105822f066218a47fc845b0cc2197c0518a3703e2410403788d31aaa1d0414b80ad04fd08be48e8689060e3e0c053866f045e1b4c2d18cd2845f082c48e86910fb61d7c29284e3059a08c417f420b923a1a443ed875f014e1a248c8860304160eec11788a518b218b422a422f8cde1884369822f05ff2464486935509c508062a188f8814f163c34480150afe082c8c8862107860954053845f078e0efc18286f9021621f417f831306a622fc7938f3b1c6e077401982010e4e1bcc3e48e8716fe3dac20d8508862700541e180a704161884085857f238a0f1c8f4891d0cde0bfc1e5889f045e1c7c26e82bf0d221f6c1e2875f06262db238fc01523221a243ae820a878b00542bf820b0c420f0c17f80a7078e230a17fc32f048e0f2a0c2cce9021905de143835f05fd029e1e18255002a18848c8820b23d219bc2c78689101e0d4c478810b12760c1437c8177084610b421883c50e3e234c41082450a263e4409680a682ef0c14407835304aa2fbc0c2900b117e0b5430184dd0092013c0bb8eb91d0e3b9c71b81810286458a49dc3c3021600541058621232215fc8f4868923860eec469824500560f0449d48f1802a082c1e1880f0afe188408583cb045e247434887db0ebe23c249dc66f0d3a15fc6ca91bb2551203e44e804f06d10f0e40783c3118e12ea1e1c91d10ca44d43f2890d09820f0c29248659466150c489480f923a203c92e868d0fca1dcc4328532926b243438685a891e323c448648658d8a0d4456887d2901f00548c8820b0d122192285c50b101d24868f590b68e3f38dc79d8f6b1e4e1c7c28448bf917e0e6248ec5e12322044a48cc9130a6e293244fc2450795143652a889f0a1a28fa484d1fd0911204e03f807b015e02e4409485390a608e68698238813302648c5856e920b01247f09304810b2444518808513a50ca619481748b5f1aa42d74207809a081a43cc879135614d44c948798a8614dc5eb48719f5a15ba432c3c10c0512ee25d853710b3150451a48418bc22f14089461b848e186a3dfc879102e216442088650f7e21c247ac24511a50bc601982f091e3138c7cf84c091d3208c75148ab8c7e40bc2bd483589561e22240c63f095e1202299c5330a8214dc54c4533924214cc49146f1915620d4585461b9ffa069c054435986460d640d3c323034e3ff2307c58d0de2183c03f861a91cb030490142518b16094445048ab96e62e7419b8b368c2702cc05a86388c1f18c437886130c1e02e4455439d873a1a748d048d3a37a09da462c5fb01363e4a461c10f0a82208245fc8db0a1e20864108b0706720cec57d48b58d7a1a5a404c8091ea907d61fb90a50f8e03040fa46198b861862455c58b0c363fbc31c48a188a632c2407c51311e11a8e351869d01464d6c4074885910a0fda26ec69d0b0a3d3426e802a912f42543c448918d3a16143fc451191422a7428888a6910b02fc83c40ab870202ac1bc46f9852e1be44524407880e3892441d3a9235e031c74445b59e9616d47bc44079e7e101c7a1400b8016186230dc6190c360204378487f81924212421cf151cfa096c797480f891246823f6c0b3017a07523b4c0d1050a0abc3a286e721e64b92399d1d303a91cae150910a8e3f1c7c71d84031c711c7e2058f728dab039c03846cf8c5644e2306cdb309ae365433f8cd308461cba2ebc7690d1916a642185430e651496292854d8a864ce2292c91f0a6e2a5a271c4e309cb150c29a895c89c72d7429b8958898322345c1853712d112ee4838533120912063db87c520be49b494b42418a6e09021c4c9090a6e290a15ed2c518ee44b200ac015057a253c29b8b30857b00543e98015128a005408982bd167644d43ed87b709021fb215ec113002a0af41c484bb123215044959367122d12ee315810b097615044a992a5208912ee33e8b2a8713044c00a85a9057b3654669810907421832121d049012613042b741838c3e44146c5811b023a35da07ac33d1fe5027603f807b1d39005600a89e9058219dc08990fd0976243c08b8a3c803f060c68a4015813a007c00a82bd248219dc089868d0fb23e9407a91f50a8221fc49440f58cee044c34687e50ee61f647d287db204647d44428a9f123a2b9a00ac0f5013a044c27182430cee044c34687d91f4a47d4442801515cd007e089809d003e0af492086770d1a1f647d2838923ea1c7a1c4c6770d1a1f647d291f51481007e00f809d02260e2433b868d0fca1dcc3ec8fa50fb61d7c2718883110a34540bf852489c719dc34687db2046135c2798cd302120e843868fb115d614dc49d401f803e0e2604e8113048719dc34687d91f4a150412191f51369090e33b868d0fb2138c27282c1101d007e15e862b0216)))) (q (q (ReplayFast.packedGroup 6 0x14dc44c42e183fe2252167d39113e90af634e84de854b039c24442738cd24d5a011c01700460f54243426d80fe1e3a117c5850cb6459a111c8350c2d08068ae8bd882ff142c47741658c0a380a099c02923a1043e10481f0815b17b4056801505fe043c099816526ce05fc87181f9036e10fa0bfc0ad002a043c09981650cee02b434693670fca1dcc00a82ff21c609c40fc81b702fe14dc0c48f0b151106de1978247229e0da422a807b01220b4c42288e5045d05fe9b386770d1a1f643aa83891235059633b868d0fb23e940b287470cee1a343f287730fb23e940bf8537158a4a4419d82a50e2a3ecc8a7417f8cee1a343f287730a6e2b1494882ad14d5059615e892e8267043c3f78133044602b408787ef26ce04cc19f8015226a1f6c3f290230ee605940bf82ab031207e455d836482ff0b6416e82bf03f20b320b2c53714ed04ce0569367002a0bfc4a1891712a6202c1239135055611543f281f90ee60c52087c0ad02660594087867704e21a343ed87e50ebe1dcc0bf81b70ffa09cc0c48f0a836f19dc34687d90eaa1aec0db8537173506de1608677067a0b820bfc0ad0cee1a343f287730fb21d543ed875f21c607e417f80150c4605fc0db810b06c106de6cb896482ff25d440c8954821f059409980ad002a043c3e687db226a48344a98b3f0a82042c1558b2b03f222446ca81b703e603ec16a410f82fe043c3b08201044714dc59a4201840244d2087c75f015a043c4a08953129643c4293912a82ff02b45888943226a1f6c3f2853720461d7c3b9822282cb02b48db868d0fb61f643f2875f1f4a1dcc3f7826d02ca345419b836302fe0af68fa893e826702b4099868d0fb61f643f290230ebe1d543b982cf26ce234415e827106b20d8c0c483899b2e24a21acca8d103229ea15eca79122e29cc15e8a70859f02b4099868d0fca1dcc3ed875f059e09b41c483591a2a0cdc6974389815a043c36c891486b3299c5688abe859f2aac5588aa9059e299218ac369059a0244169422384462c22136c315159509ae123835884472cd457e82bd129504ce3398677044646da056c5ed026609ac0568677071102b613580ad026609b41e185751f620e8434687db204613443ea82c107132cdc29e895284d70bfc056867104da04cc360838910721d1c13983c50cee09ac18c426d826602b413689e91682490c4a4426d82660e24056835b14ad02b6136813301590e261c483c2887f15f449443c382661d1a1c4c133044649ec871426d82661e82111d36714f107ee19886c11f5e13c2099d135026607ec19887e105fe18ac32041338266088c5298133044607ec19882ff0d82150452483b71479088e099890e83f70e2409991350fc21b6c3ed87c50f6e0d740fd830d044615d440192510c1618fc06c931e8447088c09989d0844704cc1e141fba26a1f647d287db0ce614dc1e18aa30aea3ec41d081fb044609b48c08a6483f744d43ed87b7100615d43f086db0f8a299c928860b03f64a1431f43c3a26a1f6c3db923f13d215d4401867311d50e2609991350fb61edc2c788f7100627a49b38924865b03647e6413382660e2429e9234826704cc1ad84ba82670bfc09983c30a6e0cb440c8ab926ce10fa196caaf26ce29da099c6c10c461a74196813308b6277a1e1c4670b1e11ac9b383c288d720644964467922e493449543c3922e245447b90e28653091c97f862f06b10bfe2f685a90463007c0fc82aa84031f6c3f290230ebe1dcc15e401f85fe080451989810402007c09582310b4e19cc91989908463007c09583c3065208c21e1c01f025608044c083c3226a1f943b987db0ebe408c0f884c10b520af450043c3803e04ac89a87d91f4a1f6c3db867303e225a449984670652256426e83c30b29119e2618932859b359c810914e8403007c100812b0a8614d42d49367059a13641948922859b007c09582ab26ce14d42a1846708d61644491832923c20b321e2c68d1f6215d41e244d9859a0c647d84201803e04ac10085430a6a139426c89ac89bf161457c44dd86721c5226cc3391f5508060f8888c803f17b410089f30cee07c45048903002a1a343ed875f13ba4d9c87689c50652007c50042018bda08044c0854312ce23ea261d367123d116e9b38532846344d43ed82310a490906298824088ab162c45043cd89b216620f7c1ef0c110f2e34e8738861f447c3e741b3833206ca171c04b0eb50586247816084c3105c26f422f81be09820f8c30f0bda029c18781f1022604ac2f0868914b20994171853a83e30c3c2f681f1061e044c1ad822e878b1f6c3ec83c387424602187c30f10c902b64fe8913015a2902194c247113a006400e83c30cce0ca46c2430f861e07321e1c17311be11521dfc247036d0c3e0f8825506ba029c4c08671254e14e41df91350fb23e943f086db0ce620ac41486b724a20c3c94543bfa26a1f8436d87db0f8a19cc16685750bea3ec21adc671254d07c60f882ff06b60efc095936713a90efe56e835b85fe07c42d4812b247e271491f854c868344bc16e42ff814e14e2117c0a7079907c6053822f05fe07c2189c5ed14b90bfe2f686890bc2044c13283cd05c70fc43318890841b17b44e641f1814e08341718673226a07c43ed83a10f6e365429c81090b36165447b86470a8643f44ee420d85fe29044ea8a5d1466) (ReplayFast.packedGroup 6 0x3b43528f4081db038c712802f01ce3d0c248868b1836039c7a180b508be11b4178400d9e9601cc02d80e71e86124434580c5016a065400680a1219a45a43ca826721a212dc712845f08ca11b40728f411e7a3cc4024863d1e9210c4076400d9e96039c7a184910d160e7471280e51e620a1c1418f3b1e5e09a43cc87972192437c0068cb91e8100360738f43018a02cc30a83df06e63c540f38d63001a095418f868501190f7e22f846d11620e3c79e42698d16039c7a180c5016a34a425b863d08be11947a482691e810e760738f4309221a2c06280b504ce1e6425b845f08ca11b47a082f1a12a3cf2133c02f0d161b9c225402988be4252004c1ab1e7e3d1c0048f4101b638940738f431e8e1a2c13380291e79099e248803508c2306a014cf410716037477c819501be3cc402d80e71e86124434580c500523cbc89f80768053013c7a080db01ce3d0c0598029033a099c6b1917d0b4a206a0cece2505e23c52014c38b01ce3d0c248868b21b1002606e8ef9032a037c798805b01ce3d0c248868b018a002437186ed0dce425c3ce8077033a12dc797838308be22c47a5400981ba3be40ca80df1e62016c0738f4309221a2c06280b51a5200a425b863d08be3d247a582691e5e01dc00490c9033909a645891290b7e0e72004c0dd1df2036c712868b0012112a0cec68b01ce3d0c24883de8053037477c805b01ce3d0c248868b0f321e548648029232a0282014c0df1e62036c71280e71e8602d41418f4b1e5e18543168457235600a41c18269001a1f2c2d9819c8c5b036c71280e70c5a3d0a0d5c1ab0d7518b623b86d883573d1c35181ab1e8218b471280e51e620a0c7a58f2f0c2a4012316c6131e6203a40d58f4101ce3d0c248868b018a18b46dc86ec8d0b05f476f462d9df200bc345844a8357039c7a184910d161a143cc87970dce486c86f81ab1e62037c07480e51cfa3be4712802f08972c347a241ab8d16039c7a18d291a560a1c1418f3b1e963cbc0d58e7d08ca0dcc78a81e708963cf402a8bd91c4a038c37c862d1df1112e225852f1ff63b7a37cc0b5015e0e34212802b07ee3fd42e492a883573cbc34580e71e8634a406d80dd1c4a3be437c8f49188230a4413813d1e2a3ab413381aa8df33d2c0738f4307ce1b661728f3c8d0b1a2c0738f43018a12dc23284611cfa3cf406f86851e611a8e35186bb9cfa037c798861381ce3d0c31e8f4b1e92170430946a381ce3d0c7a384910d1602d405980af0d463be407193a71c4a3cc40178c1b08da3cf4342c63d0d091a96712802f01ce3d0c248868b08ca306a351cf47032a01cc0738f4309221a2c06286a30f1a1e5425b810d88be119408646a38362039c2b488328d17039c7a18f45081e100c20c8f3d1e7e1a167a4864187ce3d2a1e9c6631d5904367e48f4081db0e3c458845707a63cbc30385a51bb63c52073c0e101ce39f47128641021a3d2c0738e2501da3d14332c415083e102c79e8f4907ce3cfa076c0eb1df203b40ca81910cb73d1c2e7d3111dbd12d62808f3e81db1ba439186e521be1b8c25a864101ce38940758ef901c239f40768f31018a02cc2e78ead030e42ac69d81c1043a3c5412a835f1e5e3f540f38f3b061a374c37f8ede8b9f1b9486f8f4b01ce38940708e7d005e03ac77c80ed1e62031405885cf0cc6021c259821d04aa196a331c17d01523b7a32fcc6306e6095412c865b9e2a285c79745cf8dca437c0738e2501c239f40768f311e82135479f85cf08423cf42348d2321ba0dcc12a82590b1e3c544a38f2e8b9f3d0426a8f3f1e9634a4695865b004e03ec07e85ce8cb71ba4391864101d63be40708e7d0162196c2aa8adf02eb05d476f465b81d63d1477c8a1b0a0215647a3464181ce38940758ef90c7305147a2462da2263ab230cd1eb1dbd182e6538ca50d6515f62f1857c8c1307e448e4273879a0cbc85b827324b5180e4dc8537180117d60678c2c8b4f222c05688b68b47236c05688d48b3331fc32d459181c61e2a2c5c67512be4832001c00311d10e6600d933c86b30d64536423384124cfc68d40a3815a2fea002c233003a162c34e869f004e00a41cc85910c622e3439585c101461cfc95e80048b2300742c58dc8800b1cec1fe8004873300742c580290b2108ce00e858b02d21a94350869d0d3e009c6e4872b0466378438880a324fa0e6414a870f06f91646112829f1b91162e34f90fb00da02d4073903f0d4515f638b8a208a9b04ac91f445588aa284229fc32f048e3242102c205040600aa29dc66b03d6041498e4535819e0192299c0d3019e3c12298c285220514ae1fd86f30ef643241c2855d075a16cc4fc452781ee2d845a1450b8d52122227ac1dd0f5a4cd2272c43125a5138e03d80810909137e1a980a289bb07fc16190d689b713fc27c81ea89b3123423087e8863b0c746f944d193de27c21a2c0c1068907660ec80bd2299130e24f863889834414053446b895614aa233c12b1f55116e035913b09e9115615689cc887f13c41dd8c4e87ab19948e184da878b43ec24143c3893e1e221dcc68111690e7e34587e10db622aa1c4c04d2111060e0c180a686c316143c28618822f26d457a811717e50d6654e8117124d0cfe4f481ff13a1000e001882304ba3aba170c2e111250cde35486b107010c562c283f308a60ee41cf42ff90f6)) (q (ReplayFast.packedGroup 6 0x1fc04092f51dbe3cbc241831110a1022e0228e251e6239f4045846d0de61e443e4837304aa096478a8f4b1e5e079c50b829b049a3d043039362811706ac71240459cfa11b401d808b002e011c0228f151d5a02847a4859301b63cc41b991330de6004c98040db88da00ec0148ef9011a036c3bd83b109d23d1206ec13d00e9036e23680cd00523be409e86f30f32312c25b81810aaa08b476f400d801a1dda050c13d000201c42158f4522923cfa045c13d011502362488f4b25aa3d1a045c00100d101de2368718805300a475681411e8901d60008070805318e471280098df600060148ef9000239f406d8e25001204f409f8ead00963912004c0011cfa036c712805701be3cc406e8f4700523be40ca80e71e86156c24880090d16031405880771e5e01d412a853502ee1b8c3748f3b0e460c740e38edf055222b203bc057032a124403b86e70a6901d60008e7d01b6389402b80df1e6203747a380291df206540738f430ab6124400486670cba19a406280b31a5207cc125830f06363b7c79d807506be4caa000c0dd1e8e00a477c819501ce3d0c2ad84910d160314039808b096e1e5c3ca879b21be1c8c07781c50386022409e8001007200bc0508f151c4a1bf479882a7011903be0778ead00523be405886628117039c7a1846d01163cf2077c0e71e8603747a380291df2156c248868b018a00dc0c3819d1e7a022c94380888117039c7a180b508be119484a8f40805303747a38009016a02c40598d5901d239f479880f91d5a09a4389802904aa09640778f2f1dbe06640f9824b030203cc610402984d21bcc05880b3016a356473e80e31c4a00bc0738f43018a33ac2cf808b1e7a00a47a0426981f23ab405880b3016a356473e80e31c4a1a2c3738bfd04cf050c7a240f981ba3d1c07c8edf0332002413381e9016202cc05a8d591cfa01cc0718e25005e03a479880e71e8603747a384910d162f6444186e5050e0a0c86f8f3b1e963cbc14c831b0496185412a859f1e81099e05880b3016a356473e807301c6389401780e91e62039c7a180dd1e8e124434580c51e2a2f64441825d0dca0a0c86f8f4b1e5e167c04583df1e81072e8ae8cea83571b9c5ec419d88da4a1c6254101830e0f4a077c0090cce197433480b31a52095412c80ee81bb040425a80dd1e7a036c73e803b01ce3d0c23684130f06437c1ce410181ba3cf40738f431c4a140479f8035070a113a06ec0e71e86037424784b481df0c3c79740dd9e8a037400481011c4a03bc0a281431df20bbc3808eac8203038c77c80db1cfa0124004865d0cd21a2c0738f43015e0bbc0808501253a3cfc0a58ead030e00dc6a78f41071e0b4c81f40ef81ba002434580e71e8638940778ef90abe0bbc080850119e63cfc02989a30f3e1474270812681df002417781011966072c94c40dd8012199c32e86690d16039c7a180b5016602bc6948d2b1e76037473e80ef1df2038c7f28e251e620a1c7a281ab032e3b7c2808f3f04ce2ff4371909712e232e41c18f41114614ec22f819c84cf04f40a192bf1d5a0b2c67741ab9c4a00bc039868b018a46ba077cf3b036206ac71280e5009205ac7a281ab1c4a0394798835f050e064c06e8e7d00e6002434580e71e8602c4057855f01de04f40a08ead0a0241e479f8fa900b60e0c14440ef80e621fc42f885b01de20020d5c19301ba39f403980090d16039c7a180c500ae00bc7a2855f028a2c3437186e90f1a1c8c6568adf1dbe0c8468840dd81ce3d0c06d80df01ba38947988ef906be064c37b8f4480131a2c0738f43018a00247a2831f1c4a06ac73e80df01ba3cc477c855f028a099c79e844b04d20e445868f3b0dd20d7c0c99328889734a4695848f091a3d2c79f8f4109f213fc23b9072872306ac73e82671e7a013c7a2831f1c4a037477c80e71e86157c06f8f3100121a2c0628d291a5609a458686ed0c7a1e747a58f49096e318422f83910b7509a61338f3d063e389400480af1a5234ac01880331d5a3c5428184fb0a4d099e7a2831f1c4a06ac73e80dd1df2051406f8f310c26099a0d5cf450012039c7a181ab1e7a09a48a484b484d306ac79e844b015e02d400480b304d23be47f28f31063e389434580e71e862ff463186e304aa097412c87751e2a3cbc6b18f4b0c0e18546188f408357112c05780b5001202cc1348ef91fca3cc418f8e250d1616fc631825504ba096478a8f2f00aa45f42d281aa8c5b12347a045bf889602bc05a8009016609a477c8fe5063e38947a280e71e8634a469581431d5a03dc281850109f62d845a1819d1e7d112e22f800901ce3d0c2328f4108da4cbc79e4269863e38940178f4500121a2c0738f43161a1b9486f844b1e7a16fc134444b863e38947a2802f0d162c3437290df01ce3d0c058846d1896444c1e9431f863e3cfc2808008863f036c73e8f450012039c7a1831f1e7a112c2dfc45f08ca0bc2225c0e71e86123c0718ef91e8a1a2c14587990f2e432486f8c3d073b036c73e80e304d23be218fc0e31df2036c73e80e71e8611b485a828a833b3cc478a819d22ba0dca178d32f1e8109a606280b122260f4c044426781b6389479f868b018a00d402f86e301ce3d0c006d097082500260738f431e8e003400441ab81ce3d0c076c63d1e9100362ab8f4480133d1c0d58f3f001239f40068ef901c6) (q (ReplayFast.packedGroup 6 0x29f47a1413f895e0fe40049127035504361fc800108de201c0d540e780123ab40bd80f300523d1461280e68203064400090b31e9600a414a82a11e62037479d40e79f723cf206ec0d51905023609080010c7a3cc413c8f4a80774e148e484d88013002479e80f700763d0c09f8cd322fe389404680e68077002401d8cd301ee002479e8f4522fe389420a8100807700ec79f849b00123cf47a280dd0aaa00a4374879f021a0554669917f1c4a105429081631e9204ac08980ad178a28720b1c0091e7a3d1406e803b1e7e334c8bf8e25082a14041fb80f70b7a40e40918149026215ac2d7823482ab00ec79f8009072e13c40dd410d8dca1de401d8f3f00123cf406e800107f210a425e84271c4a0f6c7a4869b006a39f40868383072a0fb47a0846917ba0eb2086c03b1e7e109c7a4812101ba1a6c25e80f700123cf46948d2b021a19a432e866716863c542d6801f0b26296a086c03b1e7e000406e84bd07b639f42138f4902421ba439185550052043477c8adf0c31043624d819f08861c040a485630aca1c14282834d05f104060148bfd01cf297c73e40df806a2c3201dc03b0012334a01dc03b033239f201dc0df1e863d140048f3d07fa0374014917f1c4a2ff43719097262a3d1c2b181ad26223be4080803a81bf3d140048f3d07fa03742aa848f027e033485a84b6801300247a180e71e7e3d1481a8e25081600247a190351c4a2dfc73e805300522ff4374879f01be13848ea40df9e8a03742aa80290a3900260738f3f1e8a00a4000840300121e64373810d1e82037c73e8bfd0df6389206fc47707b500260738f3f01be05547a28403091e12bc02980dd0aaa00a40048e2501a608b425b8e7d08be2ff496e83d70dd210f43cf85a5003e14820aacf450806123c000838f23fe3d04086879902c63894403815507663be46aa81770515058e06e855501a608b40bb84b6821b3d14201816281bf3cfc7a28403091e03742aa8001021a0e3c1e68f411aaa39f406680de821b13bc2708f3f1e8a100c24784af01ba1554014851d0f4a1ea484b879919723d0408681f3a34a15a2086c4a31146426422f8e7d019a12da073c0530002039c7128425029601aa073c0f701ba04347a18421235a270c27781f32496039a0f9c42109360004264410d83e639f407b810d011b00a47a2841b17fa1bb43ce86e90e461b9486f80c701ba155425b8491091a3d1c7a58f41236a020432f8edf1e622b7c0468ef883e73d140148b7f1e8608dc71280d3083607cc116423780a60004212806c845b2dfc7a1800107b63d1406e855501a6106c0e241fb80520fe42128e2501a607140f9c7990dce01920ecc4151e89075e81a8e24838b117c23b862d096d0506063802917fa05043748f470e4625aa0d5cf431c4a106c7a2403b9dbe00ec06e8555005210540ce8cbb049e2ff422f8f431e821ba424c872315be3be42b187010d0e0e6c7e48506833b2ff40638cb4833303dc52f41978502030a0c7ce250052018a0bbc4651cf9050606b8029005e2ff437290df01123ed422f82f0827f000422f846d07b639f2073c60504ca3d2206ec99901ce3d1406e8f43000204fc207841908363cf47a48e2509de052c22d413f9e8a03747a180e7027e3cfc2808f470aae00a446c814b1c4a3d1406e8f43083604fc79f80e709c200a42808f470aae236428e81490f3e3be43748534827f3d1406e8f43000205dc7a280dd1e86100c07384e10052236428e814b0f3e268c71240e781ba039c09f8f3f18f20fe47a28f4309c200a400083db1cfa050479e84311c4a268c3cf851d02ef157c2ab8ef91e8e068c0a481d48283104c01d846d059d04fe2118cd281cf0fe47a280dd1e86138401480011e9204840738c7907b639f409f83eb189e05043cf86e917fa38942128cd2828300a46948d2b0a3a147c2ab801f09b63d1a09fc14b0879039e06e8cd30782039c93187df14b23d22073c0e719a503e69c28461070e435437240dd99a6037400080f90932132a07cc0f9085e38941fc80dd00022d3c79f8f4509c23d0409f8f47093a132a09fc38b00521b340228ef907ba39f2083d3790a3d03e626280dd8002037479f849b203d03766698f45005211f42378e7d1e8203740a5823681bb3894022c40b0716124c86c8bfc805300a47128f4502863ab409e8ce0805301147a180291df203e42b18f471e8a04f411b8f3d01ba10cc2148f491e7e4c543c18779168e3f1c75692ed1e2903f6091811f01fa13c207cc0291fc63be2050cd190d9e4422022c045027a32f405040ef80963922050c04500523be40508ead2092012c1ee8e2501de04f4000819f19463f7c0fd81d481df01140148ef9000234a469580ef04ce3ab2077c13d07ba412423f8e5481cf000431b40df88ca3f3a06dc295094a110a050c2671c4901ce22f83ce808b011479e8001027a18dc0398e24811709540eb40739e8a050c9998eac808b04f4000804507f210440388e24808b39f423683a1095e00a477c8045011601cc05c836b01424532039c0291df20234712805708da0334039813d1a5234ac1b58f3b01b6095467586f521be1e743f4855503b20dd41b79249031e45a465682630d65036e09e80291df20dac79d808d1c4a015c23680cd00e6000406d879505720a043c68107032e196a06dc7e90aaa1cca050cf3b00fa) (ReplayFast.packedGroup 6 0x3d2a006c0371cfa003c021800d1e8e006476f8f4500123ab40148001012a11cc23b8f431e7a103c2ab84e90a3a002475680f300521e9c83a8c2502f6009a007c00d1e8e00dc73e8f450882389402e80db01a23d0c79884730112081c79f840b00123ab40148b7f003e3cf42748107262900360048ead006e39f47a28029003a117c23984771e863cf40068e25270a1b943bc930f0969003600e80371cfa11dc79e84731e86117c7a280091d5a003c0068f3e804f118c77c400f803a00dc73e80091d5a3d1423b8f3d09d200fc2398f43081e13dc23c845f001e006476f80f300520e540138f15009a30944bc870b08561dfc7a4859307610136026842b22de3d2a026c0091d5a3c547a28f3d09d213dc7a485b10b262d9c0b38be0804f007401b8e7d08e63d0c000907b165a03b4798401d89464c1c01b8e7d00020252007c30d0946006476f80371cfa3d140048ead0052000484c8f3d007e13a400e8ef904be003c802826f23423cfc7a1845f001b0034987401d81e605ec88686fe801f181c0048ead1e8a00dc73e84a321323cf4274803f061a006476f80f3010200a4000828104923cbc00e81190e061cdc007808b04763cec0ed81df04aa322c78a88a5202d007601b8e7d0002009c04a801d1145009e0048ead00323b7c0bd8ef9006e39f41248f2f1e8a128c84c8f3d09d2020427b8453004e199c169828f012201347988f1504ae271a013c24900020cac6c28ffd19160a4c1a4834f07121aac4528f311e2a115482580a2803300dc73e8081000201d47a384a30352030c8da9057004a00640138105012a024c7f68d6708f208fc1978c8b0526410c41d408b8c0e0a041868249047a3cba03ac0371cfa110403a8f4301b6010c7a28557092202040048ead0052000468c845f08ee3cf401f84e9081e022c25b879921921dec3d4931507560ec42918f3f070602b42508d110a0a3ea4430408b80ea3d0c22080db01ae022c77c40db9c4a034c02e4075806e4c2473e403780ea3be401b8f470b9e01d477c80371e8e00247568187002206b406d870701cd036e390810080eb01d471280291e8a036c79f840b17fa1ba43cf86e50ef21b8c84b80091d5a05047dc8f3d09d20e148c6851f075e17942c540db888201d406d8f471c4a3d142e780c700123ab40c084b102ee043479e407582aa064421480748323002475680110302022c76f4163800243e20aacf3f02aa01ae7a280091d5a00a4000814f00d6012479e84f71059055679f8f4500123ab401483f902823ee42198f3d1e9213a40a781551e8e4c543c1878720ea1e7c887851f1dbe04ac95f4155829e238441f84f711ce04ac08980ad178a238a0a0c0091d5a062c008408ba6223fa46cd8fe280eb053c03a40378882036c0048ead006e3d140148001019206540c3855918de00440e1845f1f721c8479e90c9262a3cfc214808a81b73894063805c81171284264408988e63f2202ecf451e8200247568e25006200a402e8f430836017c374879f0aae0024756802909ce147202ecf451c4a000424c805d099600247568031005200046948d2b08be11cc23784711cfa3cf420a805f033a1b940c3818121be3be476f8dff19b23cc432f8f4a80bb15547a280091d5a3894018802900ba1ba43cf8fb91c023cf2041c0091d5a00c4014849909363d047df8f3e80ef135402f4011805201dc0088055010638940448f3122c609540cc4089810606ac0418e2500ee0024756808901e63b7c03e8f43006e00a4000819d08be11947a0838f11463d1c0a08ef901b63d2a041c077002201540048ead011203cc76f81a51e8600dc000880d1e9201b485083f91df23d142af863d1e963cc430882951e82022c15c40118106000478a801104aa210c12e8fd71e6100467a180cd00123ab401b80870de643240b18f4900ee0554024808901e63b7c03e80110052000403690a107f2109477c8f451e7e157c635848f07c2064c0ca85b51e76322c7a3416382aa01dc0008d0082ab0554712802903561f9a044c07700123ab401b802903220e3c08680891c4a06745fe87e708be1b9412a9075023213840b1815500aa083c1e885a50879058e0048ead006e00a403b8191021a02247128bfd0dca41d408c84e10fce09540ce845f2416055402a820f0b42058c798819984b245ac79741638c420004968415584aa020c00081631fae210a044c077000243e47a180771e8a064408680091d5a00dc014808908be055408c870b0f564cbc7a385570a3905567a1819100ee0e3c044845f009213841e884311e9220f431e8f4b1e6212943088457232204bc37e40899e863cfc24780771e8a064408680cd00123ab401b80290002022437986f521921c1c3ce8119096e0a2c27085571df23d1c1f2825f02aa10c47a4863d0b6a0a5479841919e8a01dc7a180091d5a00dc01480011e8211940c88e2503320fe4403419980ee00a40048ead006e3d0c7a28f4108ca064471280011a9e43e479f41918836067203bcf431e7a01dc2078f4480ef3d0c79e802900123ab47a28c4b0de61c1c06684e9184a004403b417780123ab401b80291b7e06720b1ce251e2a00a494d8f308283002475681870ab605020aacda71cfa0e3c79f80091d5a0004024806b07a2117c7a2814f1df2444c8a5828a827f100c7a2410d87f20e3c000810d027e))))) (q (q (q (ReplayFast.packedGroup 6 0xfe0d882df060a0574084827113c900ee014860507f217f42d9845504120adc21884330856054c01bcf1b1eae3d6c7ac8041020615741c28e830f0630e404b402988aa007415b8f5f06160c1401b8f5f04123c9401481531c6900a609e8f5f019e00a201bc2b7003a11547af830b02a23bfa014c2df05d60ba479c8ccd1ecd009e22a8011003a3f04348401d802204ac18282b70bda11542f682091e3623dc00cc5371489004648885371495003e334878122e10036254849f086900260598295136100060088ef90012117c0008f3d003a00dc2108f43001a00647a040098052009c712803707f200247568031003a000479e84211e86034c02f86ed0f3a00347a0848d08463d247a280111df212dc2ab8f470346003a000c03707f2002475680271c4a00c400086e5031d00060048ead1e8a13a401480271c4a00347a08387003a00dc01883f901f23d0c2138f4904c23c5400087790756117c234920f1cf900de0138e25006e3cf40ec80371e7a00740088ef9001a3d040048ead00023d1427b84e90a0a00ec22f84691cfa00fc23084c71e8500fe22f88b5176e212c00f403b8052002401b84f71d5a3cf47a284e911ae009c096812f001a3d0401d8f47070e389401883ab0eee1dd425381748077140400e4037803a190401b8f43003a126c7a4812100123ab40138e250062004477c800d1e8201e40148001033e14042218f470502125401d8f3b03363d2c07f8f3101a2111a01dcf490242000422c8f4a806f3d2400e80111df2067c0464027803a058c7a280271e8600740068f4100123ab40148f3d007e0e1c207846109d20eac3bb877d0eea1e7c6188607006e10ac7a481130a3d00de0048ead1e7a00347a080271e8611847a284e9081e00dc1e28ba6806f002427b4027a06a3d1400e842900223be40048ead00523cf4274814f215a13dc73e888723d6060476f401d9e7e004477c800d1e8200247568029004e3d0c00e8fe31c4a101c01880d300ed00760138f4300223be40cf8f3f001a3d040008d291a56155400e814f014239f40668465271e0fe4035401d804e3d0c0068f411e7e124c71284070039009e79f80111df200347a080091d5a00a401385550ac63d147a380370076053c7128045081639f465c8b7f0f0e3cf43cf8dfc807700347a080091d5a00a495f8d951dbe14bc105403780223be40138563026200241dc8ead1b2a40dc2e888b7066a119a013c0111df200347a08f3f07160024756802900023f8c71280311e8a01142058e7d19721b1c5bf87870ef23cf43cf930f09d2117c28f920f003d00760088ef9001a3d040048ead005200c4069803b00be3cf4376879d096e117c00cc46516a639f2008c01d002239f4013801900ae13aa00cc019003a3d0c2ad80d7001a3d0424a819500f200247568029008600dc6164043803a004473e80431e7a013c013807b001200046948d2b05020134036805d1e9501b600e8f431e7e04fc0068f410716432400e89711e8501761c68c1707ce12a434185c9018613f43358139026a089c16981e905a9013600e80191e86156c06b819500123ab40148721006e070a021c027003a004473e80191e86156c0068f41005200ec2754027803200747a1855b01ae00347a0849500123ab41fc80271e7a00fc1c38461096e1e643bd930d1e89009e0138f3f003a004473e80191e86156c00081fb1aa9009e1fc801d002239f400c8f430ab6035c0068f4100020e2c0138f3d12e243243cc804c804f00347a0838b003200747a1855b01ae125423084b70f3243244b8401d9e8a007479e800d1e82002475680190c3203cc0bd852f0e12441c0b7401d803a40d471280271dbe01f40d28f45019e015c0068f41003212540ca8079005200042ac8083032e17d2013ce2500123ab40068f41003214bc467401d80123ab40c38b7f1cf900667a3800d1e82006424984b480333d1c00e802700323d0a013cf4b1e8a00743328e25004e40d479e40279e8a00747a383fd096900767a5801d1e76064c7a28f47001a3d0403c80091d5a00040138e250062033c03a805c804f3d2c00e8f3b1e8e0004021806d004e01d665681ad115d01b67a3805b0969010e7a380d7019203547a18e7d1e6201ec0d680fe804f3d1c7a584ab003a3cec0c98f45001a3d0403c80091d5a00a400090cd22d21e343bd90df0e3a01d473e807b0086009c0bd80951dbe117c0d480c3052a3cc41af81c70aaa157c0368f430f6210bc79f930f1e79009e0c9800d1e8201e48b490df0f1a1c7403a8e7d219a1dec0148c2d01ba31142aa8f311e861f44819842f1e92009c79e4075832600247568029030e004469d80dd03820954798835d0569017602b904f161901360e28d54806f05ec30c4027801a3d041c380091d5a13a401f83af0756164c22f82071e2900767a28f47001a3d040048ead0002009c79e803f09d20e1c01b8e25082a037c3728779075611a400e403780123ab47a280271e7a13a47a3800d1e8200a40008f4b18ba322c73e807d08d2314c0798ede804f009c0eb8f471e8a00dc20584b4806f033c0048ead00623d1c0d78001004e12747078f2f1e8a2c3437290df16fe39f40c38087043a0954798829319cd009e7a380010022007673e807b19163d2a00ccf45080612d2008c0091d5a061c008400f8242000431e8f3107de) (ReplayFast.packedGroup 6 0x126004808100da0f345d08d9519a6074c08584d70ce21a7402486830b0a224405981748093334c036800908de01c45538081079a18ac5d08d9503a6042c26b87c70bf6026c0f9855101520c9419382c90f8201a4024884901221d0c07e40498612168c7b7400980da18ac6ca807103a6012403d808f017a153c2a880c30012256c20480698cb2223c08c400983a601c40368d95009202f42a880a902162e841e6807b064a09cc164854f011e030c669847d00d20edc315801511b60414004858706124b847b68e3708363daa004c6831b2a01c433892a9016a400400440bd80da334c23e8d9501de15a2024c1d300d201b43158ba11b2a334c038810b09ae19c424285610092467405e801480d31a7c26f404980da2e846ca8cd300e2074c08584d70e6246748f586a1017a012403f80b7017206fa024c06d079a18ac03881d309ae19c4022806906a6236c082868303d6012205ec62b017a03e40de861d048a011205ec1730cce186a036c1d3060a365403881d319a648bc0819231072621e400a80ad02e625fc1a988d51ed201b47b68403017a3daa081c38d245d02f60a58830816b074c08584d70ce21a0c3fc82d503d224c2059c1eb0b1a03f2058cabd04ed02be08583b700e221cc3924091a2ee09fa038c09100e2074c0568c7910f1024666983c118f214e2038ccd300e2074c26b81170cfe3654397842306061a62038ccd318f207346ca814d235a31e40e983c110f202b429c406980560b4c9b24049a0122152021c5ff0fbd008626b86b8801f04c48584003801e02f4038816f218205b40038117052e32f43688021009247bc034863709ca02bc05980b1016a040c2d3815d0086000c106406982da0fa465e90c102d60cdc703848900361a52024ccbd25a61b5493a850b0701008627b83bd25a5003e0b78021001e089405c8048801f05bc8608297017a05b400d822100d202c4071816b001e13ca010d0c1000e0a5c65e8275022e05b40f880bd02de024400d8021044201a403780b1016a038c19b810305fa010a048c117000e43040b6816f052e32f413a81f1012201c470383790d821432021c5a700863ad47618ea704ba1ed209dcc93192a1aca048cec31e560242038c071017b08a4115801b20a101c6038801b004a01a4058813a80e30cc4884874f0d6205bc860816d000e045c02482251c0e02cc05e816b00e218dc0ea82fd04a6169c0f8933f1d4d012627b8049156d05be0b690c1168e05ac1cc8e0682db0c1c08bd0470602045c0b68d95097505b609184d709e20f24541411982de05b208bc6bf0cfe1a4c823830102f617e40e689810cfe19b46698d95022e04620bdc1cd208e0c0480e817b0c1a26020bdc6bf0e4a26020bbcc79039905d695482d305a905be17a888482db0504091400d801a1d8a0b3ccbd182609fa0b1d19f1c8d0016002922282bb0c1c2d38ec482ab02ec8ba846a8283135c397413f941e272a09ad00d0fba2f44304868c825b0cf4570411980a60bd408f922f0b3a4aa208bc6bd0cc2195c279935715061a5a086c1f902121302053c7d7014d028635e80a0820f17b431f40df882a037a082c6311189040e36081d08203012c12140ff890e242207ec625113d03e62c2860e81db0fe428840e7920214dc50c40dd8066262c29840d7a26a1f8436d8fab2382025c927853d01ad036e3608d950ad62e8472440d783361244143832c81ab15cc3f887f30fea1edc3dd86db116616dc1fd863e81a70d4c197826a819b19c426b8315057903261568a12814742b403892d30549028635f86f0812f17a49284095988e377c2008dcc8127031c72188cc8123229c5368115153902366c580a68117117c00f408987822102043c3d52495020e1a380ac80fb0f046d0805101f901e614b903d04ed01de165892080eb44d43ed902305ba16a2036cf6d1ed2102c71b406b93ae26fc0ff89fa80bf217452e405da67e341a027c2e1113501363598655064501161e68880808722dc1aa403f82da029a01dc6750bae16e201bc0d11bb600cc5b440298672119a00ec33b2195004e0138029002200740099367006e232432185970f6e1f348f14037855a276a014c011003a004c01382ab1379009e00988cb0a6e23da009c011003a082415b8455004e00a42fe86050b66004c01b803b007e054477a403f802200740098455102a0d943b787dd226a16aa01dc45504120adc78d881506ca1db43b790230fba44d43468645007e042401d403f9d6a082400f8db5022d00de104830b1e36205444d83650eda1dbc81187dd226a1a3432280371c52050c01dc2d915e900de1fc84310ed610ac01b401380521814013845500220adc009830b1136144c0a28a391c5210c46694013805218141fc85fd0b66009c22a801d0022082415b803b007e010c18280451c42013458686e30dca425c854877905d605341748f131d4a3c74146821f00260ebc78f842d08463c8c3e58f20809b00c40a68ea4808b01144e681fd13c901161fc80430b66011417582e9009a033c58684050dca3aac3bc804f1e6e10b42138f330b963cd2027c1b1041212bc027404d8362082470a8e231c560774146821f0e5a1de40268e31009f157c2b38569003e15146da90f5022d01361fc842d084e38b42e58e2e808b0fe40a680438b66082478d8e29019e101400085c31ec1)) (q (ReplayFast.packedGroup 6 0xd7409e837d0ed201e464440bf8016323c16f82eb017e3222047c66d0cde02ac2fe919f1cee04c400586af0d4e194c09c830b22020df490a8563011d04e6336866f015617f42d9813107f204f4018866f0412002c0a8813b05be0bac09c8d31017e35c209dc25500161abc353866d0d5a0c141ae837d00f210dc6a087691b0104e6018800b05be0bac09c8d41017e360209cc2eb05be0544018866f0412095400584e90272335c69280df0dc61b9485490df210e34ec6a5916d18bd04e60a8867105be0bec17582e9017e282c696835f19a104ce61f866f233e19c421b9039181d04c69cc80e701fe311c04f809c81ff19bc336826481d319bc338838f08de0f5a055c0ab01a63642072c66f0ce210845c240d380aa002c33786af0ce21ab410481331a6e0f5c23e80908157002c337866d1cee08246b58c27006a02ac6d186050bfa109c1fc85b31b264c0c062c6e3212e463205fc285271a4c0a055c66d0ce2369405580bf0256111205fc66d0cde09943388191097a02fc52d8a3f075228c205fcda50cda19bc52c86550d5e044c189862f065227bc0698d8c8157002c35786a70155027e20f84151b9902766e384171c0501ae01a80331a15013e0278b91012a01ac88d8c3280d70ffc2068c2e809f31ec634840d1815005e0958306802b176c52c400b817e005c00a804f0caa01ac326809d05f20dc409c813105be002c2d9866f0ca219b432980c523e211ac30283f901ca03a404f8ccf028a0bfa067c0ff03e1027e21b8671013e048c644409f83ba101404f80cf18ae338a074cced1a8236c468b80cf051a0652072c66f1cee4b8c10440c5817e002c337866d26d102fe00a804f0caa01ac326809d05f20dc4098800b0ca21a9c33686711db2176c280856b0a2e01cc7014017802a013c32a806b0c9a027417c83710262002c353866d0ce2005c1f885010ffe15ac28b8c3e802f013c32a806b0c9a027417c81390016194432991df23e20a5423580bf01ca43bc00b9394817f013c0988671187e10dc0918c0e813b013c00a8367026219c405f406b813a04f4027867105d604dc0358d071c8e21da035c06b0cde19b40fc8605009e0bcc35780150d4e0bac1bd80e90272027409e82910d5a0ae413e92e326f63fda04ec04f02620bfa035c04f05d6013c33786af0d4e19b433886ad1b4604ac6e08a3f02620bfc08a813a80bb19bc336820900b9013e027866f013a082400a866d0ce201ac99f810f015a28e406283b5133101ae0358d06818b19bc33680e70c0a09940c7404f8cde0274104866d009d02fe0918876813b027400a82b305624dcc33880c5017e4dec4cc40c5802a4dcc33692e3025e0c1c33786af0d4e19b433886ad0246060204ec01505624dcc337866d0c0a09946d18307013a04bc971409d81ce002c328864d0d5a0fd441285db22aa44546018c1080e719bc328866d0bc23b64132406b829a39ba00ac015018a01ac1a286ad0d5e02748c1866d001619bc328865305264e54663817906da4a7c03991b124290056062806b068a1ab4357809d2306002c32886a70ce200549588515272a05e48a6899910e201ca00ac66d060a363433786510d5e193c35386ad002a236c026829723da4a7a035d1830cda0c1433782091a0e20540358df700be0cec6c640c58c9a195433680c505260a4496140c5a29a002c337866d0026331c15d81791c960954062815d03324e6413282eb1b4506662d9866d0ce20fe41f8813106162bfc66d8d991b26123c5bb83e51b221e0c09b90df169234ec45c415d8cda19bc16f85b30ce201cc1fc8131061621a40008405152205746ce40738cda19bc00982550ce2039c30282651b4637e463d8c470616104409e8dcd00e60612005c66f0cda17f400541978d4e067c9c040498cde19c428c80490e7904ee091813a802319bc3368232801719b40058010832319c44cc418f8a1e380a005c66f0cda2964328818f0d5a4ac40058191178e38320cac1dd199633920c8c6510d5a063c326865304461e246e28616831f044c3188e0c81771944356807f010202e405d81210c3a18d47064187a67e32120c0c5a7027505ce6fc8c4702e6039a0bdc66d0cde0824027c671060e341c99f806b009e02b451c82e713c905d633789e482e7304460b84111b99021e8cd861f010d05be15692ce821b438c086827080f701ec056416d819609741574023804612f4271406780ce0c1a0b5d15310dd03ee11c9086812f1a0498d403b8bc615cc16f81290076470404b8d8308ce1f8429887b30db643cc2db924f091e036407d412983a604a20aec4370262467c45d4129825644d436240d789764904361406d80da035a08cc06d275101660368058820b01b48d740fd80da42f207dc06d1ffd03e603686c8819303244ea40ef87aa10fc27940c383fe21345e840bd909e045c18140b58a822f9a059d271139102a6054825b04ba352a054ccff04b2340a047c7ed1a7d01ee0e9899880e3048c338933680db201429b882e809302b4095806d00924d9c49f406d815a153449c40698d12004a024c0ad02564d9c29e89e2801319c40858cd31b2a2e84004862924820eec024869d0afe01a407d811b1e9a04a444b4069a3d218a410288f50055012600481d32482005443c400980da18ac6ca8cd300e2135c0048aa708de0124228900503e5) (q (ReplayFast.packedGroup 6 0x52006c64d0ca6003424d8080801b013403c866f0cda00347018d17084e02fc2fe400d80d601341fc800d00f2003c0158025085a01040138037009600e437183f92606018a01cc00b212e42a4027803900fd013e67d90cf19fd00de1fc804f0dc6425c854803707f2002c029807f9aea34946b883850129014e1fc803999e200e48c68d30804f01e4026800d00d6003c0158025085a01041fc802703da414c025804f0dc6425c6c9918d1b21013e0058b0d2606335a025c0eb20b1009e14e842d07f2002c35786ad04ee009c37180d307f22c34005866f0cda1ab49818cd70342356499f80cf0025009e00586af0d5a09dc21683f9212e00dc0138d53231a355a01bc3f91a1a46346854027a12e0fe400580271aea46346b8402787f219bc33680d10506095c03086eb0e920abc1ae8026804b0fe40058d871a3610ec6ef80d10066018437186e5212e42a486f932519e237bc6a28d09004a013a015c00f00d601341fc800d00f2002c21384211b0e346c02080d100c21b8c37290a921be33c46a280251aca00dc3038c051c19009614e8d1b0016361c35786ad03da009407580e119ea09fc63d8dd3096605f4664402580fe3302007c04d07f201e40298421008201ac2138d1b0016361c06880610dd61d2437290df271216cc02b800d0ca2195435786a70d5a02ec1f584370c160314070804b004a003c6f78d45070e0a1406e81dd01f20b7c078885700560d741a581f7055e02ac12a8210818b346c0058d870cde1abc33686ad04fe31ec009933f021e117c1b940258016361c068800f1a8a0a1406e82df10ae0d74157816d04aa36a463d400f8ca60a7495d822b004a003a029c06b009a0fe403c800b0d5e1a9c35680c51b0e346c21d8ddf01a200cc21b86330c1637bc02980e8818b16cc5ef409f8c9a194c040c49d0a0d01ae006886b0ece309a026c0790cde19b43028c471a36380c026809e8073002c6ba8cf11a69003600685b300f2020401c83f900d6306468d8d0d085a010468580c501a7002c9818d0280d701ac01c8c47085a30bc00680811866002c61183f90b66031c60e925919e1031e2e18c4880d700e41fc8081001a16cc005803300d635d46ef80d100c21b8c8548cf11a6a02962e18de280d700cc0068081007202fc1fc85b30016194432680c7085a361c6db85db2432034414380a5053e018403580eb0dc6382484b825f264a37ba063c033001a020401c80bf07f216cc005843b018e35c406880610dc642a46788d310b86373a035c19b00d5031e1c280c700660fe42d9800b00c61b8c84b90a9012a3494065c5c31b11018e1fc800b00c22c34031809d19ae04f40a182e3191d031e1c2803307f216cc06880610dc6425c1f140bf87f216cc0058e03187e36046ec842d006603446e38061070a1b8c84b90a91c0a170c6a0809583ba42ba01cc08100f219bc33680e7012a05940738079001619bc338809f184630ac619828700b60ff461783cf08de11f422f8c371816124c01c80cb04ba25840c9819b182a1e4c621409f81ce002c33786af0cda19c43568415081636f46ba83cf08fa117c13f8c6904ba061409e80ec812b3064686840b1a2d020600680810cde19b483b4081988e380c1f8804d8d5e1a9c35680e7013e03940298023886e182a006c0790016008c0268bdf188e361c68d8db71c12034414380330336003425e80e71c0601ac04f8fc51bbd003601180790d4e01345ef8e091b6e066c6238d1b0066002c6c3828701a2380c0358ddf09363f143f5809f1c1a0034318804f809e3592035c40b092e0412027c607006d013602686df0986013a026c07900161abc356804d04fe2f240558080809f19bc336806a809b1a9c33786af0c9e19b4356804f012a01343b1806a812b013c33786510cda1ab4040878904a211bc05f80e70bf607d404a40bf8ca2013c35680810f122f2422f807900160fe45ef8c471b0e346c63d80b784020dca04ec00b01a2031c62f40818cde19b4318806b8bfa3832027c45f004601e4005866f0cda122c24d84b901ce17ec0278c471b0e346c6db8e09005e032c12e8057050e066c4b0402380f2002c33786510caa1abc33686710d5a1274035807f010202dc1368f190c3a154c011801f0f7d01ae24e8079001602fc0208bdf1b9a311c6c38d1b01a201ac07587931a7e158c26583f908be018437290df0ef20dcc63d8bc91bde0e1c1d5800b0d5e1a9c3568e0309d2182c1718a9302ae0de2035c00b17be361c623807901a236dc05f8dcd008219bc35786a70cda33d41be806b0dd61d242b68255002501ae03080df013901060358c2f0082306205fc66f0cda3f1405f842d0bf502fe03c800b188e361c68d8db71bbe034401980a50f2634fc2b183f90dbe018422f847d0dca31ec86f8372814b311c019800b1b0e0a1c33786af0d4e19c43568cf5032602fc2498def117a0e3c2378c7b0dae029430540bf988e002c6c380d1017e041203cc0d300f102fe2058e028157194435683c30c2d01e603c866f0cda296403c813107e2178421d4079826202ac35786a70ce21ab403c8427017e182c0a680f71c8d02fe0988079084e21d203cc131026601e421d408f9076082203cc66f233e19c481c866d0cde02ac2fe85b3041209548cf813107f2002c35786a70d5a023c64c8c8f006a02fc18283070e1e) (ReplayFast.packedGroup 6 0xae008815300190096006867102b2048a00dc1910d4e15aa008c01103210056006866f0ce24dfa008c0110d4e15bc00680e31d090046006866f0ca21934336800f086610a46d18015001a003c2198da302420a7c0cb8fac801f19bc33686050cda19bc224400d801e0034005866f0cda00442d9802b0036308c6a58d251762433c85486e3004a0fe45e586051b0d0096005866f0ce2339403080651a0600b4018813d233e0494647401b8cda00ac00885b3001e0034005866f0d5e1ab40128209233e095441d801b03b600cc5d8802f1a7a0a1499a90f321521d1437182af06ba00d41fc8bcb0c0a37e2017c00b17621ab4357866f041220ec0ed801b04aa467c2d986a70ce218f401b802f06ba00e40308065006204f40928c890c1632a40b085c1193500e637186eb21521d2499a82af05063482017c03701ce19b431e86ad00161abc33782091076076c00d827b233e16cc01a86e321524cd40008a07005d00de337866d07f2181446040358ce201840328031027a049445c403380561ab400586af0cde0094104883b03b609ec33680110b66003c0068c3b183a18f499a8c4718921cd430285c122e60fe401a402f87f235142d9802f1a624e1437190970aba0fc469a402f8ce206d445e8d351a7234cc093917319121bb44ff402b805645b400681e71a6e0154028802d0cde082412a8011001e19b401780331876302c617863d19d611b46238c490a56170461940338d5a12243378671006631c46e18c9d07460fe40c58092806716cc31e80331b9a34c46e781610b8236f2019c5b305ca1b8c372909721be15746758c7b18fa1704634402f801635f46118c5f1ae2072c172402b8022003c0058025005601cc6c3402b80160094681800f1a4a07746118033001a2ec46be866d002216cc337860507f2339437190a9043237d42e08d431ae90096336800f002216cc006800b0cde1abc356802b005e30ec60e863d19e2311c62487350c0a00942e0917307f209fc01acc33264a157474b402f802219b4007802b0b660034005866f0d5e1ab45d8802f1a7a18f46a28d470c0a00942e083f904fe34d467286e3212e34cc2ae8d39117a34c2017c0110cda00ac01985b3001a19bc678872d2152437c371930307f22f2c01b86051bf2031417288471b9900ae2d9800f001a306467d8d1302c218f46868d1b0b823472012c0110b6619bc336860507f200942f0800f001a002c0158c231a0634945d88405267e19dc464402b8bc216cc0158c1919f634740b085c11a1900ae06c866f0cda4cfc02f8fab21ea0a1c248819b01fa30740198118804b003c006800b187634f46be8d1317620d0c6784011801e0034005866f0cda19c42fe8a59188e361c6fc8d4517620a14706817307f200948948def0056346c06e8ce505be1bac42b874906ba0abc12a8011021e26641da817a805719bc104916d04aa31ec5ec915d0b3d0096336866f14b217f46fc800b1b0e38341428bb10d5e1a9c33886ad1aca00940f0802b03f200bc3018a5b1b761ef43a9803505be307c9c38031027a058c30540358cda27ac0058d8710ae0d74890837e805f19b433785fd14b2359401286310c0e1f0c4298d8321c605d2015c0250016361c33786af0cda1ab468d82770a124cfc06e82df0159003e005866f0d5e19b43568213001e17f452c9029004a00ac68d8277267e273c2c589cc8057002c33786af0d5a079404740258cde0954104800b1b0e346c12b8d64801f003c015800f005e00940068034806f0034337866d07f2181460840358cde08242d980350b8637e46ef8b031a3500d633782090b6637ec68e80331a86378a017c00f0b8e174c7064025801e0094015c0c7188d00960078025014a377a012c025001e16cc006800b0d5e1ab401a85c31bf230440738439005609fc68d88bd00664c0c0178dee806b00942d9800d0cde1944326866d0baa18141fc80371bf6373c01a855d22e61bb4981403780161abc356802b04fe22f401b8d131bce00cc25f9302806f34746f88033260600be3b28d32804b002c00780cb1b0d003e005800f184600346be841d01ce17842d98d890ba635d421c841d001600ac6818c29091e293a007c5e10b660034007863d1bf6174c6ea840d01ce10e4012802b80aa3a02012c00b176219bc357866d0d5a344c0198d4d1bce22f4638827f04ba083499f400f801a18f461d400d8056003c00685e108760fc4012400f801e00342f0802b08424dc2007c039009600dc03c800d00561084007804107f2002c22f84b908fa02740178d750d96340a017c09d009a343462a802f0c65013601993030dc61b943ba90df06e631a45ba8493071616cc22692f118f9012e01b802b07f201e4005804b08be11bc23e8d0f1af202dc636404b801a00ac21085e126e200e603c801f0d5a002c357827f0cde19b401c933f18a900e603c801f0cda021201bc079006e30dc45e846f007101062f086510c9a0a7c2ea936e806f003401584210bc24dc401b8079007330640058c231816097435686af04fe19bc33881710cda270c00f8359181d00de015842118660e2c249809f00f230640058c23001e0fe422f847d18160dcc37986ef21921dd4992844d189216cc303829f0c6900ae07f800c804f002c0548c5f18aa095c62d4025a6de0032007c00d0bc219bc328864d0cda)))) (q (q (ReplayFast.packedGroup 6 0x1c341b18189120d002e00582fe801b12ec00680150d12003c004800f0023163c034400d8632003c005800d158a2bac44a85830d1a1f8436d80110b1249ac53540118b52003618c800b001a22244d2818303f2160c34687db20460d02006c00d0022021c008801f0406150c00588dd10c603ba008c00f2482007c0fc801102521f6c3f290230ee60b742a1852511da2e0a008d2410b0604341d2400d83a60032005c13d0032039c00b801d001631e400f81f900fa00344d28aeb227a04a2005c00b13c2004400e8019002e005418c80e7004626944cb8a1523de144c22089a723b615ec0fc803f1351008e22f89e1003a00ac00b8019149a039c2a0802524722c8c43391ef025601b45f1401d8032039c00e802318f2277a011c5a9003b005c056812b0032039c00e8c790461007600b80ad149a153400e892302521f943b987e10db61f6c811812b00560c644cb801112ae3e6c16e82d916da18ac0fc82bf059a12044d4401d802e02b400c81290fb6408c073854102220b740fc801f18f228d200bc023002e00b400e800f002e2b140888027151200640738015004617dc5ca81ff0e51005e00b802f006200740dc8027002a008c00786812636232c05985e106ca1db43db90230b2e0b5c4f04031803200740dc80270046039c00a80311b65005e00e81b90032039c00a80230bee293491c833b002d00c62f085f90ee22a82017c01d0032039c2a08b2318f20e9200ec0270046248c00c8a4d01ce00542fb89a70cf2003c4b68937055a15f400e89a5129617e404b40278046241c00780150032039c2fb8a4d004e2b1457681b90cf217bc7cc833506762ae403b8aae805b0064073800f172607bc1a8402782222934013802b037218ec502402b801e2832013c0150d7a004c2ec402390f226ac00c80e718f202d200dd14f065e091c1b481b7244e05e200cc0191496006c4f0811100460c6428d8027005606e434787e30dba051a015c319001e2e4c2f991db03f2007c463808d078e189c5ca857f073e2e5a013c51b0632006c4f08111001e02b42f8812903921f6c3f087e30e2e177436d86dd03f2007c0a381b916962a24197862b149a19f41df8b968047277c09e801b05da003c01183a1004e0c6428d8a4d24ae406c10a92d923b6191c16287db0fca07e43db871b0ee6022c2a08a0b16462d940dc836506c604ac19a8595226606340af912321722a62013c0190889008e00c8445027a006c176800f0632146c526925720364b648ed82bf0fb61f843f281f90ee6007c01185f10a821c5c5058b65153206e4166862b065e0d943d78be48047146c09e801b05da0c6400c91db03f20fe401140258a822f82011c01f0a820b1c5f0401b80320fe449b89ab0632146c34787db0f46006c008899723b639d40fc800b0c9213b41d083a7058e269200dc01913560c6428d868f0fb6408c49b813d1b2a2e84084897b0e1a252a00cc907002a216435e813d0032073c05e40199b2a216200bc5ef15d900563ab89068027000c41c400f801e074c25d4011822204544cb400f822e292c001800d149a19cc007899913be1f4c0058627026a1b4c3f9812d16d9003e0068a4d0022003c07340118112368463c8109014e07e403a400f801a25142f9800d021a49042d4400d815a2912005cf9b179e150c4cb40078032242a001c00f001a1a9c00a84330006053c2b78190800700343288011001e0054215864d0cda19bc00586ad086617f42ef8007002e1abc65e848904fe004c001810f05d6017200ac0110cde19b400a801110da003a00bc00f00220034337866d0862109490c801594b23832007c66f0cda4e64132800f001a005426780170d5e1a9c3568022802b039c00b866f0cda006c00a939904ca37342078df88037004407380170cde19b49cc92190136377c2018df8802f3814008c00d0d5a1abc00880170cde08240238d37001615240484017803610dc00b8011001a002c33786af0cda1ab468b933f0a9209fa00dc6710056048c356800b0d5e006c13f80170cde19b40c3401b805632f400640178022003400d815b01c6002c33786af0cda1ab40128027002e059c65e86370616043c24484331c05005e008800d0036056c3368016804f00440068591003500960128011001a006c0ad802d095a009c36a402d804a0044006801b1bca056c005864d0d5e1ab43298049033e141c13f827709520a6c6ac4027801a1934329907109590096008800d0036056c07186ad0a8a068c01286e121ea044c2cc88f2804b002c35786ad0022003400d8de501c6068c457827702b619c4012802d190e009a016c8a90a262a7a012c025001a006c5a38ca0804b0044006801b1bca038c0d188af0a8a056c01284370dc1009600586af0d5a09dc33884371b02345c6af825711522a7c08a8a6e803719c400d8545004a00b487a802b0ba100b6016801b0022003400586af0d4e19b4090812b00ce322c5f8402d804a006c2a2866f01ce10dc01686e1102100b60128437001a002c337866d1b02380c30090fb272e16cc2e18c751a2e13d46a040258022003433786af0d4e19b4356802501ce00b40ac85f30c0a182a016c00d0d5a0ddc051801e804b006c2a286710022003435786a70d5a0094650802b005a182c87a84330ade05fa016c1ad001a19b42f08121022604ac4798067045d) (ReplayFast.packedGroup 5 0xc426e801a803b00dc01d8039006a002c29b8029002e003c003803f0002334c1d08d950212036c00d82c305b600c410b801c801f1a0c26b86230b0a003c0154017807600dc01a800b0a6e007c01983cd00721a0c66984d7174236545798fb908ea11dc34e80cd0b0a0094013800d008a19ec08f80170b9a2154017816f006100fe01d8cd3078e00d201cc0350076490401d8c7901ce00fc01c80010ae6179c00585370062074c00d80c3001900fe01d8037007e1a7c01a801d001100fe01a800b0a6e00a400585370076007c63c80e7007200fc2f5800101aa03d40e9800c807f490401d403d9ec63b8c2978f648003000452d403b8002111201cc0010c0500de0008ae8806b000443c40338002205a018c001124d00be0008972805300044b1401f800226ea00dc001127900360008950800f298c000c0d7000e02b40e980ad0002007c0fc812b00020aac2c04001815a074c01780ad0b1e006c8cf800d00020cbc1658083048e489c0d3853e801b02b400d81f9001a04a43ed90232242074c5b6401b80660004018801b006202b401a8541122623fc01488fc806b282c50180ad00522902019c1d3015900c6000869d003a01ea017c0ad02521f8436d87db02560004315848119f1004673b8812801b02b40e989de8003004405681290fb23e943ed87c50f6e04ac16f835d001a00042ba880310ba19cc94592790d6e4a5c0cd81e30c9614b40054001801602b40958001001a0aac29b89148003003400880ad0b1e000417d82e1068e270409487db204626f4896811111ed000600880ad001a04a43ed875f20461f64000885d0ce600ec1a389c1139e00c44de802f225900c600880ad00020cfc1a387850b1e043c311885d001a04a43ec8fa50fc21b6c09591e706c2174c7a8800b020e478c8738f7703be152c14180d90922016c3a640018b1e0044056810f0412003409487db0f6e04ac34485971e5a15c42fe8347006200043c285c31c162742018c0ad0b1e1a2409582091e5a17f409487db0f6e165c2bc85710b3636ec00687e10db60b7c10980fb00623c5c396921b00662f1c0838c311e5100ce344929e806304a43ed87b71b760b7c10d402f807a0b7c0008853062e314407980590aee4bbc269800a801b02b409581290fb61c5c00688f8803b18ac00e4003800602c2016c0030b8900ae00183ca804f000c5a1402580064aa2011c00322f100760018ff88033000c84840178006402200ac0031fb1003e1ad8008801b14dc005c00d1496002c00a927713ee2784526802b0676005435e800f236615142b581b106c61dbc3ac8d96801f00ac526833b13c21fc43fb90230ee6)) (q (ReplayFast.packedGroup 4 0x5240a5850120961f7c00a86a90d42409c2e081e905a637cc00182a323ce0d4c00584cd05021174007800d1c6e2634050400d801a015c1a984d11f1e3c247768f890a6606ca00dc11d003a005c5418042800f045c15b8007029a1f7a003c5e1000e005c104811d09ae007433f811703a6334c1d085ff029a412c35086ab0046141c097814900420fd41f38cc5020600b400d902705a2382c1a98df309a21174005803d019204fc784854716fe202400f4023829a412c3508017003a135c2ff811b023a19fc0e980230033030400c8154804704bc0038552803f27344df89d50d6a2742003c11b023a135c00e8109002e19fc08b81d30d7a4c6c8d68cd30012001c48287fb0bc2055c1d083cd0a9e15bc2ff82f708f647e41998023103e20dc87b881c803b007400f814d109d007e35e8176803b19fc08b81d30282334c21183030fbd005e1ab80168037365408d81d319560b5405c816a802f002c9208240801f3dec7bf852f1dd1003620d80e680131af4392400782020262000c039007636545d084d719a61a0c08483a1007e000401a8c79079a039c00585370066007c004869f05a6008c3fc8891026e006c2b88007001a1c3433d82c10e96192c29483d8801300ec01b8035001614dc01f800119a60e8401c8029002e003c003801d0012) (q (ReplayFast.packedGroup 2 0x19fc0018141003a005c08b84d726ae0c0c03781690fbe17fc2de80708007007400b811703a6001c00186bd00121fec00980af0a9e0d4c00240038236047426b867f03a6006c00191f1150604bc82586a10032154a001c117002e001c00d801107e6313c1fa811b023a45d408584d7003a19fc0e98a83025e) (ReplayFast.packedGroup 0 0x12ec0008d9503a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35384 : (runProg 6 (evenMask 217) (s35384,get4 s35384 0) p35384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h64 h75 h78 h84 h90 h107 h108 h109 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s35384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R (R Z5104 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z5830 u109 109),Z1822,Z1822⟩,⟨(R Z2716 u84 84),(R Z6692 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4737 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5227 u109 109),Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z6108,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3048 121),Z6976,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1439,Z5425,Z1439,Z1439⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6356,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3390,(R Z7444 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z657,(R Z4997 u78 78),Z657,Z657⟩,⟨Z1658,Z5598,Z1658,Z1658⟩,⟨(R u121 Z2541 121),(R Z6518 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R (R Z7763 u28 28) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4132 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R (R Z5136 u20 20) u84 84),Z956,Z956⟩,⟨Z1845,Z5984,Z1845,Z1845⟩,⟨(R u126 Z2803 126),Z6795,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4772,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5286 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z6154 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),(R Z7081 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4927 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1490,Z5458,Z1490,Z1490⟩,⟨(R Z2267 u43 43),Z6402,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5020 u78 78) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5642 u127 127),Z1712,Z1712⟩,⟨Z2596,(R Z6560 u28 28),Z2596,Z2596⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1053,Z1053⟩,⟨Z1871,(R Z6016 u108 108),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z6852 u108 108),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4803,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5340 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z6272,Z2071,Z2071⟩,⟨(R u126 Z3306 126),(R Z7132 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z559,(R Z4952 u78 78),Z559,Z559⟩,⟨Z1572,(R Z5505 u127 127),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6434 u108 108),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3545,(R Z7591 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z779,(R (R Z5059 u20 20) u84 84),Z779,Z779⟩,⟨Z1752,Z5688,Z1752,Z1752⟩,⟨Z2645,Z6608,Z2645,Z2645⟩,Z3787⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4469,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1105,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1105,Z1105⟩,⟨Z1925,Z6060,Z1925,Z1925⟩,⟨(R u121 Z2959 121),Z6894,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5375 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2136,Z6320,Z2136,Z2136⟩,⟨Z3341,(R Z7339 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z602,(R Z4975 u78 78),Z602,Z602⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5538,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z6480 u108 108),Z2488,Z2488⟩,⟨Z3593,(R (R Z7696 u28 28) u55 55),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5762 u109 109),Z1788,Z1788⟩,⟨Z2666,Z6648,Z2666,Z2666⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4060 u78 78) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5116 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1826,(R Z5865 u127 127),Z1826,Z1826⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6702,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4743 u78 78) u109 109),Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z5239 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),Z6118,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3071,(R Z6996 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,(R (R (R Z4914 u20 20) u78 78) u84 84),Z440,Z440⟩,⟨(R Z1445 u84 84),(R Z5435 u109 109),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,⟨Z3417,Z7458,Z3417,Z3417⟩⟩,⟨⟨(R u46 Z665 46),(R Z5002 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1668 1),Z5611,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),(R Z6530 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7783 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4145 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5141 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1851,(R Z5992 u28 28),Z1851,Z1851⟩,⟨(R u126 Z2816 126),(R Z6829 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4783 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1191 56),(R Z5313 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2022 71),(R Z6166 u55 55),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),(R Z7091 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4936 u78 78) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1498,Z5471,Z1498,Z1498⟩,⟨(R u46 Z2300 46),(R Z6410 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3495,(R Z7525 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5032 u78 78) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5655 u109 109),Z1729,Z1729⟩,⟨Z2607,Z6572,Z2607,Z2607⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1064,Z1064⟩,⟨Z1888,(R Z6026 u55 55),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z6874 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4813,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5350 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z6286,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,(R Z7141 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u75 Z573 75),(R Z4956 u78 78),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1581,Z5511,Z1581,Z1581⟩,⟨Z2415,(R Z6448 u55 55),Z2415,Z2415⟩,⟨Z3550,(R Z7595 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z791,(R (R (R Z5065 u20 20) u84 84) u109 109),Z791,Z791⟩,⟨Z1756,Z5696,Z1756,Z1756⟩,⟨Z2651,(R Z6616 u108 108),Z2651,Z2651⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4560 u109 109),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1110,(R Z5195 u90 90),Z1110,Z1110⟩,⟨Z1931,Z6074,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4867 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u75 Z1373 75),(R (R Z5390 u90 90) u109 109),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2151,Z6330,Z2151,Z2151⟩,⟨Z3355,(R Z7357 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z615,(R Z4980 u78 78),Z615,Z615⟩,⟨Z1638,Z5547,Z1638,Z1638⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6492 u55 55),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3613,(R Z7734 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R (R Z5767 u109 109) u127 127),Z1792,Z1792⟩,⟨(R u56 Z2671 56),Z6656,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4084 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,Z5966,Z1831,Z1831⟩,⟨Z2757,Z6713,Z2757,Z2757⟩⟩,⟨⟨Z292,(R (R Z4750 u78 78) u127 127),Z292,Z292⟩,⟨(R u71 Z1161 71),Z5248,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z6128,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7058 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R (R (R Z4919 u20 20) u78 78) u84 84),Z452,Z452⟩,⟨Z1461,(R Z5442 u127 127),Z1461,Z1461⟩,⟨Z2257,Z6380,Z2257,Z2257⟩,⟨Z3443,(R Z7475 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z5008 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5625 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,(R Z6538 u28 28),Z2570,Z2570⟩,⟨Z3665,(R Z7795 u55 55),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z5146 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1860,Z6000,Z1860,Z1860⟩,⟨(R (R Z2872 u120 120) u127 127),Z6834,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4789 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5326 u90 90) u127 127),Z1210,Z1210⟩,⟨Z2031,Z6244,Z2031,Z2031⟩,⟨(R u126 Z3208 126),(R Z7108 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z4940 u78 78) u90 90),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u126 Z1541 126),(R Z5484 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6418,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z758,(R Z5040 u78 78),Z758,Z758⟩,⟨Z1738,Z5665,Z1738,Z1738⟩,⟨Z2612,(R Z6586 u108 108),Z2612,Z2612⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4380,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,(R (R Z5173 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1898,Z6040,Z1898,Z1898⟩,⟨(R u121 Z2951 121),Z6886,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4825 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5356 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨Z3325,(R Z7159 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u75 Z578 75),(R Z4964 u78 78),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1600,Z5517,Z1600,Z1600⟩,⟨(R u107 Z2434 107),Z6460,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,(R Z7650 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z804,(R (R Z5069 u20 20) u84 84),Z804,Z804⟩,⟨Z1760,Z5710,Z1760,Z1760⟩,⟨Z2657,(R Z6628 u55 55),Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4644 u109 109),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1116,Z5208,Z1116,Z1116⟩,⟨Z1953,Z6082,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6923,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R Z4888 u127 127),Z387,Z387⟩,⟨(R u75 Z1381 75),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6338,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3373,(R Z7379 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z623,(R Z4987 u78 78),Z623,Z623⟩,⟨Z1649,(R (R Z5565 u109 109) u127 127),Z1649,Z1649⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3617,(R (R Z7744 u28 28) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5089 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),Z5774,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2680,(R Z6670 u55 55),Z2680,Z2680⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4120 u78 78) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5130 u20 20) u84 84) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1835,Z5974,Z1835,Z1835⟩,⟨Z2767,Z6739,Z2767,Z2767⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4760 u20 20) u84 84) u109 109),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),(R Z5269 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6138,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3121 u108 108),Z7070,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z462,(R Z4923 u78 78),Z462,Z462⟩,⟨Z1475,Z5450,Z1475,Z1475⟩,⟨Z2261,Z6392,Z2261,Z2261⟩,⟨Z3449,Z7503,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),(R Z5014 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5630 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6550 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3691,(R Z7828 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4172 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z5151 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1867,Z6008,Z1867,Z1867⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6841 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4798 u90 90) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5332 u90 90) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,(R Z6256 u28 28),Z2057,Z2057⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7128 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z4945 u78 78) u90 90),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1557,Z5495,Z1557,Z1557⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6426,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3519,Z7586,Z3519,Z3519⟩⟩,⟨⟨Z770,(R Z5049 u78 78),Z770,Z770⟩,⟨Z1743,(R Z5680 u109 109),Z1743,Z1743⟩,⟨(R Z2635 u55 55),Z6596,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4416,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5178 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z1921 u109 109),Z6052,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4842,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5363 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6308,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z7298,Z3333,Z3333⟩⟩,⟨⟨Z586,(R Z4968 u78 78),Z586,Z586⟩,⟨(R Z1604 u127 127),Z5527,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,Z6468,Z2461,Z2461⟩,⟨Z3575,(R Z7690 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z809,(R (R (R Z5074 u20 20) u84 84) u90 90),Z809,Z809⟩,⟨Z1764,(R (R Z5731 u109 109) u127 127),Z1764,Z1764⟩,⟨Z2662,(R Z6638 u108 108),Z2662,Z2662⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4716,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5221 u127 127),Z1125,Z1125⟩,⟨Z1960,Z6092,Z1960,Z1960⟩,⟨(R u57 Z3029 57),(R Z6942 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5419,Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z6348 u55 55),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z651 u109 109),(R Z4992 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1654,(R Z5586 u127 127),Z1654,Z1654⟩,⟨(R u57 Z2516 57),Z6510,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,(R (R Z7753 u28 28) u55 55),Z3633,Z3633⟩⟩,⟨⟨Z864,(R (R Z5095 u20 20) u84 84),Z864,Z864⟩,⟨Z1818,(R Z5819 u109 109),Z1818,Z1818⟩,⟨Z2706,Z6682,Z2706,Z2706⟩,(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4012,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5105 u20 20) u84 84),Z897,Z897⟩,⟨Z1823,(R (R Z5837 u109 109) u127 127),Z1823,Z1823⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6694 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4738 u78 78),Z247,Z247⟩,⟨(R u7 Z1132 7),Z5231,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z6112,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6982 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5429,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6358,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3412,(R (R Z7449 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u46 Z659 46),(R Z4998 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1659,(R Z5600 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6520 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R (R Z7764 u28 28) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4136 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R (R (R Z5137 u20 20) u84 84) u127 127),Z958,Z958⟩,⟨Z1847,Z5986,Z1847,Z1847⟩,⟨(R u126 Z2806 126),Z6807,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4774,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1177,(R Z5288 u109 109),Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z6160,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z7083,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4929 u78 78) u109 109),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1495,(R Z5465 u109 109),Z1495,Z1495⟩,⟨Z2268,Z6404,Z2268,Z2268⟩,⟨Z3472,Z7517,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5029 u78 78) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z5643,Z1723,Z1723⟩,⟨Z2598,(R Z6562 u28 28),Z2598,Z2598⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4276 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1054,Z1054⟩,⟨Z1873,Z6018,Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4807,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1242 57),(R Z5342 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,Z6276,Z2074,Z2074⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7133 u28 28) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z561,(R Z4953 u78 78),Z561,Z561⟩,⟨Z1574,(R Z5508 u127 127),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6440,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3546,(R Z7592 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z780,(R (R Z5060 u20 20) u84 84),Z780,Z780⟩,⟨Z1753,Z5689,Z1753,Z1753⟩,⟨Z2646,Z6610,Z2646,Z2646⟩,Z3789⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4524 u109 109),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1106,(R (R Z5188 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u46 Z1926 46),(R Z6062 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2960 121),Z6895,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5376 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u46 Z2141 46),Z6322,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3351,Z7344,Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4977 u78 78),Z605,Z605⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5541 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6484,Z2489,Z2489⟩,⟨Z3609,Z7699,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1789 u43 43),(R Z5763 u109 109),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2667 56),(R Z6650 u55 55),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4064 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R Z5117 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6708 u55 55),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z270,(R Z4745 u78 78),Z270,Z270⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6997 u28 28) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z441,(R (R (R Z4915 u20 20) u78 78) u84 84),Z441,Z441⟩,⟨(R (R Z1446 u84 84) u90 90),Z5436,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,⟨Z3420,(R Z7460 u55 55),Z3420,Z3420⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z5004 u78 78) u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1672 1),Z5613,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z6532 u55 55),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,(R Z7787 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4147 u20 20) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5142 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨(R u126 Z2818 126),Z6830,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4784 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,(R Z5314 u90 90),Z1196,Z1196⟩,⟨(R u71 Z2023 71),(R Z6168 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z7096,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u75 Z522 75),(R (R Z4937 u78 78) u90 90),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1499,(R Z5472 u127 127),Z1499,Z1499⟩,⟨(R u46 Z2304 46),(R Z6412 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3498,(R (R Z7527 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5034 u78 78) u109 109),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1734,Z5656,Z1734,Z1734⟩,⟨Z2608,Z6576,Z2608,Z2608⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4323,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1070,Z1070⟩,⟨Z1893,(R Z6028 u55 55),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6876,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4816,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R Z5351 u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),Z6288,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3321,(R Z7148 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u75 Z574 75),(R (R Z4958 u78 78) u109 109),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1582,(R Z5513 u109 109),Z1582,Z1582⟩,⟨Z2417,Z6450,Z2417,Z2417⟩,⟨Z3563,(R (R Z7596 u28 28) u55 55),Z3563,Z3563⟩⟩,⟨⟨Z801,(R (R Z5066 u20 20) u84 84),Z801,Z801⟩,⟨Z1757,Z5700,Z1757,Z1757⟩,⟨Z2652,Z6620,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4624 u109 109),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1113,(R (R Z5200 u90 90) u109 109),Z1113,Z1113⟩,⟨(R u46 Z1935 46),Z6076,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2964 121),Z6899,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4882 u109 109) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u75 Z1375 75),(R (R Z5391 u90 90) u109 109),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u46 Z2154 46),Z6332,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3357,(R (R Z7358 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z4981 u78 78),Z618,Z618⟩,⟨Z1640,(R Z5550 u127 127),Z1640,Z1640⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6494 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3614,(R Z7736 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1793 107),Z5768,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2672 56),(R Z6660 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4092 u78 78) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z5126 u20 20) u84 84) u127 127),Z917,Z917⟩,⟨Z1832,Z5968,Z1832,Z1832⟩,⟨Z2758,(R Z6727 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4751 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),Z5251,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z6130 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u108 108),Z7059,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z453,(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),Z453,Z453⟩,⟨(R (R Z1469 u30 30) u61 61),Z5443,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2258,Z6382,Z2258,Z2258⟩,⟨Z3445,Z7490,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R Z5010 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5626 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R Z6542 u28 28),Z2576,Z2576⟩,⟨Z3670,(R Z7796 u55 55),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4161 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1034,Z1034⟩,⟨Z1863,Z6002,Z1863,Z1863⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6835 u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4791 u90 90) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5327 u90 90),Z1222,Z1222⟩,⟨(R u56 Z2036 56),Z6248,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7114 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4941 u78 78) u90 90),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5486 u109 109),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6420,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3505,Z7580,Z3505,Z3505⟩⟩,⟨⟨Z759,(R Z5043 u78 78),Z759,Z759⟩,⟨Z1739,Z5666,Z1739,Z1739⟩,⟨Z2613,(R Z6588 u108 108),Z2613,Z2613⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R (R Z5174 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1903,Z6044,Z1903,Z1903⟩,⟨(R u121 Z2952 121),Z6887,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4828,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5357 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6300,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,(R Z7163 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u75 Z580 75),(R (R Z4965 u78 78) u127 127),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1601 u127 127),Z5519,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6462,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3570,(R Z7656 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5071 u20 20) u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨Z2658,Z6632,Z2658,Z2658⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4648 u109 109) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5209,Z1119,Z1119⟩,⟨Z1954,Z6084,Z1954,Z1954⟩,⟨(R u57 Z3019 57),(R Z6928 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4889,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u75 Z1384 75),(R Z5401 u90 90),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6340,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3375,(R Z7384 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z625,(R Z4989 u78 78),Z625,Z625⟩,⟨Z1650,(R Z5571 u127 127),Z1650,Z1650⟩,⟨(R u57 Z2509 57),Z6504,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7749 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5091 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),(R Z5778 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2683 56),(R Z6672 u55 55),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4121 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R (R Z5131 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1836,Z5976,Z1836,Z1836⟩,⟨Z2769,(R Z6744 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4762 u20 20) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1171 71),Z5270,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6142,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3123 u108 108),(R Z7072 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z470,(R Z4924 u78 78),Z470,Z470⟩,⟨Z1484,(R Z5453 u127 127),Z1484,Z1484⟩,⟨Z2262,Z6394,Z2262,Z2262⟩,⟨Z3452,(R Z7512 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z725 7),(R Z5015 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5631 u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6552 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3692,(R Z7844 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4184 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z5152 u20 20) u84 84),Z1047,Z1047⟩,⟨(R Z1868 u108 108),Z6010,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2877 u127 127),(R Z6843 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4799,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5334 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2061,Z6260,Z2061,Z2061⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z7129 u28 28),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z4946 u78 78) u90 90),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1560,(R Z5498 u127 127),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6428,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3521,(R Z7588 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z772,(R (R Z5056 u78 78) u127 127),Z772,Z772⟩,⟨Z1746,(R Z5681 u109 109),Z1746,Z1746⟩,⟨Z2640,(R Z6600 u55 55),Z2640,Z2640⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4421,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5181 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z1922 u109 109),Z6054,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2956 121),(R Z6891 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4847,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5365 u90 90) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2119 121),(R Z6310 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,(R Z7303 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z589,(R Z4969 u78 78),Z589,Z589⟩,⟨(R Z1605 u127 127),(R Z5531 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2463,Z6472,Z2463,Z2463⟩,⟨Z3579,(R Z7692 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z811,(R (R (R Z5075 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2663,(R Z6640 u108 108),Z2663,Z2663⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4733 u20 20) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,Z5222,Z1126,Z1126⟩,⟨Z1962,Z6094,Z1962,Z1962⟩,⟨(R u57 Z3031 57),Z6950,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1426,Z5421,Z1426,Z1426⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6350,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3385,(R Z7430 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4994 u78 78) u109 109),Z653,Z653⟩,⟨Z1655,(R Z5590 u109 109),Z1655,Z1655⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7754 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z873,(R (R Z5096 u20 20) u84 84),Z873,Z873⟩,⟨Z1819,(R Z5821 u109 109),Z1819,Z1819⟩,⟨(R Z2713 u120 120),(R Z6686 u55 55),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z3979 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R (R Z5107 u20 20) u84 84) u109 109),Z909,Z909⟩,⟨Z1824,Z5855,Z1824,Z1824⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6698 u55 55) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R Z4740 u78 78),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5234 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),Z6114,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3059 121),Z6983,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5431,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6360,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3413,Z7456,Z3413,Z3413⟩⟩,⟨⟨(R u46 Z661 46),(R Z5000 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u1 Z1663 1),Z5601,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6524,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,(R Z7772 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4140 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5138 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1848,Z5988,Z1848,Z1848⟩,⟨(R u126 Z2807 126),(R Z6808 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4777,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,(R (R Z5291 u109 109) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6162,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z7084,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4933 u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1496,Z5467,Z1496,Z1496⟩,⟨(R u46 Z2297 46),Z6406,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3489,Z7520,Z3489,Z3489⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5030 u78 78) u109 109),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1724,(R Z5652 u127 127),Z1724,Z1724⟩,⟨Z2602,(R (R Z6566 u28 28) u55 55),Z2602,Z2602⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4284 u90 90) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1056,Z1056⟩,⟨Z1879,Z6020,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z6865 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4809,Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5344 u90 90) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),(R Z6280 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,(R Z7135 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z564,(R Z4954 u78 78),Z564,Z564⟩,⟨Z1577,Z5509,Z1577,Z1577⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,⟨Z3547,(R (R Z7593 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z782,(R (R Z5062 u20 20) u84 84),Z782,Z782⟩,⟨Z1754,Z5691,Z1754,Z1754⟩,⟨Z2647,Z6612,Z2647,Z2647⟩,Z3803⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4548,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1107,(R Z5193 u90 90),Z1107,Z1107⟩,⟨Z1928,(R Z6064 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6896,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4864,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u75 Z1370 75),(R Z5380 u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u46 Z2147 46),Z6324,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3352,(R Z7349 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z606,(R (R Z4978 u78 78) u127 127),Z606,Z606⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5543 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6486,Z2500,Z2500⟩,⟨Z3610,Z7702,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),(R Z5764 u109 109),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2668,(R Z6652 u55 55),Z2668,Z2668⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4069 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6710 u55 55),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R Z4747 u78 78),Z271,Z271⟩,⟨(R u7 Z1146 7),(R Z5246 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z6124,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7005 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z446,(R (R (R Z4916 u20 20) u78 78) u84 84),Z446,Z446⟩,⟨Z1447,Z5437,Z1447,Z1447⟩,⟨Z2255,Z6374,Z2255,Z2255⟩,⟨Z3437,(R Z7464 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z673 u30 30),(R Z5005 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),(R Z6534 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,Z7788,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4148 u20 20) u84 84),Z35,Z35⟩,⟨(R Z969 u67 67),(R (R Z5143 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1856,Z5996,Z1856,Z1856⟩,⟨Z2863,Z6831,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),(R Z4785 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1197 56),(R Z5317 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2024,Z6236,Z2024,Z2024⟩,⟨(R u126 Z3204 126),(R Z7097 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R Z4938 u78 78) u90 90),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u126 Z1530 126),(R Z5481 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2306,Z6414,Z2306,Z2306⟩,⟨Z3500,(R Z7529 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z5035 u78 78) u109 109) u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1735,Z5659,Z1735,Z1735⟩,⟨Z2610,Z6580,Z2610,Z2610⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),Z1072,Z1072⟩,⟨Z1894,Z6030,Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R Z6879 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4818 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5352 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u120 120),(R Z6292 u55 55),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3322,(R Z7154 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u75 Z575 75),(R Z4960 u78 78),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1584,Z5514,Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z6452,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3564,Z7634,Z3564,Z3564⟩⟩,⟨⟨Z802,(R (R Z5067 u20 20) u84 84),Z802,Z802⟩,⟨Z1758,(R Z5704 u127 127),Z1758,Z1758⟩,⟨Z2655,Z6622,Z2655,Z2655⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4628 u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1114,(R Z5206 u90 90),Z1114,Z1114⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6900 u55 55),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4883,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u75 Z1377 75),(R (R Z5392 u90 90) u109 109),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R Z2160 u58 58),(R Z6334 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,(R Z7366 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z620,(R (R Z4983 u78 78) u109 109),Z620,Z620⟩,⟨Z1643,(R Z5559 u109 109),Z1643,Z1643⟩,⟨(R Z2504 u110 110),(R Z6496 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3615,(R (R Z7737 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z5772,Z1794,Z1794⟩,⟨(R u56 Z2677 56),Z6664,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4096 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z5127 u20 20) u84 84),Z935,Z935⟩,⟨Z1833,Z5970,Z1833,Z1833⟩,⟨Z2761,Z6737,Z2761,Z2761⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),Z5254,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R Z6132 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3119,(R Z7064 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z456,(R (R Z4921 u78 78) u90 90),Z456,Z456⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5446 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,Z6384,Z2259,Z2259⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5011 u78 78) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5627 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6544 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3689,(R Z7823 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4164 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1038,Z1038⟩,⟨(R Z1865 u108 108),Z6004,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2874 u120 120),Z6837,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4793 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z5328 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2042 56),Z6252,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z7118 u28 28),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z4942 u78 78) u90 90),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1553,(R (R Z5487 u109 109) u127 127),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6422,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3506,Z7581,Z3506,Z3506⟩⟩,⟨⟨Z761,(R (R Z5046 u78 78) u127 127),Z761,Z761⟩,⟨Z1740,Z5668,Z1740,Z1740⟩,⟨Z2623,Z6592,Z2623,Z2623⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4393,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5176 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z1919 u109 109),Z6046,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2953 121),Z6888,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4837 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u90 90),(R Z5361 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2105 u43 43),Z6304,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3327,(R (R Z7169 u55 55) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z583,(R Z4966 u78 78),Z583,Z583⟩,⟨(R Z1602 u127 127),(R Z5520 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3572,Z7657,Z3572,Z3572⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1762,(R Z5716 u127 127),Z1762,Z1762⟩,⟨Z2660,Z6634,Z2660,Z2660⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4652,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,Z5212,Z1123,Z1123⟩,⟨Z1956,(R Z6086 u108 108),Z1956,Z1956⟩,⟨(R u57 Z3020 57),Z6934,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4894,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u75 Z1386 75),(R (R Z5407 u90 90) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R Z2187 u110 110),Z6342,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3380,Z7400,Z3380,Z3380⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4990 u78 78) u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1652,(R Z5576 u127 127),Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z6506,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R (R Z7750 u28 28) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5092 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R Z5785 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2695,Z6678,Z2695,Z2695⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4124 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R (R Z5132 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,⟨Z2770,(R Z6783 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4763 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6150,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7073,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z481,(R Z4925 u78 78),Z481,Z481⟩,⟨Z1485,Z5454,Z1485,Z1485⟩,⟨(R Z2264 u43 43),(R Z6398 u55 55),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3469,Z7513,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),(R Z5017 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5637 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,(R (R Z6554 u28 28) u108 108),Z2589,Z2589⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R (R Z5153 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z1869 u108 108),Z6012,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2897 56),(R (R Z6844 u28 28) u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4800,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5338 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2067,Z6264,Z2067,Z2067⟩,⟨(R u126 Z3302 126),(R Z7130 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z546,(R (R Z4950 u78 78) u90 90),Z546,Z546⟩,⟨Z1566,Z5499,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6430,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3522,(R Z7589 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z774,(R (R (R Z5057 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨Z1749,(R Z5685 u109 109),Z1749,Z1749⟩,⟨Z2642,Z6602,Z2642,Z2642⟩,Z3783⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4440 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1088,Z1088⟩,⟨(R Z1923 u109 109),Z6056,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2957 121),Z6892,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4851 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5372 u90 90) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6312 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3337,(R Z7316 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4971 u78 78) u109 109),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1606,(R Z5534 u109 109),Z1606,Z1606⟩,⟨(R u46 Z2467 46),Z6476,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3589,(R (R Z7693 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z5745,Z1771,Z1771⟩,⟨Z2664,Z6644,Z2664,Z2664⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4735 u78 78) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z5223,Z1127,Z1127⟩,⟨Z1963,(R Z6098 u55 55),Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R Z5423 u109 109),Z1427,Z1427⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6352,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3386,(R Z7440 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4995 u78 78),Z654,Z654⟩,⟨Z1656,Z5594,Z1656,Z1656⟩,⟨(R u121 Z2535 121),Z6514,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,(R (R Z7755 u28 28) u108 108),Z3637,Z3637⟩⟩,⟨⟨Z881,(R (R (R Z5101 u20 20) u84 84) u127 127),Z881,Z881⟩,⟨Z1820,(R (R Z5822 u109 109) u127 127),Z1820,Z1820⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6688 u55 55),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z3980 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5114 u20 20) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R Z5859 u127 127),Z1825,Z1825⟩,⟨Z2719,(R (R Z6700 u55 55) u108 108),Z2719,Z2719⟩⟩,⟨⟨Z268,(R Z4741 u78 78),Z268,Z268⟩,⟨(R u7 Z1137 7),Z5237,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),Z6116,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6992 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5433,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6362 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3415,(R Z7457 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z663,(R (R Z5001 u78 78) u127 127),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5609 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6526,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z7778 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4144 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1850,(R Z5990 u28 28),Z1850,Z1850⟩,⟨(R u126 Z2815 126),(R Z6825 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1184,Z5296,Z1184,Z1184⟩,⟨(R u71 Z2021 71),Z6164,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),(R Z7085 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4935 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1497,Z5469,Z1497,Z1497⟩,⟨(R u46 Z2299 46),Z6408,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3491,(R Z7522 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5031 u78 78) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z5653,Z1726,Z1726⟩,⟨Z2605,(R (R Z6568 u28 28) u55 55),Z2605,Z2605⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1058,Z1058⟩,⟨Z1885,Z6022,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6867,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4812 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5346 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2078,Z6284,Z2078,Z2078⟩,⟨Z3318,(R (R Z7136 u28 28) u55 55),Z3318,Z3318⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4955 u78 78),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1580,Z5510,Z1580,Z1580⟩,⟨Z2404,(R Z6446 u55 55),Z2404,Z2404⟩,⟨Z3548,(R Z7594 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z783,(R (R Z5063 u20 20) u84 84),Z783,Z783⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨Z2649,(R Z6614 u108 108),Z2649,Z2649⟩,Z3805⟩⟩,⟨⟨⟨Z185,(R Z4557 u109 109),Z185,Z185⟩,⟨Z1108,(R Z5194 u90 90),Z1108,Z1108⟩,⟨(R u46 Z1929 46),Z6068,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2962 121),(R Z6897 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4866,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R (R Z5381 u90 90) u127 127),Z1372,Z1372⟩,⟨(R u46 Z2149 46),Z6328,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3353,(R Z7353 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4979 u78 78),Z609,Z609⟩,⟨Z1637,Z5545,Z1637,Z1637⟩,⟨(R (R Z2501 u108 108) u110 110),Z6488,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3611,Z7703,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R Z5766 u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2669,Z6654,Z2669,Z2669⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4072 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z5120 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1829,Z5958,Z1829,Z1829⟩,⟨Z2746,(R Z6712 u55 55),Z2746,Z2746⟩⟩,⟨⟨Z289,(R Z4749 u78 78),Z289,Z289⟩,⟨(R u71 Z1158 71),Z5247,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6126,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7056,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z447,(R (R (R Z4917 u20 20) u78 78) u84 84),Z447,Z447⟩,⟨Z1458,Z5441,Z1458,Z1458⟩,⟨Z2256,Z6378,Z2256,Z2256⟩,⟨Z3441,(R Z7470 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z5006 u78 78),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5616 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6536 u28 28),Z2560,Z2560⟩,⟨Z3663,(R Z7791 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5144 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨Z2864,Z6832,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),(R Z4786 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R (R Z5319 u90 90) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2030,Z6240,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7107,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z4939 u78 78) u90 90),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u126 Z1535 126),(R Z5482 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R Z5036 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,(R Z5664 u109 109),Z1736,Z1736⟩,⟨Z2611,Z6584,Z2611,Z2611⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4369,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1073,(R (R Z5172 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1897,Z6032,Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6885,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4824,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5353 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u120 120),Z6294,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3323,Z7158,Z3323,Z3323⟩⟩,⟨⟨(R u75 Z577 75),(R Z4962 u78 78),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1590,Z5515,Z1590,Z1590⟩,⟨(R u107 Z2432 107),(R Z6456 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3566,(R (R Z7648 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z803,(R (R Z5068 u20 20) u84 84),Z803,Z803⟩,⟨Z1759,(R Z5709 u109 109),Z1759,Z1759⟩,⟨Z2656,(R Z6626 u55 55),Z2656,Z2656⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4632 u109 109),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1115,(R (R Z5207 u90 90) u127 127),Z1115,Z1115⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6920,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z386,Z4887,Z386,Z386⟩,⟨(R u75 Z1379 75),(R (R Z5395 u90 90) u109 109),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2171,(R Z6336 u108 108),Z2171,Z2171⟩,⟨Z3372,(R Z7369 u55 55),Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4985 u78 78),Z621,Z621⟩,⟨Z1646,(R Z5561 u109 109),Z1646,Z1646⟩,⟨(R (R Z2506 u108 108) u110 110),Z6500,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3616,(R Z7739 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5088 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1796 107),(R Z5773 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2678 56),Z6666,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4116 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R Z5128 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,Z5972,Z1834,Z1834⟩,⟨Z2766,(R Z6738 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z296,(R (R Z4758 u20 20) u84 84),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5260 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z6136,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u108 108),(R Z7067 u55 55),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z459,(R Z4922 u78 78),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),Z5448,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2260,(R Z6386 u108 108),Z2260,Z2260⟩,⟨Z3447,(R Z7502 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5013 u78 78) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5628 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6548 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3690,Z7825,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4168 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5150 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1866 u108 108),Z6006,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6839 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4797 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5330 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,(R Z6254 u28 28),Z2052,Z2052⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z7124 u108 108),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R (R Z4944 u78 78) u90 90) u109 109),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1554,(R Z5493 u127 127),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6424,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3517,Z7583,Z3517,Z3517⟩⟩,⟨⟨Z769,(R Z5047 u78 78),Z769,Z769⟩,⟨Z1741,Z5670,Z1741,Z1741⟩,⟨(R Z2634 u55 55),Z6594,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4408,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1077,Z1077⟩,⟨Z1920,Z6048,Z1920,Z1920⟩,⟨(R u121 Z2954 121),Z6889,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4839,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5362 u90 90) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6306,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3328,Z7295,Z3328,Z3328⟩⟩,⟨⟨Z584,(R Z4967 u78 78),Z584,Z584⟩,⟨(R Z1603 u127 127),(R Z5524 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,Z6466,Z2459,Z2459⟩,⟨Z3574,(R Z7689 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1763,(R Z5730 u109 109),Z1763,Z1763⟩,⟨Z2661,Z6636,Z2661,Z2661⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4656,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R Z5214 u109 109),Z1124,Z1124⟩,⟨Z1957,(R Z6088 u108 108),Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z6937,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u75 Z1387 75),Z5418,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6344,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3382,(R Z7407 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4991 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1653,Z5577,Z1653,Z1653⟩,⟨(R u57 Z2515 57),Z6508,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R Z7752 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z859,(R (R (R Z5094 u20 20) u84 84) u109 109),Z859,Z859⟩,⟨(R Z1814 u67 67),(R Z5788 u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2700,Z6680,Z2700,Z2700⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5133 u20 20) u84 84),Z943,Z943⟩,⟨Z1838,Z5980,Z1838,Z1838⟩,⟨Z2771,(R Z6789 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4766 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5276 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6152,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7078 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4926 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1487,(R Z5456 u109 109),Z1487,Z1487⟩,⟨(R Z2266 u43 43),(R Z6400 u55 55),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3470,Z7514,Z3470,Z3470⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5019 u78 78),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1706,Z5639,Z1706,Z1706⟩,⟨Z2590,(R Z6558 u28 28),Z2590,Z2590⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4197,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5155 u20 20) u84 84),Z1051,Z1051⟩,⟨(R Z1870 u108 108),(R Z6014 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R Z6845 u28 28),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4802,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5339 u90 90) u127 127),Z1235,Z1235⟩,⟨Z2069,Z6268,Z2069,Z2069⟩,⟨(R u126 Z3303 126),(R Z7131 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z557,(R (R (R Z4951 u78 78) u90 90) u127 127),Z557,Z557⟩,⟨Z1568,(R Z5502 u127 127),Z1568,Z1568⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6432,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z777,(R (R Z5058 u20 20) u84 84),Z777,Z777⟩,⟨Z1750,(R (R Z5686 u109 109) u127 127),Z1750,Z1750⟩,⟨Z2644,Z6604,Z2644,Z2644⟩,Z3784⟩⟩,⟨⟨⟨Z163,Z4441,Z163,Z163⟩,⟨Z1103,(R (R Z5185 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z6893,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4860 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5374 u90 90) u109 109),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6316,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3339,(R Z7322 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z4972 u78 78),Z599,Z599⟩,⟨Z1614,Z5537,Z1614,Z1614⟩,⟨Z2472,(R Z6478 u108 108),Z2472,Z2472⟩,⟨Z3591,(R Z7695 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),(R Z5761 u109 109),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2665,Z6646,Z2665,Z2665⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4736 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,Z5224,Z1128,Z1128⟩,⟨Z1969,(R Z6100 u55 55),Z1969,Z1969⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6973,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1430,Z5424,Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z6354,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3388,Z7442,Z3388,Z3388⟩⟩,⟨⟨(R u46 Z656 46),(R Z4996 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1657,(R Z5597 u127 127),Z1657,Z1657⟩,⟨(R u121 Z2538 121),Z6516,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,(R Z7760 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z882,(R (R Z5102 u20 20) u84 84),Z882,Z882⟩,⟨Z1821,(R (R Z5827 u109 109) u127 127),Z1821,Z1821⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6690 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3988 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35384 ok35384)
